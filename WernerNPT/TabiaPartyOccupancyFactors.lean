import WernerNPT.TabiaPartyOutputCounts

open scoped BigOperators

namespace WernerNPT.Tabia

private def count (r : TabiaPartyOccupation) (i : Fin 3) : ℕ := (r.1.val i).val
private def headIndicator (r : TabiaPartyOccupation) (i : Fin 3) : ℕ := if r.2=i then 1 else 0

/-- Occupation of the eleven spectator sites after removing the head. -/
def tabiaSpectatorCounts (r : TabiaPartyOccupation) (i : Fin 3) : ℕ :=
  count r i - headIndicator r i

/-- Two occupations can appear in Alice's local swap exactly when
they admit the same spectator occupation with their respective heads. -/
def tabiaCompatiblePartyOccupations (r t : TabiaPartyOccupation) : Prop :=
  0 < count r r.2 ∧ ∀ i, tabiaSpectatorCounts r i + headIndicator t i = count t i

instance (r t : TabiaPartyOccupation) : Decidable (tabiaCompatiblePartyOccupations r t) := by
  unfold tabiaCompatiblePartyOccupations
  infer_instance

private theorem head_le_count (r : TabiaPartyOccupation) (h : 0<count r r.2) (i : Fin 3) :
    headIndicator r i ≤ count r i := by
  by_cases hi : r.2=i
  · subst i
    simp only [headIndicator,eq_self,ite_true]
    exact Nat.succ_le_of_lt h
  · simp [headIndicator,hi]

private theorem spectator_counts_total (r : TabiaPartyOccupation) (h : 0<count r r.2) :
    (∑ i, tabiaSpectatorCounts r i) = Fintype.card (Fin 11) := by
  have h₁ : (∑ i, tabiaSpectatorCounts r i) + ∑ i, headIndicator r i = 12 := by
    rw [← Finset.sum_add_distrib]
    simp only [tabiaSpectatorCounts,Nat.sub_add_cancel (head_le_count r h _)]
    exact r.1.property
  have h₂ : (∑ i, headIndicator r i)=1 := by simp [headIndicator]
  rw [h₂] at h₁
  simpa using (Nat.add_right_cancel h₁ : (∑ i, tabiaSpectatorCounts r i)=11)

private theorem spectator_counts_of_grade (w : TabiaSpectatorWord) (r : TabiaPartyOccupation)
    (h : tabiaAppendedHistogram w r.2=r.1) (i : Fin 3) :
    wordColorCount w i = tabiaSpectatorCounts r i := by
  have hi := congrArg (fun g : TabiaSymmetricInput => (g.val i).val) h
  change ((tabiaAppendedHistogram w r.2).val i).val = count r i at hi
  rw [tabia_appended_histogram_count] at hi
  change wordColorCount w i + headIndicator r i = count r i at hi
  unfold tabiaSpectatorCounts
  omega

private theorem grade_eq_of_counts (w : TabiaSpectatorWord) (r : TabiaPartyOccupation)
    (h : ∀ i, wordColorCount w i + headIndicator r i = count r i) :
    tabiaAppendedHistogram w r.2=r.1 := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [tabia_appended_histogram_count]
  exact h i

private theorem grades_imply_compatibility (w : TabiaSpectatorWord) (r t : TabiaPartyOccupation)
    (hr : tabiaAppendedHistogram w r.2=r.1) (ht : tabiaAppendedHistogram w t.2=t.1) :
    tabiaCompatiblePartyOccupations r t := by
  constructor
  · have h := congrArg (fun g : TabiaSymmetricInput => (g.val r.2).val) hr
    change ((tabiaAppendedHistogram w r.2).val r.2).val=count r r.2 at h
    rw [tabia_appended_histogram_count] at h
    simp only [eq_self,ite_true] at h
    omega
  · intro i
    have h := congrArg (fun g : TabiaSymmetricInput => (g.val i).val) ht
    change ((tabiaAppendedHistogram w t.2).val i).val=count t i at h
    rw [tabia_appended_histogram_count,spectator_counts_of_grade w r hr i] at h
    exact h

private theorem grades_iff_spectator_counts (r t : TabiaPartyOccupation)
    (compatible : tabiaCompatiblePartyOccupations r t) (w : TabiaSpectatorWord) :
    (tabiaAppendedHistogram w r.2=r.1 ∧ tabiaAppendedHistogram w t.2=t.1) ↔
      ∀ i, wordColorCount w i=tabiaSpectatorCounts r i := by
  constructor
  · rintro ⟨hr,_⟩ i
    exact spectator_counts_of_grade w r hr i
  · intro h
    refine ⟨grade_eq_of_counts w r ?_, grade_eq_of_counts w t ?_⟩
    · intro i
      rw [h i]
      exact Nat.sub_add_cancel (head_le_count r compatible.1 i)
    · intro i
      rw [h i]
      exact compatible.2 i

/-- Closed multinomial formula for the Alice swap on the
unnormalized occupation basis. -/
theorem tabia_alice_party_swap_factorial (r t : TabiaPartyOccupation) :
    tabiaPartyDiagram tabiaAlicePartyTransposeSites true r t =
      if tabiaCompatiblePartyOccupations r t then
        (11 : ℕ).factorial / ∏ i, (tabiaSpectatorCounts r i).factorial else 0 := by
  rw [tabia_alice_party_swap_count]
  by_cases h : tabiaCompatiblePartyOccupations r t
  · rw [ite_eq_left h]
    have hCard := word_histogram_eq_factorial_quotient (ι := Fin 11) (χ := Fin 3)
      (tabiaSpectatorCounts r) (spectator_counts_total r h.1)
    rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter] at hCard
    simpa only [grades_iff_spectator_counts r t h,Fintype.card_fin] using hCard
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro w _
    exact ite_eq_right (fun hw => h (grades_imply_compatibility w r t hw.1 hw.2))


private theorem head_balance (r t : TabiaPartyOccupation)
    (h : tabiaCompatiblePartyOccupations r t) (i : Fin 3) :
    count r i + headIndicator t i = count t i + headIndicator r i := by
  have hle := head_le_count r h.1 i
  have hv := h.2 i
  unfold tabiaSpectatorCounts at hv
  omega

/-- If the input occupations agree, a nonzero local swap preserves
the head color. -/
theorem tabia_compatible_of_same_input
    (h : TabiaSymmetricInput) (x y : Fin 3)
    (compatible : tabiaCompatiblePartyOccupations (h,x) (h,y)) : x=y := by
  have hb := head_balance (h,x) (h,y) compatible x
  by_contra hxy
  have hyx : y≠x := Ne.symm hxy
  simp only [count,headIndicator,Prod.fst,Prod.snd,hyx,ite_false,eq_self,ite_true] at hb
  omega

/-- If the head colors agree, a nonzero local swap preserves the
input occupation. -/
theorem tabia_compatible_of_same_head
    (a : Fin 3) (g h : TabiaSymmetricInput)
    (compatible : tabiaCompatiblePartyOccupations (g,a) (h,a)) : g=h := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hb := head_balance (g,a) (h,a) compatible i
  exact Nat.add_right_cancel hb

private theorem two_color_multiset :
    ∀ x y x' y' : Fin 3,
      (∀ i : Fin 3,
        (if x=i then (1 : ℕ) else 0) + (if y=i then 1 else 0) =
          (if x'=i then 1 else 0) + (if y'=i then 1 else 0)) →
      (x,y)=(x',y') ∨ (x,y)=(y',x') := by
  decide +kernel

/-- The product of the two local swap entries can connect only
identical or exchanged output pairs on the diagonal input anchor. -/
theorem tabia_two_compatible_output_pairs
    (g h : TabiaSymmetricInput) (x y x' y' : Fin 3)
    (ha : tabiaCompatiblePartyOccupations (g,x) (h,x'))
    (hb : tabiaCompatiblePartyOccupations (g,y') (h,y)) :
    (x,y)=(x',y') ∨ (x,y)=(y',x') := by
  apply two_color_multiset
  intro i
  have h₁ := head_balance (g,x) (h,x') ha i
  have h₂ := head_balance (g,y') (h,y) hb i
  simp only [count,headIndicator,Prod.fst,Prod.snd] at h₁ h₂
  omega

end WernerNPT.Tabia
