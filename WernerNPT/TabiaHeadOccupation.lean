import WernerNPT.TabiaPartyOutputCounts

open scoped BigOperators

namespace WernerNPT.Tabia

abbrev TabiaSpectatorHistogram := FiniteHistogram (Fin 3) 11

/-- Multiplicity contributed by a head of color a. -/
def tabiaHeadIndicator (a i : Fin 3) : ℕ := if a=i then 1 else 0

private theorem sum_head_indicator (a : Fin 3) : (∑ i, tabiaHeadIndicator a i)=1 := by
  simp [tabiaHeadIndicator]

/-- Add a specified head to an eleven-site occupation. -/
def tabiaInsertHead (a : Fin 3) (h : TabiaSpectatorHistogram) : TabiaSymmetricInput := by
  refine ⟨fun i => ⟨(h.val i).val + tabiaHeadIndicator a i,?_⟩,?_⟩
  · have hh := (h.val i).isLt
    have hc : tabiaHeadIndicator a i≤1 := by
      unfold tabiaHeadIndicator
      split <;> decide
    omega
  · change (∑ i : Fin 3, ((h.val i).val + tabiaHeadIndicator a i)) = 12
    rw [Finset.sum_add_distrib,h.property,sum_head_indicator]

private theorem head_le (a : Fin 3) (h : TabiaSymmetricInput)
    (ha : 0 < (h.val a).val) (i : Fin 3) : tabiaHeadIndicator a i ≤ (h.val i).val := by
  by_cases hi : a=i
  · subst i
    simp only [tabiaHeadIndicator,eq_self,ite_true]
    exact Nat.succ_le_of_lt ha
  · simp [tabiaHeadIndicator,hi]

private def removeHead (a : Fin 3) (h : TabiaSymmetricInput) (ha : 0 < (h.val a).val) :
    TabiaSpectatorHistogram := by
  let n (i : Fin 3) := (h.val i).val - tabiaHeadIndicator a i
  have hs : (∑ i : Fin 3, n i)=11 := by
    have hsum : (∑ i : Fin 3, n i) + ∑ i : Fin 3, tabiaHeadIndicator a i=12 := by
      rw [← Finset.sum_add_distrib]
      simp only [n,Nat.sub_add_cancel (head_le a h ha _)]
      exact h.property
    rw [sum_head_indicator] at hsum
    omega
  refine ⟨fun i => ⟨n i,?_⟩,hs⟩
  have hi : n i≤∑ j : Fin 3, n j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  omega

/-- Insertion and removal identify the spectator occupations with
the twelve-site occupations in which the head color is present. -/
def tabiaHeadOccupationEquiv (a : Fin 3) :
    TabiaSpectatorHistogram ≃ {h : TabiaSymmetricInput // 0 < (h.val a).val} where
  toFun h := ⟨tabiaInsertHead a h, by
    change 0 < (h.val a).val+tabiaHeadIndicator a a
    simp [tabiaHeadIndicator]⟩
  invFun h := removeHead a h.val h.property
  left_inv h := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (h.val i).val + tabiaHeadIndicator a i - tabiaHeadIndicator a i = (h.val i).val
    exact Nat.add_sub_cancel _ _
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (h.val.val i).val - tabiaHeadIndicator a i + tabiaHeadIndicator a i = (h.val.val i).val
    exact Nat.sub_add_cancel (head_le a h.val h.property i)

theorem tabia_appended_histogram_eq_insert (w : TabiaSpectatorWord) (a : Fin 3) :
    tabiaAppendedHistogram w a = tabiaInsertHead a (diagramHistogram w) := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [tabia_appended_histogram_count]
  rfl

/-- Exact relation between the spectator multiplicity, the full
occupation multiplicity, and the number of possible heads. -/
def tabiaSpectatorMultiplicity (h : TabiaSpectatorHistogram) : ℕ :=
  (11 : ℕ).factorial / ∏ i, ((h.val i).val).factorial

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem tabia_head_multiplicity_factorial :
    ∀ (a : Fin 3) (h : TabiaSpectatorHistogram),
      12 * tabiaSpectatorMultiplicity h =
        ((tabiaInsertHead a h).val a).val *
          ((12 : ℕ).factorial / ∏ i, (((tabiaInsertHead a h).val i).val).factorial) := by
  decide +kernel

theorem tabia_head_multiplicity (a : Fin 3) (h : TabiaSpectatorHistogram) :
    12 * tabiaSpectatorMultiplicity h =
      ((tabiaInsertHead a h).val a).val * tabiaCoreMultiplicity (tabiaInsertHead a h) := by
  rw [tabia_core_multiplicity_formula]
  exact tabia_head_multiplicity_factorial a h

end WernerNPT.Tabia
