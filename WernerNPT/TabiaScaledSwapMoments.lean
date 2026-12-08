import WernerNPT.TabiaSpectatorSwap

open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxHeartbeats 60000

/-- Twelve times the normalized row entry of the Alice swap. -/
def tabiaScaledSwapEntry (r t : TabiaPartyOccupation) : ℕ :=
  if tabiaCompatiblePartyOccupations r t then (r.1.val r.2).val else 0

theorem tabia_compatible_party_symm (r t : TabiaPartyOccupation)
    (h : tabiaCompatiblePartyOccupations r t) : tabiaCompatiblePartyOccupations t r := by
  rcases r with ⟨g,x⟩
  rcases t with ⟨k,y⟩
  obtain ⟨u,rfl,rfl⟩ := (tabia_compatible_iff_insert_heads g k x y).mp h
  exact tabia_insert_heads_compatible y x u

@[simp] theorem tabia_scaled_swap_entry_diag (r : TabiaPartyOccupation) :
    tabiaScaledSwapEntry r r = (r.1.val r.2).val := by
  rcases r with ⟨g,x⟩
  by_cases h : 0 < (g.val x).val
  · obtain ⟨u,hu⟩ := (tabiaHeadOccupationEquiv x).surjective ⟨g,h⟩
    have he : tabiaInsertHead x u=g := congrArg Subtype.val hu
    rw [← he,tabiaScaledSwapEntry,if_pos (tabia_insert_heads_compatible x x u)]
  · have hz : (g.val x).val=0 := Nat.eq_zero_of_not_pos h
    have hn : ¬tabiaCompatiblePartyOccupations (g,x) (g,x) := fun hc => h hc.1
    rw [tabiaScaledSwapEntry,if_neg hn]
    exact hz.symm

theorem tabia_scaled_swap_same_head_zero (g h : TabiaSymmetricInput) (x : Fin 3) (hgh : g≠h) :
    tabiaScaledSwapEntry (g,x) (h,x)=0 :=
  ite_eq_right fun hc => hgh (tabia_compatible_of_same_head x g h hc)

theorem tabia_scaled_swap_same_input_zero (g : TabiaSymmetricInput) (x y : Fin 3) (hxy : x≠y) :
    tabiaScaledSwapEntry (g,x) (g,y)=0 :=
  if_neg fun h => hxy (tabia_compatible_of_same_input g x y h)

/-- The two normalized swaps on an identical output pair contribute
the ordinary second occupation moment. -/
theorem tabia_scaled_swap_diagonal_sum (x y : Fin 3) :
    (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
      tabiaScaledSwapEntry (g,x) (h,x) * tabiaScaledSwapEntry (h,y) (g,y)) =
      ∑ g : TabiaSymmetricInput, (g.val x).val * (g.val y).val := by
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single g]
  · simp only [tabia_scaled_swap_entry_diag,Prod.fst,Prod.snd]
  · intro h _ hne
    rw [tabia_scaled_swap_same_head_zero g h x (Ne.symm hne),zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

private def exchangeMass (x y : Fin 3) (g h : TabiaSymmetricInput)
    (u : TabiaSpectatorHistogram) : ℕ :=
  if tabiaInsertHead x u=g ∧ tabiaInsertHead y u=h then (g.val x).val*(h.val y).val else 0

private theorem tabia_scaled_swap_exchange_summand
    (x y : Fin 3) (g h : TabiaSymmetricInput) :
    tabiaScaledSwapEntry (g,x) (h,y) * tabiaScaledSwapEntry (h,y) (g,x) =
      ∑ u : TabiaSpectatorHistogram, exchangeMass x y g h u := by
  by_cases hc : tabiaCompatiblePartyOccupations (g,x) (h,y)
  · obtain ⟨u,rfl,rfl⟩ := (tabia_compatible_iff_insert_heads g h x y).mp hc
    simp only [tabiaScaledSwapEntry,if_pos hc,if_pos (tabia_compatible_party_symm _ _ hc),
      Prod.fst,Prod.snd]
    rw [Finset.sum_eq_single u]
    · simp only [exchangeMass,eq_self,true_and,if_true]
    · intro v _ hv
      exact if_neg (fun he => hv (tabia_insert_head_injective x he.1))
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  · rw [tabiaScaledSwapEntry,if_neg hc,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro u _
    exact if_neg (fun hu => hc ((tabia_compatible_iff_insert_heads g h x y).mpr ⟨u,hu⟩))

/-- The exchanged output pair contributes the mixed moment of the
common spectator occupations with their two different heads. -/
theorem tabia_scaled_swap_exchange_sum (x y : Fin 3) :
    (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
      tabiaScaledSwapEntry (g,x) (h,y) * tabiaScaledSwapEntry (h,y) (g,x)) =
      ∑ u : TabiaSpectatorHistogram, ((u.val x).val+1)*((u.val y).val+1) := by
  simp only [tabia_scaled_swap_exchange_summand]
  calc
    (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput, ∑ u : TabiaSpectatorHistogram,
      exchangeMass x y g h u) =
      ∑ g : TabiaSymmetricInput, ∑ u : TabiaSpectatorHistogram, ∑ h : TabiaSymmetricInput,
        exchangeMass x y g h u := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ u : TabiaSpectatorHistogram, ∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
      exchangeMass x y g h u := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_eq_single (tabiaInsertHead x u)]
      · rw [Finset.sum_eq_single (tabiaInsertHead y u)]
        · simp only [exchangeMass,eq_self,true_and,if_true]
          change ((u.val x).val + tabiaHeadIndicator x x) *
            ((u.val y).val + tabiaHeadIndicator y y) = _
          simp only [tabiaHeadIndicator,eq_self,if_true]
        · intro h _ hh
          exact if_neg fun he => hh he.2.symm
        · exact fun hn => (hn (Finset.mem_univ _)).elim
      · intro g _ hg
        apply Finset.sum_eq_zero
        intro h _
        exact if_neg fun he => hg he.1.symm
      · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- All other pairs are absent from the two-swap contribution. -/
theorem tabia_scaled_swaps_zero (g h : TabiaSymmetricInput) (x y x' y' : Fin 3)
    (hdiag : (x,y)≠(x',y')) (hflip : (x,y)≠(y',x')) :
    tabiaScaledSwapEntry (g,x) (h,x') * tabiaScaledSwapEntry (h,y) (g,y')=0 := by
  by_cases ha : tabiaCompatiblePartyOccupations (g,x) (h,x')
  · have hb : ¬tabiaCompatiblePartyOccupations (h,y) (g,y') := by
      intro hc
      have he := tabia_two_compatible_output_pairs g h x y x' y' ha
        (tabia_compatible_party_symm _ _ hc)
      exact he.elim hdiag hflip
    have hb0 : tabiaScaledSwapEntry (h,y) (g,y')=0 := ite_eq_right hb
    rw [hb0,mul_zero]
  · have ha0 : tabiaScaledSwapEntry (g,x) (h,x')=0 := ite_eq_right ha
    rw [ha0,zero_mul]

end WernerNPT.Tabia
