import WernerNPT.TabiaHeadOccupation
import WernerNPT.TabiaPartyOccupancyFactors

open scoped BigOperators

namespace WernerNPT.Tabia

private theorem spectator_counts_insert (x : Fin 3) (u : TabiaSpectatorHistogram) (i : Fin 3) :
    tabiaSpectatorCounts (tabiaInsertHead x u,x) i = (u.val i).val := by
  change (u.val i).val + tabiaHeadIndicator x i - tabiaHeadIndicator x i = (u.val i).val
  exact Nat.add_sub_cancel _ _

/-- The local swap connects two inserted heads with their common
spectator histogram. -/
theorem tabia_insert_heads_compatible (x y : Fin 3) (u : TabiaSpectatorHistogram) :
    tabiaCompatiblePartyOccupations (tabiaInsertHead x u,x) (tabiaInsertHead y u,y) := by
  constructor
  · exact (tabiaHeadOccupationEquiv x u).property
  · intro i
    rw [spectator_counts_insert]
    rfl

/-- The local swap entry on two head insertions is exactly the
multiplicity of their common spectator. -/
theorem tabia_swap_at_inserted_heads (x y : Fin 3) (u : TabiaSpectatorHistogram) :
    tabiaPartyDiagram tabiaAlicePartyTransposeSites true (tabiaInsertHead x u,x)
        (tabiaInsertHead y u,y) = tabiaSpectatorMultiplicity u := by
  rw [tabia_alice_party_swap_factorial,if_pos (tabia_insert_heads_compatible x y u)]
  simp only [spectator_counts_insert,tabiaSpectatorMultiplicity]

/-- A nonzero local swap identifies a unique spectator histogram
shared by the two occupations. -/
theorem tabia_compatible_iff_insert_heads (g h : TabiaSymmetricInput) (x y : Fin 3) :
    tabiaCompatiblePartyOccupations (g,x) (h,y) ↔
      ∃ u : TabiaSpectatorHistogram, tabiaInsertHead x u=g ∧ tabiaInsertHead y u=h := by
  constructor
  · intro compatible
    let r : {v : TabiaSymmetricInput // 0 < (v.val x).val} := ⟨g,compatible.1⟩
    let u := (tabiaHeadOccupationEquiv x).symm r
    have hg : tabiaInsertHead x u=g := congrArg Subtype.val ((tabiaHeadOccupationEquiv x).apply_symm_apply r)
    refine ⟨u,hg,?_⟩
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hh := compatible.2 i
    rw [← hg,spectator_counts_insert] at hh
    exact hh
  · rintro ⟨u,rfl,rfl⟩
    exact tabia_insert_heads_compatible x y u

/-- The head insertion with a fixed color is injective. -/
theorem tabia_insert_head_injective (x : Fin 3) : Function.Injective (tabiaInsertHead x) := by
  intro u v h
  apply (tabiaHeadOccupationEquiv x).injective
  exact Subtype.ext h

/-- Express the local swap as a sum over the possible shared
eleven-site occupations. -/
theorem tabia_swap_eq_spectator_sum (g h : TabiaSymmetricInput) (x y : Fin 3) :
    tabiaPartyDiagram tabiaAlicePartyTransposeSites true (g,x) (h,y) =
      ∑ u : TabiaSpectatorHistogram, if tabiaInsertHead x u=g ∧ tabiaInsertHead y u=h then
        tabiaSpectatorMultiplicity u else 0 := by
  by_cases compat : tabiaCompatiblePartyOccupations (g,x) (h,y)
  · obtain ⟨u,rfl,rfl⟩ := (tabia_compatible_iff_insert_heads g h x y).mp compat
    rw [tabia_swap_at_inserted_heads,Finset.sum_eq_single u]
    · simp only [eq_self,true_and,if_true]
    · intro v _ hv
      exact if_neg (fun he => hv (tabia_insert_head_injective x he.1))
    · simp
  · rw [tabia_alice_party_swap_factorial,if_neg compat]
    symm
    apply Finset.sum_eq_zero
    intro u _
    exact if_neg (fun hu => compat ((tabia_compatible_iff_insert_heads g h x y).mpr ⟨u,hu⟩))

end WernerNPT.Tabia
