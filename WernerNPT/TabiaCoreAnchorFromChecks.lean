import WernerNPT.TabiaAnchorKernelEquation
import WernerNPT.TabiaAnchorColumnRepresentation
import WernerNPT.TabiaScatteredAnchorCheck
import WernerNPT.TabiaBalancedIndexEquiv

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- The diagram checks imply the anchor equation on every physical
core occupation. The weight law handles the complementary rows. -/
theorem tabia_core_anchor_equation_of_checks
    (checks : ∀ d : TabiaDiagram,
      tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) d = true)
    (c : Fin 2) :
    (tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c = 0 := by
  have hCol := funext (tabia_probe_anchor_column_entry c)
  rw [← hCol]
  funext r
  change ((tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ
    occupationSparseColumn (tabiaProbeAnchorColumn c)) r = 0
  by_cases hr : ∀ a, tabiaOccupationCharge (tabiaCoreOccupation r) a = tabiaBalancedCharge a
  · let i := tabiaBalancedIndexEquiv.symm ⟨r,hr⟩
    have hi : tabiaBalancedCore i=r :=
      (tabia_balanced_index_equiv_apply i).symm.trans
        (congrArg Subtype.val (tabiaBalancedIndexEquiv.apply_symm_apply ⟨r,hr⟩))
    rw [← hi]
    exact tabia_balanced_anchor_equation_of_table
      (fun d => tabia_physical_anchor_entries_of_check d (checks d)) c i
  · obtain ⟨a,ha⟩ := not_forall.mp hr
    rw [tabia_core_anchor_matvec_eq_sum]
    apply Finset.sum_eq_zero
    intro d _
    rw [tabia_probe_anchor_off_balance d c r a ha,mul_zero]

end WernerNPT.Tabia
