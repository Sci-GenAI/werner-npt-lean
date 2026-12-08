import WernerNPT.TabiaCoreAnchorFromChecks
import WernerNPT.TabiaClosedAnchorComplete

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxRecDepth 8000 in
/-- The closed identity and completion entries are incorporated before
assembling the kernel equation on all physical core rows. -/
theorem tabia_core_anchor_equation_of_open_diagrams
    (openEntries : ∀ (d : TabiaDiagram), d≠24 → d≠397 →
      ∀ (c : Fin 2) (i : Fin 716),
        diagramOccupationBilinear tabiaInputTransposeSites
          (tabiaDiagramPermutation d) tabiaSiteGroup tabiaCoreOccupation
          (occupationSparseColumn [(tabiaBalancedCore i,1)])
          (occupationSparseColumn (tabiaProbeAnchorColumn c)) = tabiaAnchorTableEntry c i d)
    (c : Fin 2) :
    (tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c = 0 := by
  have entry (d : TabiaDiagram) (c : Fin 2) (i : Fin 716) :
      diagramOccupationBilinear tabiaInputTransposeSites
        (tabiaDiagramPermutation d) tabiaSiteGroup tabiaCoreOccupation
        (occupationSparseColumn [(tabiaBalancedCore i,1)])
        (occupationSparseColumn (tabiaProbeAnchorColumn c)) = tabiaAnchorTableEntry c i d := by
    by_cases hK : d=24
    · subst d
      exact tabia_closed_anchor_complete true c i
    · by_cases hI : d=397
      · subst d
        exact tabia_closed_anchor_complete false c i
      · exact openEntries d hK hI c i
  have hCol := funext (tabia_probe_anchor_column_entry c)
  rw [← hCol]
  funext r
  change ((tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ
    occupationSparseColumn (tabiaProbeAnchorColumn c)) r = 0
  by_cases hr : ∀ a, tabiaOccupationCharge (tabiaCoreOccupation r) a=tabiaBalancedCharge a
  · let i := tabiaBalancedIndexEquiv.symm ⟨r,hr⟩
    have hi : tabiaBalancedCore i=r :=
      (tabia_balanced_index_equiv_apply i).symm.trans
        (congrArg Subtype.val (tabiaBalancedIndexEquiv.apply_symm_apply ⟨r,hr⟩))
    rw [← hi]
    exact tabia_balanced_anchor_equation_of_table entry c i
  · obtain ⟨a,ha⟩ := not_forall.mp hr
    rw [tabia_core_anchor_matvec_eq_sum]
    apply Finset.sum_eq_zero
    intro d _
    rw [tabia_probe_anchor_off_balance d c r a ha,mul_zero]

end WernerNPT.Tabia
