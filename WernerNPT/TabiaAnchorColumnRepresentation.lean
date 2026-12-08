import WernerNPT.TabiaExactAnchorProbes
import WernerNPT.TabiaSparseMatchedAnchor
import WernerNPT.TabiaAnchorWeightSupport
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

theorem tabia_probe_anchor_column_entry (c : Fin 2) (r : TabiaCoreBasis) :
    occupationSparseColumn (tabiaProbeAnchorColumn c) r = tabiaScaledKernelAnchorEntry c r := by
  let out := tabiaBalancedAnchorOutput c
  let f (a : TabiaSymmetricInput) :=
    tabiaScaledKernelAnchorEntry c ((a,a),out)
  change occupationSparseColumn (tabiaSparseMatchedAnchor out f) r = _
  rw [tabia_sparse_matched_anchor_entry]
  rcases r with ⟨⟨a,b⟩,o⟩
  by_cases hab : a=b
  · subst b
    by_cases ho : o=out
    · subst o
      simp only [eq_self,true_and,ite_true,f]
    · simp only [tabiaScaledKernelAnchorEntry, out] at ho ⊢
      simp only [ho,eq_self,true_and,ite_false,Prod.fst,Prod.snd]
  · simp [tabiaScaledKernelAnchorEntry,hab]

theorem tabia_probe_anchor_column_balanced (c : Fin 2) :
    TabiaBalancedColumn (tabiaProbeAnchorColumn c) := by
  intro p hp a
  unfold tabiaProbeAnchorColumn at hp
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
  change tabiaOccupationCharge (tabiaCoreOccupation ((u,u),tabiaBalancedAnchorOutput c)) a =
    tabiaBalancedCharge a
  fin_cases c <;> fin_cases a <;>
    simp [tabiaOccupationCharge,Fin.sum_univ_four,tabiaCoreOccupation,tabiaBalancedAnchorOutput,
      tabiaBalancedCharge] <;> omega

/-- A physical anchor contraction has no extra rows outside the
balanced sector of the verified table. -/
theorem tabia_probe_anchor_off_balance (d : TabiaDiagram) (c : Fin 2) (r : TabiaCoreBasis)
    (a : Fin 3)
    (h : tabiaOccupationCharge (tabiaCoreOccupation r) a ≠ tabiaBalancedCharge a) :
    diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
      tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn [(r,1)])
      (occupationSparseColumn (tabiaProbeAnchorColumn c)) = 0 :=
  tabia_unbalanced_row_against_balanced_column d r (tabiaProbeAnchorColumn c)
    (tabia_probe_anchor_column_balanced c) a h

end WernerNPT.Tabia
