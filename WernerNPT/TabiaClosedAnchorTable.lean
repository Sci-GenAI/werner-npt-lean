import WernerNPT.TabiaExactAnchorProbes
import WernerNPT.TabiaAnchorTableLookup

namespace WernerNPT.Tabia

/-- The two closed physical diagrams can be checked independently of
the map-based contraction evaluator, for every balanced row. -/
def tabiaClosedAnchorEntry (completion : Bool) (c : Fin 2) (r : TabiaCoreBasis) : ℤ :=
  ((tabiaProbeAnchorColumn c).map fun q =>
    q.2 * (tabiaIdentityOrCompletionEntry completion r q.1 : ℤ)).sum

/-- A successful calculation with the closed entry formula proves
the physical table entry for the corresponding anchor column. -/
theorem tabia_closed_anchor_entry_eq_table (completion : Bool) (c : Fin 2) (i : Fin 716)
    (h : tabiaClosedAnchorEntry completion c (tabiaBalancedCore i) =
      tabiaAnchorTableEntry c i (tabiaIdentityOrCompletion completion)) :
    diagramOccupationBilinear tabiaInputTransposeSites
      (tabiaDiagramPermutation (tabiaIdentityOrCompletion completion))
      tabiaSiteGroup tabiaCoreOccupation
      (occupationSparseColumn [(tabiaBalancedCore i,1)])
      (occupationSparseColumn (tabiaProbeAnchorColumn c)) =
      tabiaAnchorTableEntry c i (tabiaIdentityOrCompletion completion) := by
  rw [tabia_identity_or_completion_sparse_contraction]
  simpa only [tabiaClosedAnchorEntry,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    one_mul,add_zero] using h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem tabia_closed_anchor_first_rows :
    ∀ (completion : Bool) (c : Fin 2) (i : Fin 8),
      tabiaClosedAnchorEntry completion c (tabiaBalancedCore ⟨i.val,by omega⟩) =
        tabiaAnchorTableEntry c ⟨i.val,by omega⟩ (tabiaIdentityOrCompletion completion) := by
  decide +kernel

end WernerNPT.Tabia
