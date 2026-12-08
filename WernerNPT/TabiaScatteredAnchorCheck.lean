import WernerNPT.TabiaPreparedContraction
import WernerNPT.TabiaExactAnchorProbes
import WernerNPT.TabiaAnchorTableLookup

namespace WernerNPT.Tabia

/-- Compare both anchor columns on every balanced occupation,
computing the whole output column once per diagram. -/
def tabiaAnchorDiagramCheck (rows : Vector TabiaCoreBasis 716) (d : TabiaDiagram) : Bool :=
  (List.finRange 2).all fun c =>
    let column := tabiaScatteredColumnMeasure d (tabiaProbeAnchorColumn c)
    (List.finRange 716).all fun i => tabiaScatteredColumnValue column (rows.get i) == tabiaAnchorTableEntry c i d

theorem tabia_physical_anchor_entries_of_check (d : TabiaDiagram)
    (h : tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) d = true)
    (c : Fin 2) (i : Fin 716) :
    diagramOccupationBilinear tabiaInputTransposeSites
      (tabiaDiagramPermutation d) tabiaSiteGroup tabiaCoreOccupation
      (occupationSparseColumn [(tabiaBalancedCore i,1)])
      (occupationSparseColumn (tabiaProbeAnchorColumn c)) = tabiaAnchorTableEntry c i d := by
  unfold tabiaAnchorDiagramCheck at h
  have hc := (List.all_eq_true.mp h) c (List.mem_finRange c)
  have hi := beq_iff_eq.mp ((List.all_eq_true.mp hc) i (List.mem_finRange i))
  have hr : (Vector.ofFn tabiaBalancedCore).get i = tabiaBalancedCore i := by
    change (Vector.ofFn tabiaBalancedCore)[i.val]'(i.isLt) = tabiaBalancedCore i
    rw [Vector.getElem_ofFn]
  rw [hr] at hi
  have hbal : TabiaBalancedColumn [(tabiaBalancedCore i,1)] := by
    intro t ht a
    rcases List.mem_singleton.mp ht with rfl
    exact tabia_balanced_core_charge i a
  rw [← tabia_scattered_column_eq_physical d _ _ hbal]
  exact hi

end WernerNPT.Tabia
