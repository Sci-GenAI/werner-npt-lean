import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check0 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 0 = true := by
  native_decide

private theorem check1 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 1 = true := by
  native_decide

private theorem check2 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 2 = true := by
  native_decide

private theorem check3 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 3 = true := by
  native_decide

private theorem check4 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 4 = true := by
  native_decide

private theorem check5 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 5 = true := by
  native_decide

private theorem check6 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 6 = true := by
  native_decide

private theorem check7 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 7 = true := by
  native_decide

private theorem check8 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 8 = true := by
  native_decide

private theorem check9 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 9 = true := by
  native_decide

theorem tabia_native_anchor_range_00 (i : Fin 10)
    (hk : i.val+0 ≠ 24) (hi : i.val+0 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+0,by omega⟩ = true := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9

end WernerNPT.Tabia
