import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check70 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 70 = true := by
  native_decide

private theorem check71 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 71 = true := by
  native_decide

private theorem check72 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 72 = true := by
  native_decide

private theorem check73 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 73 = true := by
  native_decide

private theorem check74 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 74 = true := by
  native_decide

private theorem check75 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 75 = true := by
  native_decide

private theorem check76 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 76 = true := by
  native_decide

private theorem check77 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 77 = true := by
  native_decide

private theorem check78 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 78 = true := by
  native_decide

private theorem check79 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 79 = true := by
  native_decide

theorem tabia_native_anchor_range_07 (i : Fin 10)
    (hk : i.val+70 ≠ 24) (hi : i.val+70 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+70,by omega⟩ = true := by
  fin_cases i
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79

end WernerNPT.Tabia
