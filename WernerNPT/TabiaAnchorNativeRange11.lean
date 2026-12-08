import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check110 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 110 = true := by
  native_decide

private theorem check111 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 111 = true := by
  native_decide

private theorem check112 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 112 = true := by
  native_decide

private theorem check113 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 113 = true := by
  native_decide

private theorem check114 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 114 = true := by
  native_decide

private theorem check115 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 115 = true := by
  native_decide

private theorem check116 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 116 = true := by
  native_decide

private theorem check117 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 117 = true := by
  native_decide

private theorem check118 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 118 = true := by
  native_decide

private theorem check119 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 119 = true := by
  native_decide

theorem tabia_native_anchor_range_11 (i : Fin 10)
    (hk : i.val+110 ≠ 24) (hi : i.val+110 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+110,by omega⟩ = true := by
  fin_cases i
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119

end WernerNPT.Tabia
