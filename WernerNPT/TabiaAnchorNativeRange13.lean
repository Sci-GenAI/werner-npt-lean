import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check130 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 130 = true := by
  native_decide

private theorem check131 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 131 = true := by
  native_decide

private theorem check132 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 132 = true := by
  native_decide

private theorem check133 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 133 = true := by
  native_decide

private theorem check134 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 134 = true := by
  native_decide

private theorem check135 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 135 = true := by
  native_decide

private theorem check136 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 136 = true := by
  native_decide

private theorem check137 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 137 = true := by
  native_decide

private theorem check138 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 138 = true := by
  native_decide

private theorem check139 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 139 = true := by
  native_decide

theorem tabia_native_anchor_range_13 (i : Fin 10)
    (hk : i.val+130 ≠ 24) (hi : i.val+130 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+130,by omega⟩ = true := by
  fin_cases i
  · exact check130
  · exact check131
  · exact check132
  · exact check133
  · exact check134
  · exact check135
  · exact check136
  · exact check137
  · exact check138
  · exact check139

end WernerNPT.Tabia
