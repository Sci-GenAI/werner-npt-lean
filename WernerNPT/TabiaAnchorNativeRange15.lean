import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check150 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 150 = true := by
  native_decide

private theorem check151 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 151 = true := by
  native_decide

private theorem check152 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 152 = true := by
  native_decide

private theorem check153 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 153 = true := by
  native_decide

private theorem check154 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 154 = true := by
  native_decide

private theorem check155 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 155 = true := by
  native_decide

private theorem check156 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 156 = true := by
  native_decide

private theorem check157 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 157 = true := by
  native_decide

private theorem check158 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 158 = true := by
  native_decide

private theorem check159 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 159 = true := by
  native_decide

theorem tabia_native_anchor_range_15 (i : Fin 10)
    (hk : i.val+150 ≠ 24) (hi : i.val+150 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+150,by omega⟩ = true := by
  fin_cases i
  · exact check150
  · exact check151
  · exact check152
  · exact check153
  · exact check154
  · exact check155
  · exact check156
  · exact check157
  · exact check158
  · exact check159

end WernerNPT.Tabia
