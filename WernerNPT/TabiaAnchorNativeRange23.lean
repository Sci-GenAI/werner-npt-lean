import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check230 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 230 = true := by
  native_decide

private theorem check231 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 231 = true := by
  native_decide

private theorem check232 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 232 = true := by
  native_decide

private theorem check233 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 233 = true := by
  native_decide

private theorem check234 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 234 = true := by
  native_decide

private theorem check235 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 235 = true := by
  native_decide

private theorem check236 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 236 = true := by
  native_decide

private theorem check237 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 237 = true := by
  native_decide

private theorem check238 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 238 = true := by
  native_decide

private theorem check239 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 239 = true := by
  native_decide

theorem tabia_native_anchor_range_23 (i : Fin 10)
    (hk : i.val+230 ≠ 24) (hi : i.val+230 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+230,by omega⟩ = true := by
  fin_cases i
  · exact check230
  · exact check231
  · exact check232
  · exact check233
  · exact check234
  · exact check235
  · exact check236
  · exact check237
  · exact check238
  · exact check239

end WernerNPT.Tabia
