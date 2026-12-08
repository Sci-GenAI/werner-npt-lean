import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check280 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 280 = true := by
  native_decide

private theorem check281 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 281 = true := by
  native_decide

private theorem check282 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 282 = true := by
  native_decide

private theorem check283 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 283 = true := by
  native_decide

private theorem check284 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 284 = true := by
  native_decide

private theorem check285 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 285 = true := by
  native_decide

private theorem check286 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 286 = true := by
  native_decide

private theorem check287 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 287 = true := by
  native_decide

private theorem check288 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 288 = true := by
  native_decide

private theorem check289 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 289 = true := by
  native_decide

theorem tabia_native_anchor_range_28 (i : Fin 10)
    (hk : i.val+280 ≠ 24) (hi : i.val+280 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+280,by omega⟩ = true := by
  fin_cases i
  · exact check280
  · exact check281
  · exact check282
  · exact check283
  · exact check284
  · exact check285
  · exact check286
  · exact check287
  · exact check288
  · exact check289

end WernerNPT.Tabia
