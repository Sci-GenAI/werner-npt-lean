import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check340 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 340 = true := by
  native_decide

private theorem check341 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 341 = true := by
  native_decide

private theorem check342 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 342 = true := by
  native_decide

private theorem check343 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 343 = true := by
  native_decide

private theorem check344 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 344 = true := by
  native_decide

private theorem check345 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 345 = true := by
  native_decide

private theorem check346 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 346 = true := by
  native_decide

private theorem check347 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 347 = true := by
  native_decide

private theorem check348 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 348 = true := by
  native_decide

private theorem check349 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 349 = true := by
  native_decide

theorem tabia_native_anchor_range_34 (i : Fin 10)
    (hk : i.val+340 ≠ 24) (hi : i.val+340 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+340,by omega⟩ = true := by
  fin_cases i
  · exact check340
  · exact check341
  · exact check342
  · exact check343
  · exact check344
  · exact check345
  · exact check346
  · exact check347
  · exact check348
  · exact check349

end WernerNPT.Tabia
