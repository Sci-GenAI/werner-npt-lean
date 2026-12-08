import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check380 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 380 = true := by
  native_decide

private theorem check381 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 381 = true := by
  native_decide

private theorem check382 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 382 = true := by
  native_decide

private theorem check383 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 383 = true := by
  native_decide

private theorem check384 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 384 = true := by
  native_decide

private theorem check385 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 385 = true := by
  native_decide

private theorem check386 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 386 = true := by
  native_decide

private theorem check387 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 387 = true := by
  native_decide

private theorem check388 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 388 = true := by
  native_decide

private theorem check389 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 389 = true := by
  native_decide

theorem tabia_native_anchor_range_38 (i : Fin 10)
    (hk : i.val+380 ≠ 24) (hi : i.val+380 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+380,by omega⟩ = true := by
  fin_cases i
  · exact check380
  · exact check381
  · exact check382
  · exact check383
  · exact check384
  · exact check385
  · exact check386
  · exact check387
  · exact check388
  · exact check389

end WernerNPT.Tabia
