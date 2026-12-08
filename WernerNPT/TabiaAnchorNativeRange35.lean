import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check350 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 350 = true := by
  native_decide

private theorem check351 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 351 = true := by
  native_decide

private theorem check352 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 352 = true := by
  native_decide

private theorem check353 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 353 = true := by
  native_decide

private theorem check354 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 354 = true := by
  native_decide

private theorem check355 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 355 = true := by
  native_decide

private theorem check356 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 356 = true := by
  native_decide

private theorem check357 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 357 = true := by
  native_decide

private theorem check358 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 358 = true := by
  native_decide

private theorem check359 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 359 = true := by
  native_decide

theorem tabia_native_anchor_range_35 (i : Fin 10)
    (hk : i.val+350 ≠ 24) (hi : i.val+350 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+350,by omega⟩ = true := by
  fin_cases i
  · exact check350
  · exact check351
  · exact check352
  · exact check353
  · exact check354
  · exact check355
  · exact check356
  · exact check357
  · exact check358
  · exact check359

end WernerNPT.Tabia
