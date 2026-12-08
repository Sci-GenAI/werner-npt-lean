import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check360 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 360 = true := by
  native_decide

private theorem check361 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 361 = true := by
  native_decide

private theorem check362 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 362 = true := by
  native_decide

private theorem check363 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 363 = true := by
  native_decide

private theorem check364 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 364 = true := by
  native_decide

private theorem check365 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 365 = true := by
  native_decide

private theorem check366 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 366 = true := by
  native_decide

private theorem check367 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 367 = true := by
  native_decide

private theorem check368 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 368 = true := by
  native_decide

private theorem check369 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 369 = true := by
  native_decide

theorem tabia_native_anchor_range_36 (i : Fin 10)
    (hk : i.val+360 ≠ 24) (hi : i.val+360 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+360,by omega⟩ = true := by
  fin_cases i
  · exact check360
  · exact check361
  · exact check362
  · exact check363
  · exact check364
  · exact check365
  · exact check366
  · exact check367
  · exact check368
  · exact check369

end WernerNPT.Tabia
