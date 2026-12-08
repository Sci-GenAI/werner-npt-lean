import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check370 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 370 = true := by
  native_decide

private theorem check371 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 371 = true := by
  native_decide

private theorem check372 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 372 = true := by
  native_decide

private theorem check373 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 373 = true := by
  native_decide

private theorem check374 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 374 = true := by
  native_decide

private theorem check375 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 375 = true := by
  native_decide

private theorem check376 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 376 = true := by
  native_decide

private theorem check377 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 377 = true := by
  native_decide

private theorem check378 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 378 = true := by
  native_decide

private theorem check379 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 379 = true := by
  native_decide

theorem tabia_native_anchor_range_37 (i : Fin 10)
    (hk : i.val+370 ≠ 24) (hi : i.val+370 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+370,by omega⟩ = true := by
  fin_cases i
  · exact check370
  · exact check371
  · exact check372
  · exact check373
  · exact check374
  · exact check375
  · exact check376
  · exact check377
  · exact check378
  · exact check379

end WernerNPT.Tabia
