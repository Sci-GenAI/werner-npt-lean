import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check390 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 390 = true := by
  native_decide

private theorem check391 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 391 = true := by
  native_decide

private theorem check392 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 392 = true := by
  native_decide

private theorem check393 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 393 = true := by
  native_decide

private theorem check394 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 394 = true := by
  native_decide

private theorem check395 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 395 = true := by
  native_decide

private theorem check396 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 396 = true := by
  native_decide

theorem tabia_native_anchor_range_39 (i : Fin 8)
    (hk : i.val+390 ≠ 24) (hi : i.val+390 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+390,by omega⟩ = true := by
  fin_cases i
  · exact check390
  · exact check391
  · exact check392
  · exact check393
  · exact check394
  · exact check395
  · exact check396
  · exact (hi (by decide)).elim

end WernerNPT.Tabia
