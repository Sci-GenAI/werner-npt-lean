import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check320 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 320 = true := by
  native_decide

private theorem check321 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 321 = true := by
  native_decide

private theorem check322 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 322 = true := by
  native_decide

private theorem check323 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 323 = true := by
  native_decide

private theorem check324 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 324 = true := by
  native_decide

private theorem check325 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 325 = true := by
  native_decide

private theorem check326 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 326 = true := by
  native_decide

private theorem check327 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 327 = true := by
  native_decide

private theorem check328 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 328 = true := by
  native_decide

private theorem check329 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 329 = true := by
  native_decide

theorem tabia_native_anchor_range_32 (i : Fin 10)
    (hk : i.val+320 ≠ 24) (hi : i.val+320 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+320,by omega⟩ = true := by
  fin_cases i
  · exact check320
  · exact check321
  · exact check322
  · exact check323
  · exact check324
  · exact check325
  · exact check326
  · exact check327
  · exact check328
  · exact check329

end WernerNPT.Tabia
