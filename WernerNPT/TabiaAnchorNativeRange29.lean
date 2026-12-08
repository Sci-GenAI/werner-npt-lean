import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check290 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 290 = true := by
  native_decide

private theorem check291 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 291 = true := by
  native_decide

private theorem check292 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 292 = true := by
  native_decide

private theorem check293 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 293 = true := by
  native_decide

private theorem check294 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 294 = true := by
  native_decide

private theorem check295 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 295 = true := by
  native_decide

private theorem check296 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 296 = true := by
  native_decide

private theorem check297 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 297 = true := by
  native_decide

private theorem check298 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 298 = true := by
  native_decide

private theorem check299 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 299 = true := by
  native_decide

theorem tabia_native_anchor_range_29 (i : Fin 10)
    (hk : i.val+290 ≠ 24) (hi : i.val+290 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+290,by omega⟩ = true := by
  fin_cases i
  · exact check290
  · exact check291
  · exact check292
  · exact check293
  · exact check294
  · exact check295
  · exact check296
  · exact check297
  · exact check298
  · exact check299

end WernerNPT.Tabia
