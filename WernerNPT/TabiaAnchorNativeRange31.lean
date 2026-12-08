import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check310 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 310 = true := by
  native_decide

private theorem check311 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 311 = true := by
  native_decide

private theorem check312 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 312 = true := by
  native_decide

private theorem check313 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 313 = true := by
  native_decide

private theorem check314 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 314 = true := by
  native_decide

private theorem check315 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 315 = true := by
  native_decide

private theorem check316 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 316 = true := by
  native_decide

private theorem check317 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 317 = true := by
  native_decide

private theorem check318 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 318 = true := by
  native_decide

private theorem check319 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 319 = true := by
  native_decide

theorem tabia_native_anchor_range_31 (i : Fin 10)
    (hk : i.val+310 ≠ 24) (hi : i.val+310 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+310,by omega⟩ = true := by
  fin_cases i
  · exact check310
  · exact check311
  · exact check312
  · exact check313
  · exact check314
  · exact check315
  · exact check316
  · exact check317
  · exact check318
  · exact check319

end WernerNPT.Tabia
