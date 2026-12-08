import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check300 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 300 = true := by
  native_decide

private theorem check301 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 301 = true := by
  native_decide

private theorem check302 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 302 = true := by
  native_decide

private theorem check303 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 303 = true := by
  native_decide

private theorem check304 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 304 = true := by
  native_decide

private theorem check305 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 305 = true := by
  native_decide

private theorem check306 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 306 = true := by
  native_decide

private theorem check307 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 307 = true := by
  native_decide

private theorem check308 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 308 = true := by
  native_decide

private theorem check309 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 309 = true := by
  native_decide

theorem tabia_native_anchor_range_30 (i : Fin 10)
    (hk : i.val+300 ≠ 24) (hi : i.val+300 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+300,by omega⟩ = true := by
  fin_cases i
  · exact check300
  · exact check301
  · exact check302
  · exact check303
  · exact check304
  · exact check305
  · exact check306
  · exact check307
  · exact check308
  · exact check309

end WernerNPT.Tabia
