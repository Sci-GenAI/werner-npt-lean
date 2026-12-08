import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check260 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 260 = true := by
  native_decide

private theorem check261 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 261 = true := by
  native_decide

private theorem check262 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 262 = true := by
  native_decide

private theorem check263 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 263 = true := by
  native_decide

private theorem check264 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 264 = true := by
  native_decide

private theorem check265 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 265 = true := by
  native_decide

private theorem check266 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 266 = true := by
  native_decide

private theorem check267 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 267 = true := by
  native_decide

private theorem check268 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 268 = true := by
  native_decide

private theorem check269 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 269 = true := by
  native_decide

theorem tabia_native_anchor_range_26 (i : Fin 10)
    (hk : i.val+260 ≠ 24) (hi : i.val+260 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+260,by omega⟩ = true := by
  fin_cases i
  · exact check260
  · exact check261
  · exact check262
  · exact check263
  · exact check264
  · exact check265
  · exact check266
  · exact check267
  · exact check268
  · exact check269

end WernerNPT.Tabia
