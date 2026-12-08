import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check270 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 270 = true := by
  native_decide

private theorem check271 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 271 = true := by
  native_decide

private theorem check272 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 272 = true := by
  native_decide

private theorem check273 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 273 = true := by
  native_decide

private theorem check274 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 274 = true := by
  native_decide

private theorem check275 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 275 = true := by
  native_decide

private theorem check276 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 276 = true := by
  native_decide

private theorem check277 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 277 = true := by
  native_decide

private theorem check278 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 278 = true := by
  native_decide

private theorem check279 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 279 = true := by
  native_decide

theorem tabia_native_anchor_range_27 (i : Fin 10)
    (hk : i.val+270 ≠ 24) (hi : i.val+270 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+270,by omega⟩ = true := by
  fin_cases i
  · exact check270
  · exact check271
  · exact check272
  · exact check273
  · exact check274
  · exact check275
  · exact check276
  · exact check277
  · exact check278
  · exact check279

end WernerNPT.Tabia
