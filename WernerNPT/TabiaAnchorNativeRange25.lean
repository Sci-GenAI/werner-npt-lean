import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check250 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 250 = true := by
  native_decide

private theorem check251 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 251 = true := by
  native_decide

private theorem check252 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 252 = true := by
  native_decide

private theorem check253 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 253 = true := by
  native_decide

private theorem check254 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 254 = true := by
  native_decide

private theorem check255 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 255 = true := by
  native_decide

private theorem check256 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 256 = true := by
  native_decide

private theorem check257 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 257 = true := by
  native_decide

private theorem check258 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 258 = true := by
  native_decide

private theorem check259 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 259 = true := by
  native_decide

theorem tabia_native_anchor_range_25 (i : Fin 10)
    (hk : i.val+250 ≠ 24) (hi : i.val+250 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+250,by omega⟩ = true := by
  fin_cases i
  · exact check250
  · exact check251
  · exact check252
  · exact check253
  · exact check254
  · exact check255
  · exact check256
  · exact check257
  · exact check258
  · exact check259

end WernerNPT.Tabia
