import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check210 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 210 = true := by
  native_decide

private theorem check211 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 211 = true := by
  native_decide

private theorem check212 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 212 = true := by
  native_decide

private theorem check213 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 213 = true := by
  native_decide

private theorem check214 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 214 = true := by
  native_decide

private theorem check215 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 215 = true := by
  native_decide

private theorem check216 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 216 = true := by
  native_decide

private theorem check217 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 217 = true := by
  native_decide

private theorem check218 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 218 = true := by
  native_decide

private theorem check219 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 219 = true := by
  native_decide

theorem tabia_native_anchor_range_21 (i : Fin 10)
    (hk : i.val+210 ≠ 24) (hi : i.val+210 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+210,by omega⟩ = true := by
  fin_cases i
  · exact check210
  · exact check211
  · exact check212
  · exact check213
  · exact check214
  · exact check215
  · exact check216
  · exact check217
  · exact check218
  · exact check219

end WernerNPT.Tabia
