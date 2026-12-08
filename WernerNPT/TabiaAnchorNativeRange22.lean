import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check220 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 220 = true := by
  native_decide

private theorem check221 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 221 = true := by
  native_decide

private theorem check222 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 222 = true := by
  native_decide

private theorem check223 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 223 = true := by
  native_decide

private theorem check224 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 224 = true := by
  native_decide

private theorem check225 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 225 = true := by
  native_decide

private theorem check226 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 226 = true := by
  native_decide

private theorem check227 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 227 = true := by
  native_decide

private theorem check228 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 228 = true := by
  native_decide

private theorem check229 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 229 = true := by
  native_decide

theorem tabia_native_anchor_range_22 (i : Fin 10)
    (hk : i.val+220 ≠ 24) (hi : i.val+220 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+220,by omega⟩ = true := by
  fin_cases i
  · exact check220
  · exact check221
  · exact check222
  · exact check223
  · exact check224
  · exact check225
  · exact check226
  · exact check227
  · exact check228
  · exact check229

end WernerNPT.Tabia
