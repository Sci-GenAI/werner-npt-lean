import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check180 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 180 = true := by
  native_decide

private theorem check181 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 181 = true := by
  native_decide

private theorem check182 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 182 = true := by
  native_decide

private theorem check183 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 183 = true := by
  native_decide

private theorem check184 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 184 = true := by
  native_decide

private theorem check185 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 185 = true := by
  native_decide

private theorem check186 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 186 = true := by
  native_decide

private theorem check187 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 187 = true := by
  native_decide

private theorem check188 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 188 = true := by
  native_decide

private theorem check189 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 189 = true := by
  native_decide

theorem tabia_native_anchor_range_18 (i : Fin 10)
    (hk : i.val+180 ≠ 24) (hi : i.val+180 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+180,by omega⟩ = true := by
  fin_cases i
  · exact check180
  · exact check181
  · exact check182
  · exact check183
  · exact check184
  · exact check185
  · exact check186
  · exact check187
  · exact check188
  · exact check189

end WernerNPT.Tabia
