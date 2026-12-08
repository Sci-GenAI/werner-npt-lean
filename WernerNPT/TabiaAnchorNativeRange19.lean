import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check190 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 190 = true := by
  native_decide

private theorem check191 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 191 = true := by
  native_decide

private theorem check192 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 192 = true := by
  native_decide

private theorem check193 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 193 = true := by
  native_decide

private theorem check194 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 194 = true := by
  native_decide

private theorem check195 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 195 = true := by
  native_decide

private theorem check196 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 196 = true := by
  native_decide

private theorem check197 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 197 = true := by
  native_decide

private theorem check198 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 198 = true := by
  native_decide

private theorem check199 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 199 = true := by
  native_decide

theorem tabia_native_anchor_range_19 (i : Fin 10)
    (hk : i.val+190 ≠ 24) (hi : i.val+190 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+190,by omega⟩ = true := by
  fin_cases i
  · exact check190
  · exact check191
  · exact check192
  · exact check193
  · exact check194
  · exact check195
  · exact check196
  · exact check197
  · exact check198
  · exact check199

end WernerNPT.Tabia
