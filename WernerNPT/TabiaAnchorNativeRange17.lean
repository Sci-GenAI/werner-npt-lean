import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check170 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 170 = true := by
  native_decide

private theorem check171 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 171 = true := by
  native_decide

private theorem check172 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 172 = true := by
  native_decide

private theorem check173 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 173 = true := by
  native_decide

private theorem check174 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 174 = true := by
  native_decide

private theorem check175 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 175 = true := by
  native_decide

private theorem check176 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 176 = true := by
  native_decide

private theorem check177 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 177 = true := by
  native_decide

private theorem check178 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 178 = true := by
  native_decide

private theorem check179 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 179 = true := by
  native_decide

theorem tabia_native_anchor_range_17 (i : Fin 10)
    (hk : i.val+170 ≠ 24) (hi : i.val+170 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+170,by omega⟩ = true := by
  fin_cases i
  · exact check170
  · exact check171
  · exact check172
  · exact check173
  · exact check174
  · exact check175
  · exact check176
  · exact check177
  · exact check178
  · exact check179

end WernerNPT.Tabia
