import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check200 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 200 = true := by
  native_decide

private theorem check201 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 201 = true := by
  native_decide

private theorem check202 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 202 = true := by
  native_decide

private theorem check203 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 203 = true := by
  native_decide

private theorem check204 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 204 = true := by
  native_decide

private theorem check205 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 205 = true := by
  native_decide

private theorem check206 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 206 = true := by
  native_decide

private theorem check207 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 207 = true := by
  native_decide

private theorem check208 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 208 = true := by
  native_decide

private theorem check209 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 209 = true := by
  native_decide

theorem tabia_native_anchor_range_20 (i : Fin 10)
    (hk : i.val+200 ≠ 24) (hi : i.val+200 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+200,by omega⟩ = true := by
  fin_cases i
  · exact check200
  · exact check201
  · exact check202
  · exact check203
  · exact check204
  · exact check205
  · exact check206
  · exact check207
  · exact check208
  · exact check209

end WernerNPT.Tabia
