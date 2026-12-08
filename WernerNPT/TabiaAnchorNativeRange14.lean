import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check140 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 140 = true := by
  native_decide

private theorem check141 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 141 = true := by
  native_decide

private theorem check142 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 142 = true := by
  native_decide

private theorem check143 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 143 = true := by
  native_decide

private theorem check144 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 144 = true := by
  native_decide

private theorem check145 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 145 = true := by
  native_decide

private theorem check146 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 146 = true := by
  native_decide

private theorem check147 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 147 = true := by
  native_decide

private theorem check148 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 148 = true := by
  native_decide

private theorem check149 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 149 = true := by
  native_decide

theorem tabia_native_anchor_range_14 (i : Fin 10)
    (hk : i.val+140 ≠ 24) (hi : i.val+140 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+140,by omega⟩ = true := by
  fin_cases i
  · exact check140
  · exact check141
  · exact check142
  · exact check143
  · exact check144
  · exact check145
  · exact check146
  · exact check147
  · exact check148
  · exact check149

end WernerNPT.Tabia
