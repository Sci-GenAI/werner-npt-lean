import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check90 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 90 = true := by
  native_decide

private theorem check91 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 91 = true := by
  native_decide

private theorem check92 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 92 = true := by
  native_decide

private theorem check93 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 93 = true := by
  native_decide

private theorem check94 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 94 = true := by
  native_decide

private theorem check95 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 95 = true := by
  native_decide

private theorem check96 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 96 = true := by
  native_decide

private theorem check97 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 97 = true := by
  native_decide

private theorem check98 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 98 = true := by
  native_decide

private theorem check99 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 99 = true := by
  native_decide

theorem tabia_native_anchor_range_09 (i : Fin 10)
    (hk : i.val+90 ≠ 24) (hi : i.val+90 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+90,by omega⟩ = true := by
  fin_cases i
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
  · exact check98
  · exact check99

end WernerNPT.Tabia
