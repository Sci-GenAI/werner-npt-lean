import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check80 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 80 = true := by
  native_decide

private theorem check81 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 81 = true := by
  native_decide

private theorem check82 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 82 = true := by
  native_decide

private theorem check83 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 83 = true := by
  native_decide

private theorem check84 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 84 = true := by
  native_decide

private theorem check85 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 85 = true := by
  native_decide

private theorem check86 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 86 = true := by
  native_decide

private theorem check87 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 87 = true := by
  native_decide

private theorem check88 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 88 = true := by
  native_decide

private theorem check89 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 89 = true := by
  native_decide

theorem tabia_native_anchor_range_08 (i : Fin 10)
    (hk : i.val+80 ≠ 24) (hi : i.val+80 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+80,by omega⟩ = true := by
  fin_cases i
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89

end WernerNPT.Tabia
