import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check100 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 100 = true := by
  native_decide

private theorem check101 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 101 = true := by
  native_decide

private theorem check102 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 102 = true := by
  native_decide

private theorem check103 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 103 = true := by
  native_decide

private theorem check104 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 104 = true := by
  native_decide

private theorem check105 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 105 = true := by
  native_decide

private theorem check106 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 106 = true := by
  native_decide

private theorem check107 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 107 = true := by
  native_decide

private theorem check108 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 108 = true := by
  native_decide

private theorem check109 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 109 = true := by
  native_decide

theorem tabia_native_anchor_range_10 (i : Fin 10)
    (hk : i.val+100 ≠ 24) (hi : i.val+100 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+100,by omega⟩ = true := by
  fin_cases i
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109

end WernerNPT.Tabia
