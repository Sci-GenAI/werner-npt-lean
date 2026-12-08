import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check50 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 50 = true := by
  native_decide

private theorem check51 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 51 = true := by
  native_decide

private theorem check52 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 52 = true := by
  native_decide

private theorem check53 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 53 = true := by
  native_decide

private theorem check54 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 54 = true := by
  native_decide

private theorem check55 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 55 = true := by
  native_decide

private theorem check56 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 56 = true := by
  native_decide

private theorem check57 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 57 = true := by
  native_decide

private theorem check58 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 58 = true := by
  native_decide

private theorem check59 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 59 = true := by
  native_decide

theorem tabia_native_anchor_range_05 (i : Fin 10)
    (hk : i.val+50 ≠ 24) (hi : i.val+50 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+50,by omega⟩ = true := by
  fin_cases i
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59

end WernerNPT.Tabia
