import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check10 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 10 = true := by
  native_decide

private theorem check11 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 11 = true := by
  native_decide

private theorem check12 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 12 = true := by
  native_decide

private theorem check13 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 13 = true := by
  native_decide

private theorem check14 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 14 = true := by
  native_decide

private theorem check15 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 15 = true := by
  native_decide

private theorem check16 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 16 = true := by
  native_decide

private theorem check17 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 17 = true := by
  native_decide

private theorem check18 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 18 = true := by
  native_decide

private theorem check19 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 19 = true := by
  native_decide

theorem tabia_native_anchor_range_01 (i : Fin 10)
    (hk : i.val+10 ≠ 24) (hi : i.val+10 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+10,by omega⟩ = true := by
  fin_cases i
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19

end WernerNPT.Tabia
