import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check60 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 60 = true := by
  native_decide

private theorem check61 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 61 = true := by
  native_decide

private theorem check62 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 62 = true := by
  native_decide

private theorem check63 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 63 = true := by
  native_decide

private theorem check64 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 64 = true := by
  native_decide

private theorem check65 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 65 = true := by
  native_decide

private theorem check66 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 66 = true := by
  native_decide

private theorem check67 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 67 = true := by
  native_decide

private theorem check68 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 68 = true := by
  native_decide

private theorem check69 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 69 = true := by
  native_decide

theorem tabia_native_anchor_range_06 (i : Fin 10)
    (hk : i.val+60 ≠ 24) (hi : i.val+60 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+60,by omega⟩ = true := by
  fin_cases i
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69

end WernerNPT.Tabia
