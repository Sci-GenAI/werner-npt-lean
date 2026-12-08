import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check40 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 40 = true := by
  native_decide

private theorem check41 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 41 = true := by
  native_decide

private theorem check42 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 42 = true := by
  native_decide

private theorem check43 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 43 = true := by
  native_decide

private theorem check44 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 44 = true := by
  native_decide

private theorem check45 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 45 = true := by
  native_decide

private theorem check46 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 46 = true := by
  native_decide

private theorem check47 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 47 = true := by
  native_decide

private theorem check48 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 48 = true := by
  native_decide

private theorem check49 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 49 = true := by
  native_decide

theorem tabia_native_anchor_range_04 (i : Fin 10)
    (hk : i.val+40 ≠ 24) (hi : i.val+40 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+40,by omega⟩ = true := by
  fin_cases i
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49

end WernerNPT.Tabia
