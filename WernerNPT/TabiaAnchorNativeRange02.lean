import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check20 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 20 = true := by
  native_decide

private theorem check21 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 21 = true := by
  native_decide

private theorem check22 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 22 = true := by
  native_decide

private theorem check23 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 23 = true := by
  native_decide

private theorem check25 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 25 = true := by
  native_decide

private theorem check26 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 26 = true := by
  native_decide

private theorem check27 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 27 = true := by
  native_decide

private theorem check28 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 28 = true := by
  native_decide

private theorem check29 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 29 = true := by
  native_decide

theorem tabia_native_anchor_range_02 (i : Fin 10)
    (hk : i.val+20 ≠ 24) (hi : i.val+20 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+20,by omega⟩ = true := by
  fin_cases i
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact (hk (by decide)).elim
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29

end WernerNPT.Tabia
