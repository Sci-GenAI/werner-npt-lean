import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check30 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 30 = true := by
  native_decide

private theorem check31 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 31 = true := by
  native_decide

private theorem check32 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 32 = true := by
  native_decide

private theorem check33 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 33 = true := by
  native_decide

private theorem check34 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 34 = true := by
  native_decide

private theorem check35 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 35 = true := by
  native_decide

private theorem check36 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 36 = true := by
  native_decide

private theorem check37 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 37 = true := by
  native_decide

private theorem check38 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 38 = true := by
  native_decide

private theorem check39 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 39 = true := by
  native_decide

theorem tabia_native_anchor_range_03 (i : Fin 10)
    (hk : i.val+30 ≠ 24) (hi : i.val+30 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+30,by omega⟩ = true := by
  fin_cases i
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39

end WernerNPT.Tabia
