import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check120 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 120 = true := by
  native_decide

private theorem check121 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 121 = true := by
  native_decide

private theorem check122 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 122 = true := by
  native_decide

private theorem check123 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 123 = true := by
  native_decide

private theorem check124 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 124 = true := by
  native_decide

private theorem check125 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 125 = true := by
  native_decide

private theorem check126 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 126 = true := by
  native_decide

private theorem check127 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 127 = true := by
  native_decide

private theorem check128 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 128 = true := by
  native_decide

private theorem check129 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 129 = true := by
  native_decide

theorem tabia_native_anchor_range_12 (i : Fin 10)
    (hk : i.val+120 ≠ 24) (hi : i.val+120 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+120,by omega⟩ = true := by
  fin_cases i
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
  · exact check128
  · exact check129

end WernerNPT.Tabia
