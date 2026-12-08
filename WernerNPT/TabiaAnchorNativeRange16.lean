import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check160 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 160 = true := by
  native_decide

private theorem check161 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 161 = true := by
  native_decide

private theorem check162 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 162 = true := by
  native_decide

private theorem check163 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 163 = true := by
  native_decide

private theorem check164 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 164 = true := by
  native_decide

private theorem check165 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 165 = true := by
  native_decide

private theorem check166 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 166 = true := by
  native_decide

private theorem check167 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 167 = true := by
  native_decide

private theorem check168 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 168 = true := by
  native_decide

private theorem check169 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 169 = true := by
  native_decide

theorem tabia_native_anchor_range_16 (i : Fin 10)
    (hk : i.val+160 ≠ 24) (hi : i.val+160 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+160,by omega⟩ = true := by
  fin_cases i
  · exact check160
  · exact check161
  · exact check162
  · exact check163
  · exact check164
  · exact check165
  · exact check166
  · exact check167
  · exact check168
  · exact check169

end WernerNPT.Tabia
