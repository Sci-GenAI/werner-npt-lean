import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check240 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 240 = true := by
  native_decide

private theorem check241 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 241 = true := by
  native_decide

private theorem check242 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 242 = true := by
  native_decide

private theorem check243 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 243 = true := by
  native_decide

private theorem check244 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 244 = true := by
  native_decide

private theorem check245 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 245 = true := by
  native_decide

private theorem check246 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 246 = true := by
  native_decide

private theorem check247 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 247 = true := by
  native_decide

private theorem check248 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 248 = true := by
  native_decide

private theorem check249 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 249 = true := by
  native_decide

theorem tabia_native_anchor_range_24 (i : Fin 10)
    (hk : i.val+240 ≠ 24) (hi : i.val+240 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+240,by omega⟩ = true := by
  fin_cases i
  · exact check240
  · exact check241
  · exact check242
  · exact check243
  · exact check244
  · exact check245
  · exact check246
  · exact check247
  · exact check248
  · exact check249

end WernerNPT.Tabia
