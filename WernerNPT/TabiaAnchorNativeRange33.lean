import WernerNPT.TabiaScatteredAnchorCheck
import Mathlib.Tactic.FinCases

namespace WernerNPT.Tabia

set_option maxHeartbeats 0

private theorem check330 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 330 = true := by
  native_decide

private theorem check331 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 331 = true := by
  native_decide

private theorem check332 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 332 = true := by
  native_decide

private theorem check333 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 333 = true := by
  native_decide

private theorem check334 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 334 = true := by
  native_decide

private theorem check335 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 335 = true := by
  native_decide

private theorem check336 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 336 = true := by
  native_decide

private theorem check337 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 337 = true := by
  native_decide

private theorem check338 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 338 = true := by
  native_decide

private theorem check339 :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) 339 = true := by
  native_decide

theorem tabia_native_anchor_range_33 (i : Fin 10)
    (hk : i.val+330 ≠ 24) (hi : i.val+330 ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+330,by omega⟩ = true := by
  fin_cases i
  · exact check330
  · exact check331
  · exact check332
  · exact check333
  · exact check334
  · exact check335
  · exact check336
  · exact check337
  · exact check338
  · exact check339

end WernerNPT.Tabia
