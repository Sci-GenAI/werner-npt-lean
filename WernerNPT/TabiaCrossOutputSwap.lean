import WernerNPT.TabiaAdjointCountsVerified
import WernerNPT.TabiaWeightedOutputSwap
import WernerNPT.TabiaCrossCoefficientCheck

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem weighted_cross_transpose_swap
    (checks : ∀ d, tabiaAdjointCountsCheck d = true)
    (w : TabiaDiagram → ℤ) (hw : w ∘ tabiaAssemblyAdjoint = w ∘ tabiaAssemblyOutputSwap)
    (r t : TabiaCoreBasis) :
    (∑ d, w d * (tabiaCoreDiagram d t r : ℤ)) =
      ∑ d, w d * (tabiaCoreDiagram d (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) : ℤ) := by
  have ha := tabia_weighted_adjoint_of_checks checks w r t
  have hs := tabia_weighted_output_swap w r t
  change (∑ d, w d * (tabiaCoreDiagram d t r : ℤ)) =
      ∑ d, (w ∘ tabiaAssemblyAdjoint) d * (tabiaCoreDiagram d r t : ℤ) at ha
  change (∑ d, w d * (tabiaCoreDiagram d (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) : ℤ)) =
      ∑ d, (w ∘ tabiaAssemblyOutputSwap) d * (tabiaCoreDiagram d r t : ℤ) at hs
  rw [hw] at ha
  exact ha.trans hs.symm

set_option maxRecDepth 14000 in
set_option maxHeartbeats 90000 in
theorem tabia_cross_transpose_is_output_swap
    (hCoeff : ∀ d : TabiaDiagram, tabiaCrossNumerator (tabiaAssemblyAdjoint d) =
      tabiaCrossNumerator (tabiaAssemblyOutputSwap d)) (r t : TabiaCoreBasis) :
    tabiaCoreCrossNumerator t r =
      tabiaCoreCrossNumerator (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) := by
  have hDef : tabiaCoreCrossNumerator =
      Matrix.of (fun a b : TabiaCoreBasis =>
        ∑ d : TabiaDiagram, tabiaCrossNumerator d * (tabiaCoreDiagram d a b : ℤ)) := rfl
  rw [hDef, Matrix.of_apply, Matrix.of_apply]
  exact weighted_cross_transpose_swap tabia_adjoint_counts_verified tabiaCrossNumerator
    (funext hCoeff) r t

end WernerNPT.Tabia
