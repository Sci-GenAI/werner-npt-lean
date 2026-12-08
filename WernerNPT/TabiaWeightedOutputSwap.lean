import WernerNPT.TabiaOutputSwapVerified
import WernerNPT.TabiaAssemblyCoefficientAudit

open scoped BigOperators

namespace WernerNPT.Tabia

private def tabiaOutputSwapEquiv : Equiv.Perm TabiaDiagram where
  toFun := tabiaAssemblyOutputSwap
  invFun := tabiaAssemblyOutputSwap
  left_inv := tabiaAssemblyOutputSwap_involutive
  right_inv := tabiaAssemblyOutputSwap_involutive

/-- Reindexing the integer weights by output swap agrees with physically
swapping the output occupation labels in the weighted matrix. -/
theorem tabia_weighted_output_swap (w : TabiaDiagram → ℤ) (r t : TabiaCoreBasis) :
    (∑ d, w d * (tabiaCoreDiagram d (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) : ℤ)) =
      ∑ d, w (tabiaAssemblyOutputSwap d) * (tabiaCoreDiagram d r t : ℤ) := by
  apply Fintype.sum_equiv tabiaOutputSwapEquiv
  intro d
  change w d * (tabiaCoreDiagram d (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) : ℤ) =
    w (tabiaAssemblyOutputSwap (tabiaAssemblyOutputSwap d)) *
      (tabiaCoreDiagram (tabiaAssemblyOutputSwap d) r t : ℤ)
  rw [tabiaAssemblyOutputSwap_involutive,tabia_output_swap_diagram]

end WernerNPT.Tabia
