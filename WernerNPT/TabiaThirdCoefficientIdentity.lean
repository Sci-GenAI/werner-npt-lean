import WernerNPT.TabiaAssemblyCoefficients
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

private theorem doubled_difference (a b : ℤ) : 2*(a-b)=2*a-b-b := by
  omega

/-- The third diagonal has the same denominator as the second, with
one product contribution and the same defect contribution. -/
theorem tabia_third_diagonal_coefficients (d : TabiaDiagram) :
    2 * tabiaAssemblyScaledDiagonal 2 d =
      tabiaAssemblyScaledDiagonal 1 (tabiaAssemblyInputTranspose d) -
        837265057 * tabiaDefectNumerator (tabiaAssemblyInputTranspose d) :=
  doubled_difference _ (837265057 * tabiaDefectNumerator (tabiaAssemblyInputTranspose d))

end WernerNPT.Tabia
