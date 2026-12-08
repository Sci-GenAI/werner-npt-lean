import WernerNPT.TabiaPhysicalWeightPSD
import WernerNPT.TabiaAdjointCountsVerified
import WernerNPT.TabiaWeightedOutputSwap

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabia_assembly_diagonal_adjoint (test : Fin 3) :
    ∀ d, tabiaAssemblyScaledDiagonal test (tabiaAssemblyAdjoint d) =
      tabiaAssemblyScaledDiagonal test d := by
  revert test
  decide +kernel

private theorem weighted_diagonal_symmetric
    (w : TabiaDiagram → ℤ)
    (hw : ∀ d, w (tabiaAssemblyAdjoint d)=w d)
    (r t : TabiaCoreBasis) :
    (∑ d, w d * (tabiaCoreDiagram d t r : ℤ)) =
      ∑ d, w d * (tabiaCoreDiagram d r t : ℤ) := by
  simpa only [hw] using tabia_weighted_adjoint_of_checks tabia_adjoint_counts_verified w r t

private theorem swapped_diagonal_symmetric
    (w : TabiaDiagram → ℤ)
    (hw : ∀ d, w (tabiaAssemblyAdjoint d)=w d)
    (r t : TabiaCoreBasis) :
    (∑ d, w (tabiaAssemblyOutputSwap d) * (tabiaCoreDiagram d t r : ℤ)) =
      ∑ d, w (tabiaAssemblyOutputSwap d) * (tabiaCoreDiagram d r t : ℤ) := by
  rw [← tabia_weighted_output_swap w t r, ← tabia_weighted_output_swap w r t]
  exact weighted_diagonal_symmetric w hw (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t)

set_option maxRecDepth 15000 in
/-- All three assembled matched tests are Hermitian on the physical basis. -/
theorem tabia_integer_test_hermitian (test : Fin 3) :
    (tabiaIntegerTestComplex test).IsHermitian := by
  apply Matrix.ext
  rintro ⟨f,r⟩ ⟨g,t⟩
  let w := tabiaAssemblyScaledDiagonal test
  have hw := tabia_assembly_diagonal_adjoint test
  have hDirect := congrArg (fun z : ℤ => (z : ℂ)) (weighted_diagonal_symmetric w hw r t)
  have hSwapped := congrArg (fun z : ℤ => (z : ℂ)) (swapped_diagonal_symmetric w hw r t)
  cases f <;> cases g <;>
    simp only [Matrix.conjTranspose_apply, tabiaIntegerTestComplex, tabiaMatchedAssemblyMatrix,
      Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, star_intCast] <;>
    first | exact hDirect | exact hSwapped

end WernerNPT.Tabia
