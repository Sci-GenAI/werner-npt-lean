import WernerNPT.TabiaCertificateDiagramTransforms
import WernerNPT.TabiaThirdCoefficientIdentity

open scoped BigOperators

namespace WernerNPT.Tabia

private theorem tabia_third_cross_coefficient (d : TabiaDiagram) :
    tabiaAssemblyScaledCross 2 d =
      -837265057 * tabiaCrossNumerator (tabiaAssemblyAdjoint (tabiaAssemblyInputTranspose d)) := by
  unfold tabiaAssemblyScaledCross
  simp only [zero_sub,neg_mul,tabiaAssemblyAdjoint,tabiaAssemblyInputTranspose]

private theorem weighted_double_sub {I : Type*} [Fintype I]
    (a b c f : I → ℤ) (v : ℤ) (h : ∀ i, 2*a i=b i-v*c i) :
    2 * (∑ i, a i*f i) = (∑ i, b i*f i)-v*(∑ i,c i*f i) := by
  calc
    _ = ∑ i, (2*a i)*f i := by simp only [Finset.mul_sum,mul_assoc]
    _ = ∑ i, (b i-v*c i)*f i := by simp only [h]
    _ = _ := by simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000 in
/-- The third diagonal block is the physical input transpose of the
diagonal obtained from the second test minus the scaled defect. -/
theorem tabia_third_test_diagonal_of_checks
    (checks : ∀ d, tabiaInputTransposeCountsCheck d = true) (r t : TabiaCoreBasis) :
    2 * (∑ d, tabiaAssemblyScaledDiagonal 2 d * (tabiaCoreDiagram d r t : ℤ)) =
      (∑ d, tabiaAssemblyScaledDiagonal 1 d *
        (tabiaCoreDiagram d (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2 : ℤ)) -
      837265057 * tabiaCoreDefectNumerator (tabiaInputTransposePair r t).1
        (tabiaInputTransposePair r t).2 := by
  have h := @weighted_double_sub TabiaDiagram inferInstance (tabiaAssemblyScaledDiagonal 2)
    (tabiaAssemblyScaledDiagonal 1 ∘ tabiaAssemblyInputTranspose)
    (tabiaDefectNumerator ∘ tabiaAssemblyInputTranspose)
    (fun d => (tabiaCoreDiagram d r t : ℤ)) 837265057 tabia_third_diagonal_coefficients
  have h₁ := tabia_weighted_input_transpose_of_checks checks (tabiaAssemblyScaledDiagonal 1) r t
  have h₂ := tabia_weighted_input_transpose_of_checks checks tabiaDefectNumerator r t
  have hCore : tabiaCoreDefectNumerator =
      Matrix.of (fun (i j : TabiaCoreBasis) =>
        ∑ d : TabiaDiagram, tabiaDefectNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [hCore,Matrix.of_apply,h₁,h₂]
  exact h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000 in
/-- The third cross block transposes the physical input indices
and uses the adjoint of the original cross block. -/
theorem tabia_third_test_cross_of_checks
    (checksPT : ∀ d, tabiaInputTransposeCountsCheck d = true)
    (checksAdj : ∀ d, tabiaAdjointCountsCheck d = true) (r t : TabiaCoreBasis) :
    (∑ d, tabiaAssemblyScaledCross 2 d * (tabiaCoreDiagram d r t : ℤ)) =
      -837265057 * tabiaCoreCrossNumerator (tabiaInputTransposePair r t).2
        (tabiaInputTransposePair r t).1 := by
  let w (d : TabiaDiagram) : ℤ := -837265057 * tabiaCrossNumerator d
  let p := tabiaInputTransposePair r t
  have hCoeff : tabiaAssemblyScaledCross 2 =
      (w ∘ tabiaAssemblyAdjoint) ∘ tabiaAssemblyInputTranspose := by
    funext d
    exact tabia_third_cross_coefficient d
  have hPT := tabia_weighted_input_transpose_of_checks checksPT (w ∘ tabiaAssemblyAdjoint) r t
  have hAdj := tabia_weighted_adjoint_of_checks checksAdj w p.1 p.2
  have hCore : tabiaCoreCrossNumerator =
      Matrix.of (fun (i j : TabiaCoreBasis) =>
        ∑ d : TabiaDiagram, tabiaCrossNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [hCoeff,hCore,Matrix.of_apply]
  change (∑ d, (w ∘ tabiaAssemblyAdjoint) (tabiaAssemblyInputTranspose d) *
    (tabiaCoreDiagram d r t : ℤ)) = _
  rw [← hPT]
  change (∑ d, w (tabiaAssemblyAdjoint d) * (tabiaCoreDiagram d p.1 p.2 : ℤ)) = _
  rw [← hAdj]
  simp only [w,p,Finset.mul_sum,mul_assoc]

end WernerNPT.Tabia
