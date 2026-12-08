import WernerNPT.TabiaMatchedCanonicalPositivity
import WernerNPT.TabiaMatchedTestsHermitian
import WernerNPT.TabiaBalancedDyadicMatrix
import WernerNPT.TabiaTriangularCertificate

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

noncomputable local instance instDecidableEqMatchedDyadic : DecidableEq TabiaMatchedBasis :=
  Classical.decEq _

private theorem assembled_integer_symmetric (test : Fin 3) (r t : TabiaMatchedBasis) :
    tabiaMatchedAssemblyMatrix test t r=tabiaMatchedAssemblyMatrix test r t := by
  have h := congrArg (fun A : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ => A r t)
    (tabia_integer_test_hermitian test).eq
  have hc :
      (tabiaMatchedAssemblyMatrix test t r : ℂ) = (tabiaMatchedAssemblyMatrix test r t : ℂ) := by
    simpa only [Matrix.conjTranspose_apply, tabiaIntegerTestComplex, Matrix.map_apply,
      Int.coe_castRingHom, star_intCast] using h
  exact_mod_cast hc

private theorem real_weighted_symmetric {m : Type*} (A : Matrix m m ℤ)
    (b : m → ℝ) (c d : ℝ) (h : Aᵀ=A) :
    (Matrix.of (fun i j => (((A i j:ℝ)*c/(d*b i*b j) : ℝ) : ℂ))).IsHermitian := by
  apply Matrix.ext
  intro i j
  have hEntry : A j i=A i j := congrArg (fun B : Matrix m m ℤ => B i j) h
  simp only [Matrix.conjTranspose_apply,Matrix.of_apply,Complex.star_def,Complex.conj_ofReal,hEntry]
  congr 1
  ring

set_option maxRecDepth 14000 in
set_option maxHeartbeats 650000 in
/-- The exact dyadic matrix is Hermitian on the same numbered
physical balanced sector used for the rounded replay. -/
theorem tabia_exact_balanced_dyadic_hermitian (test : Fin 3) :
    (tabiaExactBalancedDyadicTest test).IsHermitian := by
  let idx := tabiaBalancedMatchedIndex ∘ tabiaBalancedUnflatten
  let A := (tabiaMatchedAssemblyMatrix test).submatrix idx idx
  let b (i : Fin 1432) := (2:ℝ)^tabiaBalancedDyadicExponent (tabiaBalancedUnflatten i)
  have hA : Aᵀ=A := by
    apply Matrix.ext
    intro i j
    exact assembled_integer_symmetric test (idx i) (idx j)
  have hh := real_weighted_symmetric A b (2^50) (tabiaBalancedTestDenominator test : ℝ) hA
  simpa only [tabiaExactBalancedDyadicTest,A,idx,b,Matrix.submatrix_apply,Function.comp_apply,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh

set_option maxRecDepth 14000 in
set_option maxHeartbeats 650000 in
/-- Integer rounding, a checked triangular change of basis, and its
congruence row margins certify the full physical matched test. -/
theorem tabia_matched_test_psd_of_dyadic_certificate (test : Fin 3)
    (T W : Matrix (Fin 1432) (Fin 1432) ℤ)
    (hTriangular : tabiaIntegerLowerTriangularCheck W = true)
    (hErr : ∀ i j, ‖tabiaExactBalancedDyadicTest test i j - (T i j : ℂ)‖ ≤ 1/2)
    (hMargin : ∀ i,
      let X := W*T*Wᵀ
      2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥
        (∑ k, |W i k|) * (∑ j, ∑ k, |W j k|)) :
    (tabiaIntegerTestComplex test).PosSemidef := by
  apply tabia_integer_test_psd_of_canonical_block test (tabia_integer_test_hermitian test)
  apply tabia_balanced_integer_test_psd_of_dyadic test
  exact tabia_posSemidef_of_integer_congruence_margin (tabiaExactBalancedDyadicTest test) T W
    (tabia_exact_balanced_dyadic_hermitian test)
    (tabia_isUnit_det_of_integer_lower_triangular_check W hTriangular) hErr hMargin

end WernerNPT.Tabia
