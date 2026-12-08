import WernerNPT.TabiaBalancedPrincipalTest
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- The flat certificate numbers list the false flag first and then
the true flag, each in the existing balanced row order. -/
def tabiaBalancedFlatIndex (r : Bool × Fin 716) : Fin 1432 :=
  ⟨(if r.1 then 716 else 0) + r.2.val, by
    have hl := r.2.isLt
    cases r.1 <;> simp <;> omega⟩

def tabiaBalancedUnflatten (r : Fin 1432) : Bool × Fin 716 :=
  (decide (716 ≤ r.val), ⟨r.val % 716, Nat.mod_lt _ (by decide)⟩)

theorem tabia_balanced_unflatten_flatten (r : Bool × Fin 716) :
    tabiaBalancedUnflatten (tabiaBalancedFlatIndex r) = r := by
  rcases r with ⟨b,i⟩
  have hi := i.isLt
  apply Prod.ext
  · cases b <;> simp [tabiaBalancedUnflatten,tabiaBalancedFlatIndex,hi.not_ge]
  · apply Fin.ext
    cases b
    · simpa [tabiaBalancedUnflatten,tabiaBalancedFlatIndex] using Nat.mod_eq_of_lt hi
    · change (716+i.val)%716=i.val
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]

/-- The denominator used for the physical integer test coefficients. -/
def tabiaBalancedTestDenominator (test : Fin 3) : ℕ :=
  if test=0 then tabiaDiagramDenominator else 837265057 * tabiaDiagramDenominator

theorem tabia_balanced_test_denominator_pos (test : Fin 3) :
    0 < tabiaBalancedTestDenominator test := by
  fin_cases test <;> decide

/-- These are the dyadic changes of coordinates used by the
balanced certificates. Only their positivity is needed for transfer. -/
def tabiaBalancedDyadicExponent (r : Bool × Fin 716) : ℕ :=
  let t := tabiaBalancedCore r.2
  let a := tabiaOccupationMultiplicity t.1.1 * tabiaOccupationMultiplicity t.1.2 - 1
  if a=0 then 0 else (Nat.log2 a+2)/2

/-- The exact rational matrix from which the flat integer certificate
is rounded. -/
noncomputable def tabiaExactBalancedDyadicTest (test : Fin 3) :
    Matrix (Fin 1432) (Fin 1432) ℂ :=
  Matrix.of fun i j =>
    let r := tabiaBalancedUnflatten i
    let t := tabiaBalancedUnflatten j
    let n := tabiaMatchedAssemblyMatrix test (tabiaBalancedMatchedIndex r) (tabiaBalancedMatchedIndex t)
    let d : ℕ := tabiaBalancedTestDenominator test *
      2^(tabiaBalancedDyadicExponent r) * 2^(tabiaBalancedDyadicExponent t)
    (((n:ℝ)*2^50/(d:ℝ) : ℝ) : ℂ)

private noncomputable def tabiaBalancedDyadicScale : Matrix (Bool × Fin 716) (Bool × Fin 716) ℂ :=
  diagonal fun r => ((((2:ℝ)^tabiaBalancedDyadicExponent r)⁻¹ : ℝ) : ℂ)

private noncomputable def tabiaBalancedDyadicUnscale : Matrix (Bool × Fin 716) (Bool × Fin 716) ℂ :=
  diagonal fun r => (((2:ℝ)^tabiaBalancedDyadicExponent r : ℝ) : ℂ)

theorem tabia_exact_balanced_dyadic_congruence (test : Fin 3) :
    (tabiaExactBalancedDyadicTest test).submatrix tabiaBalancedFlatIndex tabiaBalancedFlatIndex =
      ((2:ℝ)^50/(tabiaBalancedTestDenominator test:ℝ)) •
        (tabiaBalancedDyadicScale * tabiaBalancedIntegerTest test * tabiaBalancedDyadicScale) := by
  apply Matrix.ext
  intro r t
  simp only [Matrix.submatrix_apply, tabiaExactBalancedDyadicTest, Matrix.of_apply,
    tabia_balanced_unflatten_flatten, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Matrix.smul_apply, tabiaBalancedDyadicScale, Matrix.mul_diagonal, Matrix.diagonal_mul,
    tabiaBalancedIntegerTest, tabiaIntegerTestComplex, Matrix.map_apply, Int.coe_castRingHom]
  simp only [Complex.real_smul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hd : (tabiaBalancedTestDenominator test : ℝ) ≠ 0 :=
    by exact_mod_cast (tabia_balanced_test_denominator_pos test).ne'
  have hr : (2:ℝ)^tabiaBalancedDyadicExponent r ≠ 0 := by positivity
  have ht : (2:ℝ)^tabiaBalancedDyadicExponent t ≠ 0 := by positivity
  field_simp [hd,hr,ht]
  <;> ring

/-- An exact dyadic certificate proves positivity of the original
canonical physical principal matrix. -/
theorem tabia_balanced_integer_test_psd_of_dyadic (test : Fin 3)
    (h : (tabiaExactBalancedDyadicTest test).PosSemidef) :
    (tabiaBalancedIntegerTest test).PosSemidef := by
  let S := tabiaBalancedDyadicScale
  let U := tabiaBalancedDyadicUnscale
  let c : ℝ := 2^50/(tabiaBalancedTestDenominator test:ℝ)
  let B := tabiaBalancedIntegerTest test
  have hPos : 0<c := by
    have hd : (0:ℝ)<(tabiaBalancedTestDenominator test:ℝ) :=
      by exact_mod_cast tabia_balanced_test_denominator_pos test
    exact div_pos (by positivity) hd
  have hScaled : (c • (S*B*S)).PosSemidef := by
    simpa only [tabia_exact_balanced_dyadic_congruence,c,S,B] using h.submatrix tabiaBalancedFlatIndex
  have hUnscaled : (S*B*S).PosSemidef := by
    have h' := hScaled.smul (inv_nonneg.mpr hPos.le)
    rwa [← mul_smul, inv_mul_cancel₀ hPos.ne', one_smul] at h'
  have hU : Uᴴ=U := by
    apply Matrix.ext
    intro i j
    by_cases he : i=j
    · subst j
      simp [U,tabiaBalancedDyadicUnscale,Matrix.conjTranspose_apply]
    · simp [U,tabiaBalancedDyadicUnscale,Matrix.conjTranspose_apply,he,Ne.symm he]
  have hRight : S*U=1 := by
    unfold S U tabiaBalancedDyadicScale tabiaBalancedDyadicUnscale
    rw [Matrix.diagonal_mul_diagonal']
    have hpoint (r : Bool × Fin 716) : (((2:ℝ)^tabiaBalancedDyadicExponent r)⁻¹ : ℝ) *
        (2:ℝ)^tabiaBalancedDyadicExponent r=1 := inv_mul_cancel₀ (by positivity)
    simp only [← Complex.ofReal_mul,hpoint,Complex.ofReal_one,Matrix.diagonal_one]
  have hLeft : U*S=1 := by
    unfold U S tabiaBalancedDyadicUnscale tabiaBalancedDyadicScale
    rw [Matrix.diagonal_mul_diagonal']
    have hpoint (r : Bool × Fin 716) : (2:ℝ)^tabiaBalancedDyadicExponent r *
        ((2:ℝ)^tabiaBalancedDyadicExponent r)⁻¹=1 := mul_inv_cancel₀ (by positivity)
    simp only [← Complex.ofReal_mul,hpoint,Complex.ofReal_one,Matrix.diagonal_one]
  have hB := hUnscaled.conjTranspose_mul_mul_same U
  rw [hU] at hB
  have he : U*(S*B*S)*U = B := by
    calc
      _ = (U*S)*B*(S*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLeft,hRight,Matrix.one_mul,Matrix.mul_one]
  rwa [he] at hB

end WernerNPT.Tabia
