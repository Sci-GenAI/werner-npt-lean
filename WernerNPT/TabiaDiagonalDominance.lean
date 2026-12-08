import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

private theorem off_diagonal_quadratic_lower (a z b : ℂ) :
    -(‖z‖ * (‖a‖^2 + ‖b‖^2) / 2) ≤ (star a * z * b).re := by
  have hLow := (abs_le.mp (Complex.abs_re_le_norm (star a * z * b))).1
  rw [norm_mul, norm_mul, norm_star] at hLow
  have hAM : 0 ≤ ‖z‖ * (‖a‖ - ‖b‖)^2 :=
    mul_nonneg (norm_nonneg _) (sq_nonneg _)
  nlinarith only [hLow, hAM]

/-- An exact off-diagonal row bound certifies Hermitian positivity.
A congruence can be used to put the certificate into this form. -/
theorem posSemidef_of_hermitian_diagonal_dominance {m : Type*}
    [Fintype m] [DecidableEq m] (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (hRows : ∀ i, (∑ j, if i=j then 0 else ‖H i j‖) ≤ (H i i).re) :
    H.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro x
  apply Complex.nonneg_iff.mpr
  constructor
  · let a (i j : m) : ℝ := if i=j then 0 else ‖H i j‖
    let p (i : m) : ℝ := ‖x i‖^2
    have hSym (i j : m) : a i j = a j i := by
      by_cases h : i=j
      · subst j
        rfl
      · have hEntry := congrArg (fun M : Matrix m m ℂ => M i j) hH.eq
        change star (H j i)=H i j at hEntry
        simp only [a, h, Ne.symm h, ite_false, ← hEntry, norm_star]
    have hTerm (i j : m) :
        0 ≤ (star (x i)*H i j*x j).re + a i j*(p i+p j)/2 -
          (if i=j then (H i i).re*p i else 0) := by
      by_cases h : i=j
      · subst j
        have hEval : (star (x i)*H i i*x i).re = (H i i).re*p i := by
          rw [mul_right_comm, Complex.star_def, mul_comm (starRingEnd ℂ (x i)) (x i),
            Complex.mul_conj]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, mul_zero, sub_zero, p, Complex.normSq_eq_norm_sq, mul_comm]
        rw [hEval]
        simp only [a, eq_self, ite_true, zero_mul, zero_div, add_zero, sub_self, le_refl]
      · have hBound := off_diagonal_quadratic_lower (x i) (H i j) (x j)
        simpa only [a, p, h, ite_false, sub_zero, neg_le_iff_add_nonneg,
          add_comm] using hBound
    have hRowsLeft : (∑ i, ∑ j, a i j * p i) = ∑ i, (∑ j, a i j)*p i := by
      simp only [Finset.sum_mul]
    have hRowsRight : (∑ i, ∑ j, a i j * p j) = ∑ i, (∑ j, a i j)*p i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t * p i) (hSym j i))
    have hAverage : (∑ i, ∑ j, a i j*(p i+p j)/2) = ∑ i, (∑ j, a i j)*p i := by
      calc
        _ = ((∑ i, ∑ j, a i j*p i) + (∑ i, ∑ j, a i j*p j))/2 := by
          simp only [mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
        _ = _ := by rw [hRowsLeft, hRowsRight]; ring
    have hDiag : (∑ i, ∑ j, if i=j then (H i i).re*p i else 0) =
        ∑ i, (H i i).re*p i := by simp
    have hTotal := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hTerm i j))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hAverage, hDiag] at hTotal
    have hBound : (∑ i, (∑ j, a i j)*p i) ≤ ∑ i, (H i i).re*p i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hRows i) (sq_nonneg _))
    have hExpand : (star x ⬝ᵥ (H *ᵥ x)).re =
        ∑ i, ∑ j, (star (x i)*H i j*x j).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, mul_assoc]
    rw [hExpand]
    linarith only [hBound, hTotal]
  · have him := congrArg Complex.im (hH.star_dotProduct_mulVec_comm x x)
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith only [him]

end WernerNPT.Tabia
