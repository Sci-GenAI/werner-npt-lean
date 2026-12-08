import WernerNPT.TabiaDiagonalDominance
import Mathlib.Tactic.Abel

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

private theorem congruence_error_entry {m : Type*} [Fintype m]
    (W D : Matrix m m ℂ) (ε : ℝ)
    (hD : ∀ i j, ‖D i j‖ ≤ ε) (i j : m) :
    ‖(W*D*Wᴴ) i j‖ ≤
      ε * (∑ k, ‖W i k‖) * (∑ k, ‖W j k‖) := by
  have hInner (t : m) : ‖(W*D) i t‖ ≤ ε * (∑ k, ‖W i k‖) := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k, ‖W i k * D k t‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖W i k‖ * ε := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hD k t) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖(W*D) i k * Wᴴ k j‖ := norm_sum_le _ _
    _ ≤ ∑ k, (ε * (∑ t, ‖W i t‖)) * ‖W j k‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul,Matrix.conjTranspose_apply,norm_star]
      exact mul_le_mul_of_nonneg_right (hInner k) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]

/-- Rounding the source entries perturbs a congruence row by at most
the entry error times the corresponding row sum of the change matrix
and the sum of all its row sums. -/
theorem tabia_congruence_error_row_bound {m : Type*} [Fintype m]
    (W D : Matrix m m ℂ) (ε : ℝ)
    (hD : ∀ i j, ‖D i j‖ ≤ ε) (i : m) :
    (∑ j, ‖(W*D*Wᴴ) i j‖) ≤
      ε * (∑ k, ‖W i k‖) * (∑ j, ∑ k, ‖W j k‖) := by
  calc
    _ ≤ ∑ j, (ε * (∑ k, ‖W i k‖)) * (∑ k, ‖W j k‖) :=
      Finset.sum_le_sum fun j _ => congruence_error_entry W D ε hD i j
    _ = _ := by rw [← Finset.mul_sum]

private theorem off_diagonal_plus_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (f : m → ℝ) (i : m) :
    (∑ j, if i=j then 0 else f j) + f i = ∑ j, f j := by
  calc
    _ = (∑ j, if i=j then 0 else f j) + (∑ j, if i=j then f i else 0) := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i=j <;> simp [h]

/-- A rounded balanced matrix can certify positivity of the exact one
through an invertible congruence and a rowwise margin bound. -/
theorem tabia_posSemidef_of_rounded_congruence {m : Type*} [Fintype m] [DecidableEq m]
    (H T W V : Matrix m m ℂ) (ε : ℝ) (hH : H.IsHermitian)
    (hInv : V*W=1) (hError : ∀ i j, ‖(H-T) i j‖ ≤ ε)
    (hMargin : ∀ i,
      (∑ j, if i=j then 0 else ‖(W*T*Wᴴ) i j‖) +
        ε * (∑ k, ‖W i k‖) * (∑ j, ∑ k, ‖W j k‖) ≤ ((W*T*Wᴴ) i i).re) :
    H.PosSemidef := by
  let A := W*T*Wᴴ
  let R := W*(H-T)*Wᴴ
  let G := W*H*Wᴴ
  have hG : G=A+R := by
    dsimp only [A,R,G]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hGH : G.IsHermitian := by
    simpa only [G, Matrix.conjTranspose_conjTranspose] using
      Matrix.isHermitian_conjTranspose_mul_mul Wᴴ hH
  have hPSD : G.PosSemidef := by
    apply posSemidef_of_hermitian_diagonal_dominance G hGH
    intro i
    have hOff : (∑ j, if i=j then 0 else ‖G i j‖) ≤
        (∑ j, if i=j then 0 else ‖A i j‖) + (∑ j, if i=j then 0 else ‖R i j‖) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i=j
      · simp [h]
      · simpa only [h,ite_false,hG,Matrix.add_apply] using norm_add_le (A i j) (R i j)
    have hBound := tabia_congruence_error_row_bound W (H-T) ε hError i
    change (∑ j, ‖R i j‖) ≤ _ at hBound
    rw [← off_diagonal_plus_diagonal (fun j => ‖R i j‖) i] at hBound
    have hDiag := (abs_le.mp (Complex.abs_re_le_norm (R i i))).1
    have hMargin' : (∑ j, if i=j then 0 else ‖A i j‖) +
        ε * (∑ k, ‖W i k‖) * (∑ j, ∑ k, ‖W j k‖) ≤ (A i i).re := hMargin i
    have hGdiag : (G i i).re=(A i i).re+(R i i).re := by
      rw [hG,Matrix.add_apply,Complex.add_re]
    rw [hGdiag]
    linarith only [hOff,hBound,hDiag,hMargin']
  have h := hPSD.conjTranspose_mul_mul_same Vᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h
  have hEq : V*G*Vᴴ=H := by
    calc
      _ = (V*W)*H*(V*W)ᴴ := by
        simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by simp [hInv]
  rwa [hEq] at h

end WernerNPT.Tabia
