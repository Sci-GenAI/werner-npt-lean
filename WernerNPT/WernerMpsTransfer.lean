import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace WernerNPT

/-- Three off-diagonal corners recover the missing matched corner
when the intermediate tensor factors are invertible. -/
theorem werner_mps_recover_corner {R S : Type*} [Monoid R] [Monoid S]
    (a b bi : R) (x y yi : S) (hb : bi*b = 1) (hy : y*yi = 1) :
    ((a,y)*(bi,yi))*(b,x) = (a,x) := by
  apply Prod.ext
  · change (a*bi)*b = a
    rw [mul_assoc, hb, mul_one]
  · change (y*yi)*x = x
    rw [hy, one_mul]

/-- The traceless diagonal differences determine every matched
corner once any one of them has been recovered. -/
theorem werner_mps_recover_diagonal {R : Type*} [AddGroup R]
    (a b : Fin 3 → R) (i : Fin 3)
    (hd : ∀ j, a j-a i = b j-b i) (hi : a i = b i) : a = b := by
  funext j
  have h := hd j
  rw [hi] at h
  simpa only [sub_add_cancel] using congrArg (fun x => x+b i) h

/-- The complex roots of the mixed two-by-two transfer blocks have
a fixed modulus when their discriminant is nonpositive. -/
theorem werner_mps_mixed_modulus (a d : ℝ) (hd : 0 ≤ d) (z : ℂ)
    (h : (z-(a : ℂ))^2 = -(d : ℂ)) :
    ‖z‖^2 = a^2+d := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, sub_zero, neg_zero] at hre him
  have hc : (z.re-a)*z.im = 0 := by linarith only [him]
  have hr : z.re = a := by
    rcases mul_eq_zero.mp hc with h₁ | h₂
    · exact sub_eq_zero.mp h₁
    · by_contra hn
      rw [h₂] at hre
      have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      nlinarith only [hre, hs, hd]
  rw [hr] at hre
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]
  nlinarith only [hre]

theorem werner_mps_pauli_real_block (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    |6-16*t|+2 ≤ 8 ∧ |8-4*t| ≤ 8 ∧ |4-4*t| ≤ 8 := by
  constructor
  · have h : |6-16*t| ≤ 6 := abs_le.mpr
      ⟨by linarith only [hu], by linarith only [ht]⟩
    linarith only [h]
  · exact ⟨abs_le.mpr ⟨by linarith only [hu], by linarith only [ht]⟩,
      abs_le.mpr ⟨by linarith only [hu], by linarith only [ht]⟩⟩

theorem werner_mps_pauli_mixed_data (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    (4-4*t)^2+16*(1-t^2) = 32*(1-t) ∧
      32*(1-t) ≤ 64 ∧ (2*t)^2+4*(16-t^2) = 64 ∧
      13 ≤ 16-6*t := by
  exact ⟨by ring, by linarith only [ht], by ring, by linarith only [hu]⟩

/-- Once the trace has one eigenvalue at least 13, the other
fifteen physical eigenvalues and all sixteen mixed eigenvalues
are paid for by the positive leading power from length eight. -/
theorem werner_mps_pauli_tail (n : ℕ) (hn : 8 ≤ n)
    (lead rest cross : ℝ) (hlead : 13 ≤ lead)
    (hrest : -(15*8^n) ≤ rest) (hcross : cross ≤ 16*8^n) :
    cross ≤ lead^n+rest := by
  have hratio : (31 : ℝ) ≤ (13/8 : ℝ)^n :=
    (by norm_num : (31 : ℝ) ≤ (13/8 : ℝ)^8).trans
      (pow_le_pow_right₀ (by norm_num) hn)
  rw [div_pow] at hratio
  have hpay := (le_div_iff₀ (by positivity : 0 < (8 : ℝ)^n)).mp hratio
  have hleadn := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13) hlead n
  linarith only [hpay, hleadn, hrest, hcross]

open scoped BigOperators Kronecker

/-- The scalar expansion of a transfer sums the weighted physical
letters while carrying the two ordered virtual products separately. -/
noncomputable def wernerMpsTraceExpand {ι α β : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (w : ι → ℂ) (B : ι → Matrix α α ℂ) (C : ι → Matrix β β ℂ) :
    ℕ → Matrix α α ℂ → Matrix β β ℂ → ℂ
  | 0, L, R => L.trace * R.trace
  | n+1, L, R => ∑ a, w a * wernerMpsTraceExpand w B C n (L*B a) (R*C a)

/-- The weighted transfer trace computes the physical word
expansion at every length, with arbitrary initial virtual factors. -/
theorem werner_mps_transfer_trace {ι α β : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (w : ι → ℂ) (B : ι → Matrix α α ℂ) (C : ι → Matrix β β ℂ)
    (n : ℕ) (L : Matrix α α ℂ) (R : Matrix β β ℂ) :
    ((L ⊗ₖ R) * (∑ a, w a • (B a ⊗ₖ C a))^n).trace =
      wernerMpsTraceExpand w B C n L R := by
  induction n generalizing L R with
  | zero => simp [wernerMpsTraceExpand, Matrix.trace_kronecker]
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, wernerMpsTraceExpand]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul]
    exact Finset.sum_congr rfl fun a _ => congrArg ((w a) * ·) (ih (L*B a) (R*C a))

end WernerNPT
