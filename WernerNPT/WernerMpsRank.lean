import WernerNPT.WernerMpsAngular
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped BigOperators

namespace WernerNPT

/-- One step of separating the two word products uses only
commutation between letters from opposite registers. -/
theorem werner_rank_interleave_step {M : Type*} [Monoid M]
    (p q a b : M) (h : Commute q a) :
    (p*q)*(a*b) = (p*a)*(q*b) := by
  calc
    (p*q)*(a*b) = p*((q*a)*b) := by simp only [mul_assoc]
    _ = p*((a*q)*b) := by rw [h.eq]
    _ = (p*a)*(q*b) := by simp only [mul_assoc]

/-- The number of balanced shuffles gives the middle binomial weight. -/
theorem werner_rank_balanced_shuffles (n : ℕ) :
    4^n ≤ (2*n+1)*(2*n).choose n := by
  have hm : (2*n)/2 = n := by omega
  calc
    4^n = 2^(2*n) := by rw [pow_mul]; norm_num
    _ = ∑ i ∈ Finset.range (2*n+1), (2*n).choose i :=
      (Nat.sum_range_choose (2*n)).symm
    _ ≤ ∑ _i ∈ Finset.range (2*n+1), (2*n).choose n := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hm] using Nat.choose_le_middle i (2*n)
    _ = _ := by simp [mul_comm]

/-- A word moment that factors through the doubled virtual space
has at least the corresponding dimension of null directions. -/
theorem werner_rank_moment_nullity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℂ) (Q : Matrix κ ι ℂ) :
    Fintype.card ι-Fintype.card κ ≤
      Module.finrank ℂ (LinearMap.ker (P*Q).mulVecLin) := by
  have hRange : LinearMap.range (P*Q).mulVecLin ≤ LinearMap.range P.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range Q.mulVecLin P.mulVecLin
  have hr := Submodule.finrank_mono hRange
  have hp := P.mulVecLin.finrank_range_add_finrank_ker
  have hd := (P*Q).mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card] at hp hd
  omega

/-- Exact finite summation for the geometric bound used after the
balanced-shuffle estimate. -/
theorem werner_rank_weighted_geometric (q : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ)+1)*q^i)*(1-q)^2 =
      1-((n : ℝ)+1)*q^n+(n : ℝ)*q^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    simp only [Nat.cast_succ, pow_succ]
    ring

theorem werner_rank_weighted_geometric_le (q : ℝ) (hq : 0 ≤ q)
    (hq' : q ≤ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ)+1)*q^i)*(1-q)^2 ≤ 1 := by
  rw [werner_rank_weighted_geometric, pow_succ]
  have h := mul_nonneg (by positivity : 0 ≤ (n : ℝ)*q^n) (sub_nonneg.mpr hq')
  nlinarith only [h, pow_nonneg hq n]

theorem werner_rank_large_radius_budget (t r eps : ℝ)
    (ht : 1/3 ≤ t) (ht' : t ≤ 167/500) (hr : 0 ≤ r) (hr' : r ≤ 3/5)
    (heps : eps ≤ 1/1000) :
    1-t+(2+2*t)*r+(1+t)*r^2+eps ≤ 11/4 := by
  have h1 := mul_le_mul
    (show 2+2*t ≤ 667/250 by linarith only [ht']) hr' hr
    (by norm_num : 0 ≤ (667/250 : ℝ))
  have h2 := mul_le_mul
    (show 1+t ≤ 667/500 by linarith only [ht'])
    (pow_le_pow_left₀ hr hr' 2) (sq_nonneg r)
    (by norm_num : 0 ≤ (667/500 : ℝ))
  linarith only [h1, h2, ht, heps]

theorem werner_rank_finite_radius_budget (t r eps : ℝ)
    (ht : 1/3 ≤ t) (ht' : t ≤ 167/500) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heps : eps ≤ 1/1000) :
    1-t+(2+2*t)*r+(1+t)*r^2+eps ≤ 5 := by
  have h1 := mul_le_mul
    (show 2+2*t ≤ 667/250 by linarith only [ht']) hr' hr
    (by norm_num : 0 ≤ (667/250 : ℝ))
  have h2 := mul_le_mul
    (show 1+t ≤ 667/500 by linarith only [ht'])
    (pow_le_pow_left₀ hr hr' 2) (sq_nonneg r)
    (by norm_num : 0 ≤ (667/500 : ℝ))
  linarith only [h1, h2, ht, heps]

theorem fixed_werner_rank_word_budgets :
    936*(1/2 : ℝ)^256 < (1/83232)^2 ∧
    936*(1/2 : ℝ)^256 < ((1/(160*127))*(5/9)^127)^2 ∧
    (2 : ℕ)*((2 : ℕ)^63)^2 ≤ (2 : ℕ)^127 := by
  norm_num

end WernerNPT
