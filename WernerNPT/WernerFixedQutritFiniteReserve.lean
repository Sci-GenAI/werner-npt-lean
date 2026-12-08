import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace WernerNPT

/-- A polynomial bound by a geometric majorant when the product of the
degree and the parameter is less than one. -/
theorem werner_one_add_pow_mul_one_sub (x : ℝ) (hx : 0 ≤ x) (n : ℕ)
    (hn : (n : ℝ)*x ≤ 1) :
    (1+x)^n*(1-(n : ℝ)*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : (n : ℝ)*x ≤ 1 := by push_cast at hn; linarith
    have hstep : (1+x)*(1-((n+1 : ℕ) : ℝ)*x) ≤ 1-(n : ℝ)*x := by
      push_cast
      nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)+1 by positivity) (sq_nonneg x)]
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans (ih hn')

theorem werner_fixed_qutrit_binomial_reserve (n : ℕ) (hn : n ≤ 2^254) :
    (1+((1/2 : ℝ)^256))^n-1 ≤ 1/3 := by
  let x : ℝ := (1/2)^256
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hn' : (n : ℝ)*x ≤ 1/4 := by
    have hcast : (n : ℝ) ≤ (2 : ℝ)^254 := by exact_mod_cast hn
    calc
      (n : ℝ)*x ≤ (2 : ℝ)^254*x := mul_le_mul_of_nonneg_right hcast hx
      _ = 1/4 := by dsimp [x]; norm_num
  have h := werner_one_add_pow_mul_one_sub x hx n (hn'.trans (by norm_num))
  have hmul : (1+x)^n*(3/4) ≤ (1+x)^n*(1-(n : ℝ)*x) :=
    mul_le_mul_of_nonneg_left (by linarith only [hn']) (by positivity)
  change (1+x)^n-1 ≤ 1/3
  have hbound := hmul.trans h
  linarith only [hbound]

/-- Sector comparison gives a positive reserve whenever the sum of the
nonempty weights is at most one third. -/
theorem werner_qutrit_mask_reserve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (empty : ι) (weight mass : ι → ℝ) (negWeight : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i)
    (hsigned : ∀ i, -weight i ≤ negWeight i) (hempty : negWeight empty=1)
    (hmass : ∀ i, 0 ≤ mass i) (hcap : ∀ i, mass i ≤ 2*mass empty)
    (hsum : (∑ i ∈ Finset.univ.erase empty, weight i) ≤ 1/3) :
    mass empty/3 ≤ ∑ i, negWeight i*mass i := by
  let other := (Finset.univ : Finset ι).erase empty
  have hpoint (i : ι) : -(2*mass empty)*weight i ≤ negWeight i*mass i := by
    calc
      _ ≤ -weight i*mass i := by
        have h := mul_le_mul_of_nonneg_left (hcap i) (hweight i)
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsigned i) (hmass i)
  have hterm : -(2*mass empty)*(∑ i ∈ other, weight i) ≤
      ∑ i ∈ other, negWeight i*mass i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hpoint i
  have hweighted :
      (2*mass empty)*(∑ i ∈ other, weight i) ≤ (2*mass empty)*(1/3) :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (hmass empty))
  have heq : (∑ i ∈ other, negWeight i*mass i)+mass empty =
      ∑ i, negWeight i*mass i := by
    simpa only [hempty,one_mul,other] using
      Finset.sum_erase_add (s := Finset.univ) (fun i => negWeight i*mass i)
        (Finset.mem_univ empty)
  linarith only [hterm,hweighted,heq]

end WernerNPT
