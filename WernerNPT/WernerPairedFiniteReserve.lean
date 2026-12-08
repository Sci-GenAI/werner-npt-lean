import WernerNPT.WernerFixedQutritFiniteReserve
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators

namespace WernerNPT

set_option exponentiation.threshold 1200

/-- The two-copy partial-trace inequality gives both the improved
no-hit floor and the constraint coupling the two singleton sectors. -/
theorem werner_paired_sector_comparison (f first second traceSq : ℝ)
    (hsum : first+second ≤ 2*f+traceSq/2) (htrace : traceSq ≤ 2*f) :
    let p0 := f-(first+second)/3+traceSq/9
    let p2 := traceSq/9
    let p1 := (first+second)/3-2*p2
    (2/9)*f ≤ p0 ∧ p2 ≤ p0 ∧ p1 ≤ 2*p0+p2/2 := by
  dsimp only
  exact ⟨by linarith only [hsum,htrace], by linarith only [hsum,htrace],
    by linarith only [hsum]⟩

/-- Keeping the two-hit sector cancels the singleton excess when the
copy count is large relative to the fixed tilt. -/
theorem werner_paired_singleton_charge (p sing pair n g : ℝ)
    (hn : 1 < n) (hp : 0 ≤ p) (hpair : 0 ≤ pair)
    (hg : 0 ≤ g) (hg' : g ≤ 1/6) (hx : n*g ≤ 7/8)
    (hcap : pair ≤ n*(n-1)*p/2)
    (hrow : (n-1)*sing ≤ n*(n-1)*p+pair/2) :
    g*sing-g^2*pair ≤ (7/8)*p := by
  have hr : 0 < n-1 := by linarith only [hn]
  by_cases hsmall : n*g ≤ 2/3
  · have hb : (n-1)*sing ≤ (n-1)*((5/4)*n*p) := by
      linarith only [hcap,hrow]
    have hm := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hb hr) hg
    have hx' := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by norm_num : (0:ℝ) ≤ 5/4) hp)
    nlinarith only [hm,hx',hp,mul_nonneg (sq_nonneg g) hpair]
  · have hr' : (1/2 : ℝ) ≤ g*(n-1) := by linarith only [hsmall,hg']
    have h₁ := mul_le_mul_of_nonneg_left hrow hg
    have h₂ := mul_le_mul_of_nonneg_right hr' (mul_nonneg hg hpair)
    have hh : (n-1)*(g*sing-g^2*pair) ≤ (n-1)*(n*g*p) := by
      linarith only [h₁,h₂]
    exact (le_of_mul_le_mul_left hh hr).trans (mul_le_mul_of_nonneg_right hx hp)

private theorem werner_binomial_energy_cap (n k : ℕ) (g : ℝ) (hg : 0 ≤ g) :
    (n.choose k : ℝ)*g^k ≤ ((n : ℝ)*g)^k/(k.factorial : ℝ) := by
  have hh := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  have h : (k.factorial : ℝ)*(n.choose k : ℝ) ≤ (n : ℝ)^k := by exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_right h (pow_nonneg hg k)
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr
  rw [mul_pow]
  linarith only [hm]

private theorem werner_odd_factorial_floor (j : ℕ) :
    6*20^j ≤ (2*j+3).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
      rw [show 2*(j+1)+3 = (2*j+3)+2 by omega, pow_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      have h : 20 ≤ (2*j+3+2)*(2*j+3+1) :=
        (show 20 ≤ 5*4 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
      calc
        _ = 20*(6*20^j) := by ring
        _ ≤ _ := by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul h ih

private theorem werner_finite_geometric_cap (m : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ i ∈ Finset.range m, r^i) ≤ 1/(1-r) := by
  have ha : (∑ i ∈ Finset.range m, r^i)*(1-r) = 1-r^m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
  apply (le_div_iff₀ (sub_pos.mpr hr')).mpr
  rw [ha]
  linarith only [pow_nonneg hr m]

/-- All odd degrees above one cost at most fifteen parts in 128
through the enlarged window. -/
theorem werner_paired_higher_odd_budget (n m : ℕ) (g : ℝ)
    (hg : 0 ≤ g) (hx : (n : ℝ)*g ≤ 7/8) :
    (∑ j ∈ Finset.range m, (n.choose (2*j+3) : ℝ)*g^(2*j+3)) ≤ 15/128 := by
  let s : ℝ := 7/8
  have hs : 0 ≤ s := by norm_num [s]
  let r : ℝ := s^2/20
  have hr : 0 ≤ r := by positivity
  have hr' : r < 1 := by norm_num [r,s]
  have hterm (j : ℕ) :
      (n.choose (2*j+3) : ℝ)*g^(2*j+3) ≤ (s^3/6)*r^j := by
    have hfactor : (6 : ℝ)*20^j ≤ ((2*j+3).factorial : ℝ) := by
      exact_mod_cast werner_odd_factorial_floor j
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)*g) hx (2*j+3)
    calc
      _ ≤ ((n : ℝ)*g)^(2*j+3)/((2*j+3).factorial : ℝ) :=
        werner_binomial_energy_cap n (2*j+3) g hg
      _ ≤ s^(2*j+3)/((2*j+3).factorial : ℝ) :=
        div_le_div_of_nonneg_right hp (by positivity)
      _ ≤ s^(2*j+3)/((6 : ℝ)*20^j) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfactor
      _ = _ := by
        have hrpow : r^j = (s^2)^j/(20 : ℝ)^j := by
          dsimp only [r]
          exact div_pow _ _ _
        rw [pow_add, pow_mul, hrpow]
        have hn : (20 : ℝ)^j ≠ 0 := by positivity
        field_simp [hn]
  calc
    _ ≤ ∑ j ∈ Finset.range m, (s^3/6)*r^j :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = (s^3/6)*(∑ j ∈ Finset.range m, r^j) := by rw [Finset.mul_sum]
    _ ≤ (s^3/6)*(1/(1-r)) :=
      mul_le_mul_of_nonneg_left (werner_finite_geometric_cap m r hr hr') (by positivity)
    _ ≤ _ := by norm_num [s,r]

/-- The paired singleton and higher odd bounds give a strict
fraction of the original no-hit sector even at the largest count. -/
theorem werner_paired_fixed_window_reserve
    (n m : ℕ) (hn : 2 ≤ n) (hwindow : n ≤ 7*2^253)
    (p s₁ s₂ q : ℝ) (hw : ℕ → ℝ)
    (hp : 0 ≤ p) (h₂ : 0 ≤ s₂)
    (hcap : s₂ ≤ (n : ℝ)*((n : ℝ)-1)*p/2)
    (hrow : ((n : ℝ)-1)*s₁ ≤ (n : ℝ)*((n : ℝ)-1)*p+s₂/2)
    (hodd : ∀ j ∈ Finset.range m, hw j ≤ (n.choose (2*j+3) : ℝ)*p)
    (hq : let g : ℝ := (1/2)^256
      p-g*s₁+g^2*s₂-(∑ j ∈ Finset.range m, g^(2*j+3)*hw j) ≤ q) :
    p/128 ≤ q := by
  let g : ℝ := (1/2)^256
  change p-g*s₁+g^2*s₂-(∑ j ∈ Finset.range m, g^(2*j+3)*hw j) ≤ q at hq
  have hg : 0 ≤ g := by positivity
  have hg' : g ≤ 1/6 := by norm_num [g]
  have hcast : (n : ℝ) ≤ 7*2^253 := by exact_mod_cast hwindow
  have hx : (n : ℝ)*g ≤ 7/8 := by
    calc
      _ ≤ (7*2^253 : ℝ)*g := mul_le_mul_of_nonneg_right hcast hg
      _ = _ := by norm_num [g]
  have hlow : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hsing := werner_paired_singleton_charge p s₁ s₂ n g hlow hp h₂ hg hg' hx hcap hrow
  have hsum : (∑ j ∈ Finset.range m, g^(2*j+3)*hw j) ≤ (15/128)*p := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, ((n.choose (2*j+3) : ℝ)*g^(2*j+3))*p := by
        refine Finset.sum_le_sum fun j hj => ?_
        calc
          _ ≤ g^(2*j+3)*((n.choose (2*j+3) : ℝ)*p) :=
            mul_le_mul_of_nonneg_left (hodd j hj) (pow_nonneg hg (2*j+3))
          _ = _ := by ring
      _ = (∑ j ∈ Finset.range m, (n.choose (2*j+3) : ℝ)*g^(2*j+3))*p :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (werner_paired_higher_odd_budget n m g hg hx) hp
  calc
    _ = p-(7/8)*p-(15/128)*p := by ring
    _ ≤ p-(g*s₁-g^2*s₂)-(∑ j ∈ Finset.range m, g^(2*j+3)*hw j) :=
      sub_le_sub (sub_le_sub le_rfl hsing) hsum
    _ = p-g*s₁+g^2*s₂-(∑ j ∈ Finset.range m, g^(2*j+3)*hw j) := by ring
    _ ≤ q := hq

/-- Split off degrees zero, one, and two. Higher degrees are paired
with their exact signs, allowing positive even terms to be retained. -/
theorem werner_paired_spectral_degree_split (g : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (2*m+3), (-g)^k*w k) =
      w 0-g*w 1+g^2*w 2 +
        ∑ j ∈ Finset.range m, (g^(2*j+4)*w (2*j+4)-g^(2*j+3)*w (2*j+3)) := by
  induction m with
  | zero =>
      simp [Finset.sum_range_succ, sub_eq_add_neg]
  | succ m ih =>
      have hi : 2*(m+1)+3 = (2*m+3)+1+1 := by omega
      have hj : (2*m+3)+1 = 2*m+4 := by omega
      have hodd : (-g)^(2*m+3) = -g^(2*m+3) := by
        simp only [pow_add, pow_mul, neg_sq]
        ring
      have heven : (-g)^(2*m+4) = g^(2*m+4) := by
        simp only [pow_add, pow_mul, neg_sq]
        ring
      change (∑ k ∈ Finset.range (2*(m+1)+3), (-g)^k*w k) =
        w 0-g*w 1+g^2*w 2 +
          ∑ j ∈ Finset.range (m+1), (g^(2*j+4)*w (2*j+4)-g^(2*j+3)*w (2*j+3))
      rw [hi, Finset.sum_range_succ, Finset.sum_range_succ, hj, ih, hodd, heven,
        Finset.sum_range_succ]
      ring

/-- Finite-window lower bound for the actual signed polynomial of a
nonnegative sector histogram, with zero padding beyond its support. -/
theorem werner_paired_fixed_window_spectrum
    (n m : ℕ) (hn : 2 ≤ n) (hwindow : n ≤ 7*2^253)
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hcap : w 2 ≤ (n : ℝ)*((n : ℝ)-1)*w 0/2)
    (hrow : ((n : ℝ)-1)*w 1 ≤ (n : ℝ)*((n : ℝ)-1)*w 0+w 2/2)
    (hodd : ∀ j ∈ Finset.range m, w (2*j+3) ≤ (n.choose (2*j+3) : ℝ)*w 0) :
    let g : ℝ := (1/2)^256
    w 0/128 ≤ ∑ k ∈ Finset.range (2*m+3), (-g)^k*w k := by
  let g : ℝ := (1/2)^256
  change w 0/128 ≤ ∑ k ∈ Finset.range (2*m+3), (-g)^k*w k
  apply werner_paired_fixed_window_reserve n m hn hwindow (w 0) (w 1) (w 2) _
    (fun j => w (2*j+3)) (hw 0) (hw 2) hcap hrow hodd
  change w 0-g*w 1+g^2*w 2-(∑ j ∈ Finset.range m, g^(2*j+3)*w (2*j+3)) ≤ _
  rw [werner_paired_spectral_degree_split, Finset.sum_sub_distrib]
  have hpos : 0 ≤ ∑ j ∈ Finset.range m, g^(2*j+4)*w (2*j+4) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (by positivity) _) (hw _)
  linarith only [hpos]

end WernerNPT
