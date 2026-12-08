import WernerNPT.WernerMpsSigned

namespace WernerNPT

/-- The terms paired with the scalar letter are a left and right drift
after removing the scalar identity term of the transfer. -/
theorem werner_identity_drift_expansion {R : Type*} [Ring R] (x a b : R) :
    (1+a)*x*(1+b) = x+a*x+x*b+a*x*b := by
  noncomm_ring

/-- The two minor diagonal jumps split into their sum and difference.
The sum retains nonnegative weight when the parameter is at most one half. -/
theorem werner_identity_minor_pair_expansion {R : Type*} [Ring R]
    (x a b c d : R) :
    (a-b)*x*(c-d)+(a+b)*x*(c+d) = 2*(a*x*c+b*x*d) := by
  noncomm_ring

theorem werner_identity_minor_norm_budget (t r : ℝ) (ht : t ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    (2+2*t)*r+(1+t)*r^2 ≤ 4*r := by
  have hleft := mul_le_mul_of_nonneg_right
    (show 2+2*t ≤ 3 by linarith only [ht]) hr
  have hright := mul_le_mul_of_nonneg_right
    (show 1+t ≤ 3/2 by linarith only [ht]) (sq_nonneg r)
  have hs := mul_le_mul_of_nonneg_right hr' hr
  nlinarith only [hleft, hright, hs, hr]

/-- The weighted two-jump row and column estimate controls the
normalization by the shift of the Perron eigenvalue alone. -/
theorem werner_identity_metric_estimate (t u b delta : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 17/50) (hu : 0 ≤ u)
    (hb : b ≤ (10/7)*u) (hrow : u ≤ delta+2*t*b) :
    u ≤ 35*delta := by
  have hnorm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*t by positivity)
  have hcoef : (2*t)*(10/7) ≤ 34/35 := by linarith only [ht']
  have hcap := mul_le_mul_of_nonneg_right hcoef hu
  linarith only [hnorm, hcap, hrow]

theorem werner_identity_matched_norm_budget (u delta r : ℝ)
    (hrow : u ≤ 35*delta) (hd : delta ≤ 4*r) (hr : r ≤ 1/560) :
    u ≤ 1/4 := by
  linarith only [hrow, hd, hr]

theorem fixed_werner_identity_budget :
    fixedWernerParameter ≤ 17/50 ∧
      (3*fixedWernerParameter-1)*36 < 1 ∧ (2 : ℝ) ≤ (10/7)^2 := by
  norm_num [fixedWernerParameter]

theorem werner_identity_interval_budget (t : ℝ) (ht : t ≤ 17/50) :
    (3*t-1)*36 < 1 := by
  linarith only [ht]

theorem werner_identity_hermitian_drift_budget (t r : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 17/50) (hr : r ≤ 33/34) :
    2*t*r ≤ 1-t := by
  have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*t by positivity)
  linarith only [h, ht']

/-- Flipping the common jump phase gives the second spectral
endpoint when the drift stays below the scalar contribution. -/
theorem werner_identity_negative_branch (k delta jump drift : ℝ)
    (hflip : -jump-drift ≤ delta) (hcap : drift ≤ k) :
    -(k+jump-drift) ≤ k+delta := by
  linarith only [hflip, hcap]

/-- The least scalar completion suggested by the minor Bell
coefficient has an explicit value at each parameter. -/
theorem werner_identity_completely_positive_shift (t : ℝ) (ht : t < 1/2) :
    (1-t)+(3*t-1)/(1-2*t) = t^2/(1/2-t) := by
  have h1 : (1-2*t) ≠ 0 := by linarith only [ht]
  have h2 : (1/2-t) ≠ 0 := by linarith only [ht]
  calc
    _ = ((1-t)*(1-2*t)+(3*t-1))/(1-2*t) := by
      apply (eq_div_iff h1).2
      rw [add_mul, div_mul_cancel₀ _ h1]
    _ = (2*t^2)/(1-2*t) := by congr 1 <;> ring
    _ = _ := (div_eq_div_iff h1 h2).2 (by ring)

theorem werner_identity_shift_size (t : ℝ) (ht : 1/3 ≤ t) (ht' : t ≤ 17/50) :
    0 ≤ (3*t-1)/(1-2*t) ∧ (3*t-1)/(1-2*t) ≤ (25/8)*(3*t-1) := by
  have hg : 0 ≤ 3*t-1 := by linarith only [ht]
  have hd : 0 < 1-2*t := by linarith only [ht']
  refine ⟨div_nonneg hg hd.le, (div_le_iff₀ hd).2 ?_⟩
  have h := mul_le_mul_of_nonneg_right
    (show 1 ≤ (25/8 : ℝ)*(1-2*t) by linarith only [ht']) hg
  calc
    _ ≤ ((25/8)*(1-2*t))*(3*t-1) := by simpa only [one_mul] using h
    _ = _ := by ring

end WernerNPT
