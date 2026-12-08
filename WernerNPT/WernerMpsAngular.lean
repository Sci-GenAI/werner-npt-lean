import WernerNPT.WernerMpsIdentity

namespace WernerNPT

/-- A two-step intertwining defect has the square of the phase
of the two individual defects. -/
theorem werner_angular_product_defect {R : Type*} [Ring R] [Algebra ℂ R]
    (a b c d x : R) (z : ℂ) :
    a*b*x-(z^2) • (x*c*d) =
      a*(b*x-z • (x*d))+z • ((a*x-z • (x*c))*d) := by
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
    smul_smul, pow_two, mul_assoc]
  abel

/-- Express the unshifted comparison in terms of the radial defect
of the shifted eigenvalue and its displacement from one. -/
theorem werner_angular_unshift_identity (L eps : ℝ) (z : ℂ) :
    (L-eps)^2-Complex.normSq ((L : ℂ)*z-(eps : ℂ)) =
      L*((L-eps)*(1-Complex.normSq z)-eps*Complex.normSq (1-z)) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im]
  ring

theorem werner_angular_absorb (lam eps cost gap radial angle : ℝ)
    (hlam : 0 ≤ lam) (hcost : 0 < cost) (hangle : 0 ≤ angle)
    (hdefect : gap*angle ≤ cost*radial) (hcert : eps*cost ≤ lam*gap) :
    eps*angle ≤ lam*radial := by
  apply (mul_le_mul_iff_of_pos_right hcost).mp
  calc
    (eps*angle)*cost = (eps*cost)*angle := by ring
    _ ≤ (lam*gap)*angle := mul_le_mul_of_nonneg_right hcert hangle
    _ = lam*(gap*angle) := by ring
    _ ≤ lam*(cost*radial) := mul_le_mul_of_nonneg_left hdefect hlam
    _ = (lam*radial)*cost := by ring

theorem werner_angular_minor_norm (t r : ℝ)
    (ht : t ≤ 167/500) (hr : 0 ≤ r) (hr' : r ≤ 1/40) :
    (2+2*t)*r+(1+t)*r^2 ≤ (11/4)*r := by
  have hleft := mul_le_mul_of_nonneg_right
    (show 2+2*t ≤ 667/250 by linarith only [ht]) hr
  have hright := mul_le_mul_of_nonneg_right
    (show 1+t ≤ 667/500 by linarith only [ht]) (sq_nonneg r)
  have hs := mul_le_mul_of_nonneg_right hr' hr
  nlinarith only [hleft, hright, hs, hr]

theorem werner_angular_metric_bound (t u b delta r : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 167/500) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hb : b ≤ (99/70)*u) (hrow : u ≤ delta+2*t*b)
    (hd : delta ≤ (11/4)*r) :
    b ≤ 74*r := by
  have hnorm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*t by positivity)
  have hcoef : (2*t)*(99/70) ≤ 18/19 := by linarith only [ht']
  have hcap := mul_le_mul_of_nonneg_right hcoef hu
  have hU : u ≤ 19*delta := by linarith only [hnorm, hcap, hrow]
  linarith only [hb, hU, hd, hr]

theorem fixed_werner_angular_budget :
    fixedWernerParameter ≤ 167/500 ∧ (2 : ℝ) ≤ (99/70)^2 ∧
      80*(1/2 : ℝ)^256 < 1/512 := by
  norm_num [fixedWernerParameter]

end WernerNPT
