import WernerNPT.FixedCandidate
import Mathlib.Tactic.NoncommRing

namespace WernerNPT

/-- The missing physical corner is an exact combination of three
off-diagonal defects. The two tested virtual matrices can vary independently. -/
theorem werner_mps_signed_corner_defect {R : Type*} [Ring R]
    (vl vm vr vi wl wm wr wi x y : R)
    (hv : vi*vm = 1) (hw : wm*wi = 1) :
    (vl*vi*vr)*x-y*(wl*wi*wr) =
      (vl*vi)*(vr*x-y*wr)-(vl*vi)*(vm*x-y*wm)*(wi*wr)+
        (vl*x-y*wl)*(wi*wr) := by
  symm
  calc
    _ = (vl*vi*vr)*x-y*(wl*wi*wr)
          -vl*(vi*vm-1)*x*wi*wr+vl*vi*y*(wm*wi-1)*wr := by
      noncomm_ring
    _ = _ := by simp only [hv, hw, sub_self, mul_zero, zero_mul, sub_zero, add_zero]

/-- A Cauchy bound on the three virtual defect terms. -/
theorem werner_mps_signed_three_defects (l r a b c : ℝ) :
    (l*a+(l*r)*b+r*c)^2 ≤ (l^2+(l*r)^2+r^2)*(a^2+b^2+c^2) := by
  nlinarith only [sq_nonneg (l*b-(l*r)*a), sq_nonneg (l*c-r*a),
    sq_nonneg ((l*r)*c-r*b)]

/-- Once the negative Bell defect is paid, the signed weighted
sum of squares gives norm contraction. -/
theorem werner_mps_signed_contraction (u v proper bell gamma C : ℝ)
    (hu : 0 ≤ u) (hq : 0 ≤ proper) (hg : 0 ≤ gamma)
    (hb : bell ≤ C*proper) (hcost : gamma*C ≤ 1)
    (henergy : proper-gamma*bell = u^2-v^2) :
    v ≤ u := by
  have h₁ := mul_le_mul_of_nonneg_left hb hg
  have h₂ := mul_le_mul_of_nonneg_right hcost hq
  have hnorm : v^2 ≤ u^2 := by linarith only [h₁, h₂, henergy]
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn)
    (show 0 < v+u by linarith only [hn, hu])
  nlinarith only [hnorm, hp]

/-- Positive off-diagonal Bell-basis coefficients bound the
condition number of the normalized Perron vector. -/
theorem werner_mps_pauli_perron_entry (w h diff : ℝ)
    (hh : 0 ≤ h) (hd : diff ≤ (27/2)*w^2) (he : 2 ≤ diff*h) :
    1 ≤ 7*w^2*h := by
  have h := mul_le_mul_of_nonneg_right hd hh
  have hn := mul_nonneg (sq_nonneg w) hh
  nlinarith only [h, hn, he]

theorem werner_mps_pauli_signed_budget (w : ℝ) (hw : 1 ≤ w) :
    2*(7*w^3+(7*w^3)^2+7*w^3) ≤ 126*w^6 := by
  have hp : w^3 ≤ w^6 := pow_le_pow_right₀ hw (by decide)
  nlinarith only [hp]

theorem fixed_werner_pauli_signed_budget (w : ℝ)
    (hw : 0 ≤ w) (hu : w ≤ (2 : ℝ)^41) :
    (3*fixedWernerParameter-1)*(126*w^6) < 1 := by
  have hgamma : 3*fixedWernerParameter-1 = (1/2 : ℝ)^256 := by
    unfold fixedWernerParameter
    ring
  rw [hgamma]
  have h₂ := pow_le_pow_left₀ hw hu 6
  calc
    _ ≤ (1/2 : ℝ)^256*(126*((2 : ℝ)^41)^6) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        (by positivity)
    _ < _ := by norm_num

/-- The off-diagonal two-letter Pauli products already span all
sixteen two-register Pauli labels. -/
theorem werner_mps_pauli_word_cover :
    ∀ a b : Fin 4, ∃ i j k l : Fin 3, i ≠ j ∧ k ≠ l ∧
      Nat.xor i.val k.val = a.val ∧ Nat.xor j.val l.val = b.val := by
  decide

/-- Exact radius and signed correction margins for the neighborhood
of the unitary Pauli triples. -/
theorem fixed_werner_signed_neighborhood_budget :
    (1 : ℝ) ≤ 2-1152/2048 ∧
      3*48*256^2*(1/2 : ℝ)^256 < 1/2 ∧
      2*(2*(2 : ℝ)^29+((2 : ℝ)^29)^2) ≤ (2 : ℝ)^60 ∧
      (1/2 : ℝ)^256*(2 : ℝ)^60 < 1 := by
  norm_num

theorem werner_mps_metric_deviation (r s : ℝ) (hs : 0 ≤ s)
    (hh : 28*r ≤ 1/2) (h : s ≤ 28*r*(3+s)) :
    s ≤ 168*r := by
  have hbound := mul_le_mul_of_nonneg_right hh hs
  linarith only [h, hbound]

/-- The degenerating example fits strictly inside the spectral
and eigenmatrix perturbation margins at the fixed candidate. -/
theorem fixed_werner_degenerate_metric_margin :
    let gamma : ℝ := (1/2)^256
    let r := 405*(gamma/(2 : ℝ)^20)
    52*r < 1 ∧ 28*r ≤ 1/2 ∧ 168*r < gamma/2 := by
  norm_num

end WernerNPT
