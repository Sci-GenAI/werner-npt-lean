import WernerNPT.TabiaIntegerMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WernerNPT.Tabia

/-- The nearest-integer convention used in the balanced dyadic
certificates, including negative entries and exact half-integers. -/
def tabiaRoundRational (p d : ℤ) : ℤ :=
  (2*p+d)/(2*d)

/-- The integer rounding computation approximates the exact rational
by at most one half in complex norm. -/
theorem tabia_round_rational_error (p d : ℤ) (hd : 0<d) :
    ‖(((p : ℝ)/(d : ℝ) : ℝ) : ℂ) - (tabiaRoundRational p d : ℂ)‖ ≤ 1/2 := by
  let q := tabiaRoundRational p d
  let e := (2*p+d)%(2*d)
  have hb : (0:ℤ) < 2*d := mul_pos (by decide) hd
  have hEq : e + (2*d)*q = 2*p+d := by
    exact Int.emod_add_mul_ediv (2*p+d) (2*d)
  have he₁ : 0≤e := Int.emod_nonneg _ hb.ne'
  have he₂ : e<2*d := Int.emod_lt_of_pos _ hb
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have heR : (e:ℝ) + (2*(d:ℝ))*(q:ℝ) = 2*(p:ℝ)+(d:ℝ) := by exact_mod_cast hEq
  have hLo : (0:ℝ)≤e := by exact_mod_cast he₁
  have hHi : (e:ℝ)<2*(d:ℝ) := by exact_mod_cast he₂
  have hMul : ((p:ℝ)/(d:ℝ)-(q:ℝ))*(2*(d:ℝ)) =
      2*(p:ℝ)-2*(d:ℝ)*(q:ℝ) := by
    field_simp [hdR.ne']
    <;> ring
  change ‖(((p:ℝ)/(d:ℝ) : ℝ) : ℂ) - (q:ℂ)‖ ≤ 1/2
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  have hPos : (0:ℝ)<2*(d:ℝ) := mul_pos (by norm_num) hdR
  constructor
  · apply (mul_le_mul_iff_right₀ hPos).mp
    rw [mul_comm (2*(d:ℝ)) ((p:ℝ)/(d:ℝ)-(q:ℝ)),hMul]
    nlinarith only [heR,hLo]
  · apply (mul_le_mul_iff_right₀ hPos).mp
    rw [mul_comm (2*(d:ℝ)) ((p:ℝ)/(d:ℝ)-(q:ℝ)),hMul]
    nlinarith only [heR,hHi]

end WernerNPT.Tabia
