import WernerNPT.FaisalBellKraus
import WernerNPT.FaisalRankOneEffects
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

abbrev FaisalBellIndex := Bool × Bool

/-- The Bell amplitudes in computational order, of squared norm two. -/
def faisalBellVector (a : FaisalBellIndex) : FaisalBellIndex → ℂ :=
  fun r => (bellInteger a r : ℂ)

def faisalBellDyad (a b : FaisalBellIndex) : Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  Matrix.vecMulVec (faisalBellVector a) (star (faisalBellVector b))

noncomputable def faisalBellProjector (a : FaisalBellIndex) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  (1/2 : ℝ) • faisalBellDyad a a

noncomputable def faisalBellCoefficient (R : Matrix FaisalBellIndex FaisalBellIndex ℂ)
    (a b : FaisalBellIndex) : ℂ :=
  faisalPairing R (faisalBellVector b) (faisalBellVector a)

noncomputable def faisalBellProbability (R : Matrix FaisalBellIndex FaisalBellIndex ℂ)
    (a : FaisalBellIndex) : ℝ := (faisalBellCoefficient R a a).re/2

noncomputable def faisalBellMix (w : FaisalBellIndex → ℝ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  ∑ i, w i • faisalBellProjector i

theorem faisal_bell_vector_real (a : FaisalBellIndex) :
    star (faisalBellVector a) = faisalBellVector a := by
  funext i
  simp [faisalBellVector, Complex.star_def]

theorem faisal_bell_vector_orthogonal (a b : FaisalBellIndex) :
    dotProduct (star (faisalBellVector a)) (faisalBellVector b) =
      (if a=b then 2 else 0 : ℂ) := by
  have h : ∀ a b : FaisalBellIndex, (∑ r : FaisalBellIndex, bellInteger a r*bellInteger b r) =
      if a=b then 2 else 0 := by decide +kernel
  rw [faisal_bell_vector_real]
  change (∑ r : FaisalBellIndex, (bellInteger a r : ℂ)*(bellInteger b r : ℂ)) = _
  exact_mod_cast (h a b)

theorem faisal_bell_projectors_sum : (∑ i, faisalBellProjector i) = 1 := by
  have h : ∀ r s : FaisalBellIndex, (∑ a : FaisalBellIndex, bellInteger a r*bellInteger a s) =
      if r=s then 2 else 0 := by decide +kernel
  ext r s
  simp only [faisalBellProjector, faisalBellDyad, faisal_bell_vector_real,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul]
  rw [← Finset.mul_sum]
  have hc : (∑ i, faisalBellVector i r * faisalBellVector i s) =
      (if r=s then 2 else 0 : ℂ) := by
    unfold faisalBellVector
    exact_mod_cast (h r s)
  rw [hc]
  by_cases hrs : r=s <;> simp [Matrix.one_apply, hrs]

theorem faisal_bell_projector_trace (a : FaisalBellIndex) : (faisalBellProjector a).trace=1 := by
  rw [faisalBellProjector, Matrix.trace_smul, faisalBellDyad, Matrix.trace_vecMulVec, dotProduct_comm,
    faisal_bell_vector_orthogonal, ite_eq_left rfl]
  norm_num [Complex.real_smul]

/-- Expand an arbitrary two-qubit matrix using Bell dyads. -/
theorem faisal_bell_decompose (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    R = ∑ a, ∑ b, (faisalBellCoefficient R a b/4) • faisalBellDyad a b := by
  calc
    R = (∑ a, faisalBellProjector a) * R * (∑ b, faisalBellProjector b) := by
      rw [faisal_bell_projectors_sum, one_mul, mul_one]
    _ = ∑ a, ∑ b, (faisalBellProjector a * R * faisalBellProjector b) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      unfold faisalBellProjector faisalBellDyad
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.vecMulVec_mul (faisalBellVector a) (star (faisalBellVector a)) R,
        Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec]
      ext i j
      simp [faisalBellCoefficient, faisalPairing, Matrix.vecMulVec_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
      ring

theorem faisal_bell_mix_trace (w : FaisalBellIndex → ℝ) :
    (faisalBellMix w).trace = ((∑ i, w i : ℝ) : ℂ) := by
  simp [faisalBellMix, Matrix.trace_sum, Matrix.trace_smul, faisal_bell_projector_trace,
    Complex.real_smul]

theorem faisal_bell_coefficient_real (R : Matrix FaisalBellIndex FaisalBellIndex ℂ)
    (hR : R.PosSemidef) (a : FaisalBellIndex) :
    faisalBellCoefficient R a a = (2*faisalBellProbability R a : ℝ) := by
  have hz := (Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg (faisalBellVector a))).2
  apply Complex.ext
  · simp [faisalBellProbability]; ring
  · exact hz.symm

theorem faisal_bell_prob_trace (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) (a : FaisalBellIndex) :
    faisalBellProbability R a = (faisalBellProjector a * R).trace.re := by
  unfold faisalBellProbability faisalBellProjector faisalBellCoefficient faisalBellDyad faisalPairing
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    dotProduct_comm (faisalBellVector a), ← Matrix.dotProduct_mulVec]
  simp [Complex.real_smul, Complex.mul_re, div_eq_mul_inv, mul_comm]

theorem faisal_bell_prob_sum (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    ∑ a, faisalBellProbability R a = R.trace.re := by
  simp only [faisal_bell_prob_trace]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, faisal_bell_projectors_sum, one_mul]

theorem faisal_bell_prob_nonneg (R : Matrix FaisalBellIndex FaisalBellIndex ℂ)
    (hR : R.PosSemidef) (a : FaisalBellIndex) : 0 ≤ faisalBellProbability R a := by
  apply div_nonneg _ (by norm_num)
  exact (Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg (faisalBellVector a))).1

private theorem faisal_bell_projector_mul (a b : FaisalBellIndex) :
    faisalBellProjector a*faisalBellProjector b = if a=b then faisalBellProjector a else 0 := by
  unfold faisalBellProjector faisalBellDyad
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    faisal_bell_vector_orthogonal]
  by_cases h : a=b
  · subst b
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  · simp [h,Matrix.vecMulVec_zero]

theorem faisal_bell_mix_prob (w : FaisalBellIndex → ℝ) (a : FaisalBellIndex) :
    faisalBellProbability (faisalBellMix w) a = w a := by
  rw [faisal_bell_prob_trace]
  simp only [faisalBellMix, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  calc
    _ = ∑ b, (if a=b then w b else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.mul_smul, faisal_bell_projector_mul]
      by_cases h : a=b <;> simp [h, Matrix.trace_smul, faisal_bell_projector_trace,
        Complex.real_smul]
    _ = _ := by simp

end WernerNPT
