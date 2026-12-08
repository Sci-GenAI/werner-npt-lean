import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

/-- A positive weight difference makes the adjoint lowering step
injective on the corresponding weight eigenspace. -/
theorem lowering_nonzero_of_positive_weight_difference {m : Type*}
    [Fintype m] [DecidableEq m]
    (E : Matrix m m ℂ) (v : m → ℂ) (w : ℝ)
    (hv : v ≠ 0) (hw : 0 < w)
    (hWeight : (E*Eᴴ-Eᴴ*E) *ᵥ v = w • v) :
    Eᴴ *ᵥ v ≠ 0 := by
  intro hZero
  have hNonnegative : 0 ≤ (dotProduct (star v) ((Eᴴ*E) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_conjTranspose_mul_self E).dotProduct_mulVec_nonneg v)).1
  have hNorm : 0 < (dotProduct (star v) v).re := by
    have h := (Matrix.PosDef.one (n := m) (R := ℂ)).dotProduct_mulVec_pos hv
    rw [Matrix.one_mulVec] at h
    exact (Complex.pos_iff.mp h).1
  have hFirst : (E*Eᴴ) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec,hZero,Matrix.mulVec_zero]
  have h := congrArg (fun x => (dotProduct (star v) x).re) hWeight
  simp only [Matrix.sub_mulVec,hFirst,zero_sub,dotProduct_neg,Complex.neg_re,
    dotProduct_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h
  linarith only [h,hNonnegative,mul_pos hw hNorm]

/-- A highest-weight vector forces every simple weight difference
encoded by its raising commutator to be nonnegative. -/
theorem highest_weight_difference_nonnegative {m : Type*}
    [Fintype m] [DecidableEq m]
    (E : Matrix m m ℂ) (v : m → ℂ) (w : ℝ)
    (hv : v ≠ 0) (hZero : E *ᵥ v=0)
    (hWeight : (E*Eᴴ-Eᴴ*E) *ᵥ v = w • v) :
    0 ≤ w := by
  have hSecond : (Eᴴ*E) *ᵥ v=0 := by rw [← Matrix.mulVec_mulVec,hZero,Matrix.mulVec_zero]
  have hNorm : 0 < (dotProduct (star v) v).re := by
    have h := (Matrix.PosDef.one (n := m) (R := ℂ)).dotProduct_mulVec_pos hv
    rw [Matrix.one_mulVec] at h
    exact (Complex.pos_iff.mp h).1
  have h := (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_self_mul_conjTranspose E).dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec,hSecond,sub_zero] at hWeight
  rw [hWeight,dotProduct_smul] at h
  exact nonneg_of_mul_nonneg_left (by simpa [Complex.real_smul,Complex.mul_re] using h) hNorm

end WernerNPT.Tabia
