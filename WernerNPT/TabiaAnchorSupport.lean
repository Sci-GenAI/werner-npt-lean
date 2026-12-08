import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

/-- Adding the anchor Gram matrix can be used to certify the defect
on its orthogonal complement. -/
theorem posSemidef_of_anchor_completion {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : Matrix m m ℂ) (U : Matrix m n ℂ) (c : ℝ) (hc : c ≠ 0)
    (hD : D.IsHermitian) (hDU : D*U=0) (hU : Uᴴ*U=c • (1 : Matrix n n ℂ))
    (hPSD : (D+U*Uᴴ).PosSemidef) : D.PosSemidef := by
  let P : Matrix m m ℂ := c⁻¹ • (U*Uᴴ)
  have hP : Pᴴ=P := by
    simp [P,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul]
  have hDP : D*P=0 := by
    simp [P,← Matrix.mul_assoc,hDU]
  have hPD : P*D=0 := by
    simpa only [Matrix.conjTranspose_mul,hP,hD.eq,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hDP
  have hUP : Uᴴ*P=Uᴴ := by
    rw [show P=c⁻¹ • (U*Uᴴ) from rfl,Matrix.mul_smul,← Matrix.mul_assoc,hU,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hcancel : Uᴴ*(1-P)=0 := by simp [Matrix.mul_sub,hUP]
  have hp := hPSD.conjTranspose_mul_mul_same (1-P)
  convert hp using 1
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP]
  rw [Matrix.mul_assoc (1-P),Matrix.add_mul,Matrix.mul_assoc U Uᴴ (1-P),hcancel,Matrix.mul_zero,add_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,hDP,sub_zero,
    Matrix.sub_mul,Matrix.one_mul,hPD,sub_zero]

end WernerNPT.Tabia
