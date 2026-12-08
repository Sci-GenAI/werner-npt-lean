import WernerNPT.TabiaWeightSupportTransfer
import WernerNPT.TabiaOccupationMetric

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- Normalize the physical operator to use the spectral reduction,
while checking the quadratic form and the raising equations in the
original occupation coordinates used by the integer certificates. -/
theorem tabia_posSemidef_of_raw_weight_tests {m W A : Type*}
    [Fintype m] [DecidableEq m] [DecidableEq W]
    (weight : m → W) (next : A → W → W) (score : W → ℤ)
    (H₀ : Matrix m m ℂ) (R₀ : A → Matrix m m ℂ) (mass : m → ℝ)
    (hMass : ∀ i, 0 < mass i) (hH₀ : H₀.IsHermitian)
    (hDiag : ∀ i j, weight i ≠ weight j → H₀ i j = 0)
    (hComm : ∀ a,
      let H := occupationInvScale mass * H₀ * occupationInvScale mass
      let R := occupationScale mass * R₀ a * occupationInvScale mass
      H * R = R * H)
    (hRaise : ∀ a i j, weight i ≠ next a (weight j) → R₀ a i j = 0)
    (hScore : ∀ a w, score w < score (next a w))
    (hTest : ∀ w x, (∀ i, weight i ≠ w → x i = 0) →
      (∀ a, R₀ a *ᵥ x = 0) → 0 ≤ (dotProduct (star x) (H₀ *ᵥ x)).re) :
    H₀.PosSemidef := by
  let Q := occupationInvScale mass
  let S := occupationScale mass
  let H := Q * H₀ * Q
  let R (a : A) := S * R₀ a * Q
  have hQ : Qᴴ = Q := (occupation_inv_scale_hermitian mass).eq
  have hInv : Q*S=1 := occupation_inverse_scale mass hMass
  have hH : H.IsHermitian := by
    simpa only [H, hQ] using Matrix.isHermitian_conjTranspose_mul_mul Q hH₀
  have hHPSD : H.PosSemidef := by
    refine tabia_posSemidef_of_weight_supported_tests weight next score H R hH ?_ hComm ?_ hScore ?_
    · intro i j h
      simp only [H, Q, occupationInvScale, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hDiag i j h, mul_zero, zero_mul]
    · intro a i j h
      simp only [R, S, Q, occupationScale, occupationInvScale, Matrix.mul_diagonal,
        Matrix.diagonal_mul, hRaise a i j h, mul_zero, zero_mul]
    · intro w x hx hR
      let y := Q *ᵥ x
      have hy : ∀ i, weight i ≠ w → y i = 0 := by
        intro i hi
        simp only [y, Q, occupationInvScale, Matrix.mulVec_diagonal, hx i hi, mul_zero]
      have hKernel (a : A) : R₀ a *ᵥ y = 0 := by
        have hc : Q*R a = R₀ a*Q := by
          calc
            _ = (Q*S)*R₀ a*Q := by simp only [R, Matrix.mul_assoc]
            _ = _ := by rw [hInv, Matrix.one_mul]
        have he := congrArg (fun z => Q *ᵥ z) (hR a)
        change Q *ᵥ (R a *ᵥ x) = Q *ᵥ 0 at he
        rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at he
        exact he
      have hForm : dotProduct (star y) (H₀ *ᵥ y) = dotProduct (star x) (H *ᵥ x) := by
        simp only [y, H, Matrix.star_mulVec, hQ, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [← hForm]
      exact hTest w y hy hKernel
  exact (occupation_normalization_psd_iff H₀ mass hMass).mp hHPSD

end WernerNPT.Tabia
