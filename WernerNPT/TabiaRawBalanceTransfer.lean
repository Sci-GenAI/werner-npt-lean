import WernerNPT.TabiaBalancedSectorPositivity
import WernerNPT.TabiaOccupationMetric

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- The canonical balanced restriction can be tested on raw occupation
coefficients, while the color action is normalized for the spectral
argument. -/
theorem tabia_posSemidef_of_raw_canonical_balanced_test {m : Type*}
    [Fintype m] [DecidableEq m] (weight : m → Fin 3 → ℤ) (mass : m → ℝ)
    (H₀ : Matrix m m ℂ) (R : Fin 3 → Fin 3 → Matrix m m ℂ)
    (hMass : ∀ i, 0 < mass i) (hH₀ : H₀.IsHermitian)
    (hSum : ∀ i, (∑ a, weight i a)=2)
    (hBlock : ∀ i j, weight i ≠ weight j → H₀ i j = 0)
    (hGap : ∀ i j, i≠j → R i j*(R i j)ᴴ-(R i j)ᴴ*R i j =
      diagonal (fun r => ((weight r i-weight r j : ℤ) : ℂ)))
    (hComm : ∀ i j,
      let H := occupationInvScale mass * H₀ * occupationInvScale mass
      H*(R i j)ᴴ=(R i j)ᴴ*H)
    (hShift : ∀ i j r t, i≠j → weight r ≠ chargeLower (weight t) i j → (R i j)ᴴ r t=0)
    (hTest : ∀ x, (∀ i, weight i ≠ ![1,1,0] → x i = 0) →
      0 ≤ (dotProduct (star x) (H₀ *ᵥ x)).re) : H₀.PosSemidef := by
  let Q := occupationInvScale mass
  let H := Q*H₀*Q
  have hQ : Qᴴ=Q := (occupation_inv_scale_hermitian mass).eq
  have hH : H.IsHermitian := by
    simpa only [H,hQ] using Matrix.isHermitian_conjTranspose_mul_mul Q hH₀
  apply (occupation_normalization_psd_iff H₀ mass hMass).mp
  change H.PosSemidef
  refine posSemidef_of_canonical_balanced_coordinate_test H R weight hH hSum ?_ hGap hComm hShift ?_
  · intro i j h
    simp only [H, Q, occupationInvScale, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hBlock i j h, mul_zero, zero_mul]
  · intro x hx
    let y := Q *ᵥ x
    have hy : ∀ i, weight i ≠ ![1,1,0] → y i=0 := by
      intro i hi
      simp only [y,Q,occupationInvScale,Matrix.mulVec_diagonal,hx i hi,mul_zero]
    have he : dotProduct (star y) (H₀ *ᵥ y) = dotProduct (star x) (H *ᵥ x) := by
      simp only [y,H,Matrix.star_mulVec,hQ,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
    rw [← he]
    exact hTest y hy

end WernerNPT.Tabia
