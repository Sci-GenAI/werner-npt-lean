import WernerNPT.TabiaBalancedMarginTransfer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

private theorem norm_cast_integer (a : ℤ) : ‖(a : ℂ)‖ = ((|a| : ℤ) : ℝ) := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, Int.cast_abs]

private theorem cast_integer_adjoint {m : Type*} (A : Matrix m m ℤ) :
    (A.map (Int.castRingHom ℂ))ᴴ = Aᵀ.map (Int.castRingHom ℂ) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply,
    Int.coe_castRingHom, star_intCast]

/-- Interpret integer rounding and row-margin checks as positivity
of the exact Hermitian matrix. The left inverse comes from the unit
determinant of the integer change of basis viewed over the complex field. -/
theorem tabia_posSemidef_of_integer_congruence_margin {m : Type*}
    [Fintype m] [DecidableEq m] (H : Matrix m m ℂ) (T W : Matrix m m ℤ)
    (hH : H.IsHermitian) (hW : IsUnit (W.map (Int.castRingHom ℂ)).det)
    (hErr : ∀ i j, ‖H i j - (T i j : ℂ)‖ ≤ 1/2)
    (hMargin : ∀ i,
      let X := W*T*Wᵀ
      2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥
        (∑ k, |W i k|) * (∑ j, ∑ k, |W j k|)) :
    H.PosSemidef := by
  let C := W.map (Int.castRingHom ℂ)
  let T' := T.map (Int.castRingHom ℂ)
  let X := W*T*Wᵀ
  have hInv : C⁻¹*C=1 := Matrix.nonsing_inv_mul C hW
  have hX : C*T'*Cᴴ = X.map (Int.castRingHom ℂ) := by
    simp only [C,T',X,cast_integer_adjoint,Matrix.map_mul]
  refine tabia_posSemidef_of_rounded_congruence H T' C C⁻¹ (1/2) hH hInv ?_ ?_
  · intro i j
    simpa only [T',Matrix.sub_apply,Matrix.map_apply,Int.coe_castRingHom] using hErr i j
  · intro i
    change (∑ j, if i=j then 0 else ‖(C*T'*Cᴴ) i j‖) +
        1/2 * (∑ k, ‖C i k‖) * (∑ j, ∑ k, ‖C j k‖) ≤ ((C*T'*Cᴴ) i i).re
    rw [hX]
    have hZ : (∑ k, ((|W i k| : ℤ) : ℝ)) * (∑ j, ∑ k, ((|W j k| : ℤ) : ℝ)) ≤
        2 * ((X i i : ℝ) - ∑ j, if i=j then 0 else ((|X i j| : ℤ) : ℝ)) := by
      exact_mod_cast hMargin i
    simp only [C,Matrix.map_apply,Int.coe_castRingHom,norm_cast_integer,Complex.intCast_re]
    linarith only [hZ]

end WernerNPT.Tabia
