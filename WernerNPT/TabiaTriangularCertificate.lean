import WernerNPT.TabiaIntegerMargin
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- The integer change-of-basis matrix is checked to be lower
triangular with all diagonal entries nonzero. -/
def tabiaIntegerLowerTriangularCheck {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i =>
    decide (W i i ≠ 0) && ((List.finRange n).all fun j => decide (i<j → W i j=0))

/-- The executable triangular check proves that the complex
congruence has an invertible change of basis. -/
theorem tabia_isUnit_det_of_integer_lower_triangular_check {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℤ) (h : tabiaIntegerLowerTriangularCheck W = true) :
    IsUnit (W.map (Int.castRingHom ℂ)).det := by
  let M := W.map (Int.castRingHom ℂ)
  have hRow (i : Fin n) :
      W i i ≠ 0 ∧ ∀ j : Fin n, i<j → W i j=0 := by
    have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hi
    exact ⟨hi.1,fun j => hi.2 j (List.mem_finRange j)⟩
  have hTri : M.IsLowerTriangular := by
    intro i j hij
    change i<j at hij
    change M i j=0
    simp only [M, Matrix.map_apply, (hRow i).2 j hij, map_zero]
  change IsUnit M.det
  rw [Matrix.det_of_isLowerTriangular M hTri]
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simpa only [M,Matrix.map_apply,Int.coe_castRingHom,Int.cast_ne_zero] using (hRow i).1

end WernerNPT.Tabia
