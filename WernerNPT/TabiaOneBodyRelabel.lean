import WernerNPT.TabiaMixedTensorAction
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

/-- Relabeling the sites of a word leaves the summed one-site
generator unchanged in the relabeled coordinates. -/
theorem diagram_one_body_relabel_sites {a b χ R : Type*}
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq χ] [CommSemiring R]
    (e : a ≃ b) (E : Matrix χ χ R) :
    let f := e.arrowCongr (Equiv.refl χ)
    Matrix.reindex f f (diagramOneBodySum (ι := a) E) = diagramOneBodySum (ι := b) E := by
  classical
  dsimp only
  apply Matrix.ext
  intro x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, diagramOneBodySum, Matrix.of_apply]
  apply Fintype.sum_equiv e
  intro i
  change (if ∀ k : a, k ≠ i → x (e k) = y (e k) then E (x (e i)) (y (e i)) else 0) =
    if ∀ k : b, k ≠ e i → x k = y k then E (x (e i)) (y (e i)) else 0
  have h : (∀ k : a, k ≠ i → x (e k) = y (e k)) ↔
      (∀ k : b, k ≠ e i → x k = y k) := by
    constructor
    · intro hz k hk
      have hi : e.symm k ≠ i := fun h => hk ((e.apply_symm_apply k).symm.trans (congrArg e h))
      simpa only [e.apply_symm_apply] using hz (e.symm k) hi
    · intro hz k hk
      exact hz (e k) (fun h => hk (e.injective h))
  simp only [h]

/-- The two-site action is the sum of generators on the two
physical output registers. -/
theorem diagram_one_body_fin_two {χ R : Type*} [DecidableEq χ] [CommSemiring R]
    (E : Matrix χ χ R) :
    Matrix.reindex (finTwoArrowEquiv χ) (finTwoArrowEquiv χ)
      (diagramOneBodySum (ι := Fin 2) E) =
      E ⊗ₖ (1 : Matrix χ χ R) + ((1 : Matrix χ χ R) ⊗ₖ E) := by
  classical
  apply Matrix.ext
  intro x y
  have h₀ : (∀ j : Fin 2, j ≠ 0 →
      (finTwoArrowEquiv χ).symm x j = (finTwoArrowEquiv χ).symm y j) ↔ x.2 = y.2 := by
    constructor
    · intro h
      exact h 1 (by decide)
    · intro h j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact h
  have h₁ : (∀ j : Fin 2, j ≠ 1 →
      (finTwoArrowEquiv χ).symm x j = (finTwoArrowEquiv χ).symm y j) ↔ x.1 = y.1 := by
    constructor
    · intro h
      exact h 0 (by decide)
    · intro h j hj
      fin_cases j
      · exact h
      · exact (hj rfl).elim
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, diagramOneBodySum, Matrix.of_apply,
    Fin.sum_univ_two, h₀, h₁, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  rfl

end WernerNPT.Tabia
