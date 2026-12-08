import WernerNPT.TabiaOneBodyRelabel
import Mathlib.Tactic.Abel

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

/-- An independent action on each factor has the sum of the
local commutators. The mixed-factor terms cancel exactly. -/
theorem tabia_kronecker_bracket {a b R : Type*}
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [CommRing R]
    (A C : Matrix a a R) (B D : Matrix b b R) :
    let I := (1 : Matrix a a R)
    let J := (1 : Matrix b b R)
    ((A ⊗ₖ J)+(I ⊗ₖ B))*((C ⊗ₖ J)+(I ⊗ₖ D)) -
      ((C ⊗ₖ J)+(I ⊗ₖ D))*((A ⊗ₖ J)+(I ⊗ₖ B)) =
      ((A*C-C*A) ⊗ₖ J) + (I ⊗ₖ (B*D-D*B)) := by
  dsimp only
  have hl : ((A*C-C*A) ⊗ₖ (1 : Matrix b b R)) =
      ((A*C) ⊗ₖ (1 : Matrix b b R)) - ((C*A) ⊗ₖ (1 : Matrix b b R)) := by
    apply Matrix.ext
    intro r t
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  have hr : ((1 : Matrix a a R) ⊗ₖ (B*D-D*B)) =
      ((1 : Matrix a a R) ⊗ₖ (B*D)) - ((1 : Matrix a a R) ⊗ₖ (D*B)) := by
    apply Matrix.ext
    intro r t
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  rw [hl, hr]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  abel

private theorem reindex_bracket {a b R : Type*}
    [Fintype a] [Fintype b] [CommRing R]
    (e : a ≃ b) (E F : Matrix a a R) :
    Matrix.reindex e e (E*F-F*E) =
      (Matrix.reindex e e E)*(Matrix.reindex e e F) -
      (Matrix.reindex e e F)*(Matrix.reindex e e E) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_sub]
  rfl

private theorem one_site_bracket {χ R : Type*}
    [Fintype χ] [DecidableEq χ] [CommRing R] (E F : Matrix χ χ R) :
    diagramOneBodySum (ι := Fin 1) E * diagramOneBodySum (ι := Fin 1) F -
      diagramOneBodySum (ι := Fin 1) F * diagramOneBodySum (ι := Fin 1) E =
      diagramOneBodySum (ι := Fin 1) (E*F-F*E) := by
  let e := Equiv.funUnique (Fin 1) χ
  have he (H : Matrix χ χ R) : Matrix.reindex e e (diagramOneBodySum (ι := Fin 1) H) = H := by
    apply Matrix.ext
    intro x y
    have hz (k : Fin 1) : k = 0 := Subsingleton.elim k 0
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, diagramOneBodySum, Matrix.of_apply,
      Fin.sum_univ_one, hz, e, Equiv.funUnique]
  apply (Matrix.reindex e e).injective
  rw [reindex_bracket, he, he, he]

/-- The physical sum of one-site generators carries the commutator
of the color operators, for arbitrarily many word sites. -/
theorem diagram_one_body_fin_bracket {χ R : Type*}
    [Fintype χ] [DecidableEq χ] [CommRing R] (E F : Matrix χ χ R) (n : ℕ) :
    diagramOneBodySum (ι := Fin n) E * diagramOneBodySum (ι := Fin n) F -
      diagramOneBodySum (ι := Fin n) F * diagramOneBodySum (ι := Fin n) E =
      diagramOneBodySum (ι := Fin n) (E*F-F*E) := by
  induction n with
  | zero =>
    have h (A : Matrix χ χ R) : diagramOneBodySum (ι := Fin 0) A = 0 := by
      apply Matrix.ext
      intro x y
      simp [diagramOneBodySum]
    simp only [h, Matrix.mul_zero, sub_zero]
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
    let f := e.symm.arrowCongr (Equiv.refl χ)
    let g := Equiv.sumArrowEquivProdArrow (Fin n) (Fin 1) χ
    have hf (H : Matrix χ χ R) :
        Matrix.reindex f f (diagramOneBodySum (ι := Fin (n+1)) H) =
          diagramOneBodySum (ι := Fin n ⊕ Fin 1) H :=
      diagram_one_body_relabel_sites e.symm H
    apply (Matrix.reindex f f).injective
    rw [reindex_bracket, hf, hf, hf]
    apply (Matrix.reindex g g).injective
    rw [reindex_bracket, diagram_one_body_split E, diagram_one_body_split F,
      diagram_one_body_split (E*F-F*E), tabia_kronecker_bracket, ih, one_site_bracket]

end WernerNPT.Tabia
