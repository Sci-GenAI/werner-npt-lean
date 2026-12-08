import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fintype.BigOperators

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

/-- Transpose the first tensor factor, retaining the second factor's
row and column positions. -/
def diagramFirstTranspose {A B R : Type*} (D : Matrix (A × B) (A × B) R) :
    Matrix (A × B) (A × B) R :=
  Matrix.of fun i j => D (j.1,i.2) (i.1,j.2)

private def swapFirstInternal (A B : Type*) :
    ((A × B) × (A × B)) ≃ ((A × B) × (A × B)) where
  toFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  invFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The partial transpose exchanges the two local multipliers on
the transposed side. This identity applies to nonunitary changes of
basis and to polynomial-valued generators. -/
theorem diagram_first_transpose_product {A B R : Type*} [Fintype A] [Fintype B]
    [CommSemiring R]
    (D : Matrix (A × B) (A × B) R)
    (L L' : Matrix A A R) (K K' : Matrix B B R) :
    diagramFirstTranspose ((L ⊗ₖ K)*D*(L' ⊗ₖ K')) =
      (L'ᵀ ⊗ₖ K)*diagramFirstTranspose D*(Lᵀ ⊗ₖ K') := by
  ext i j
  let a (p : (A × B) × (A × B)) :=
    L j.1 p.1.1 * K i.2 p.1.2 * D p.1 p.2 * (L' p.2.1 i.1 * K' p.2.2 j.2)
  let b (p : (A × B) × (A × B)) :=
    L' p.1.1 i.1 * K i.2 p.1.2 * D (p.2.1,p.1.2) (p.1.1,p.2.2) *
      (L j.1 p.2.1 * K' p.2.2 j.2)
  simp only [diagramFirstTranspose,Matrix.of_apply,Matrix.mul_apply,
    Finset.sum_mul]
  change (∑ y : A × B, ∑ x : A × B, a (x,y)) =
    ∑ y : A × B, ∑ x : A × B, b (x,y)
  rw [Finset.sum_comm (f := fun y x => a (x,y)),
    Finset.sum_comm (f := fun y x => b (x,y)),
    ← Fintype.sum_prod_type a,← Fintype.sum_prod_type b]
  apply Fintype.sum_equiv (swapFirstInternal A B)
  intro p
  change (L j.1 p.1.1 * K i.2 p.1.2) * D p.1 p.2 * (L' p.2.1 i.1 * K' p.2.2 j.2) =
    (L' p.2.1 i.1 * K i.2 p.1.2) * D (p.1.1,p.1.2) (p.2.1,p.2.2) *
      (L j.1 p.1.1 * K' p.2.2 j.2)
  ac_rfl

/-- The tensor of one fixed matrix at all word sites. -/
def diagramUniformTensor {ι χ R : Type*} [Fintype ι] [CommMonoid R]
    (A : Matrix χ χ R) : Matrix (ι → χ) (ι → χ) R :=
  Matrix.of fun x y => ∏ k : ι, A (x k) (y k)

/-- Change site coordinates by a permutation. -/
def diagramSitePermutation {ι χ R : Type*} [Fintype ι] [DecidableEq χ]
    [Zero R] [One R] (π : Equiv.Perm ι) : Matrix (ι → χ) (ι → χ) R :=
  Matrix.of fun x y => if y=x ∘ π then 1 else 0

/-- Every permutation diagram commutes with the uniform tensor
action before the input legs are transposed. -/
theorem diagram_permutation_commutes_uniform {ι χ R : Type*} [Fintype ι] [Fintype χ]
    [DecidableEq ι] [DecidableEq χ] [CommSemiring R]
    (π : Equiv.Perm ι) (A : Matrix χ χ R) :
    diagramUniformTensor (ι := ι) A * diagramSitePermutation π =
      diagramSitePermutation π * diagramUniformTensor A := by
  classical
  ext x y
  have h (z : ι → χ) : y=z ∘ π ↔ z=y ∘ π.symm := by
    constructor
    · intro hz
      funext i
      simpa [Function.comp_apply] using (congrFun hz (π.symm i)).symm
    · intro hz
      funext i
      simp [hz,Function.comp_apply]
  simp only [Matrix.mul_apply,diagramSitePermutation,diagramUniformTensor,Matrix.of_apply,
    mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul]
  simp_rw [h]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]
  simp only [Function.comp_apply]
  apply Fintype.prod_equiv π.symm
  intro i
  rw [π.apply_symm_apply]

end WernerNPT.Tabia
