import WernerNPT.TabiaDiagramCovariance
import Mathlib.Tactic.NoncommRing

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

section PartialTranspose

variable {A B R : Type*} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [CommRing R]

private theorem diagram_first_transpose_sub (X Y : Matrix (A × B) (A × B) R) :
    diagramFirstTranspose (X-Y)=diagramFirstTranspose X-diagramFirstTranspose Y := by
  ext i j
  rfl

/-- Partial transpose sends the infinitesimal action on the first
input to its negative transpose. The other tensor factor keeps
the same infinitesimal action. -/
theorem diagram_first_transpose_commutator (D : Matrix (A × B) (A × B) R)
    (L : Matrix A A R) (K : Matrix B B R) :
    diagramFirstTranspose (((L ⊗ₖ (1 : Matrix B B R)) + ((1 : Matrix A A R) ⊗ₖ K))*D -
      D*((L ⊗ₖ (1 : Matrix B B R)) + ((1 : Matrix A A R) ⊗ₖ K))) =
    (((1 : Matrix A A R) ⊗ₖ K) - (Lᵀ ⊗ₖ (1 : Matrix B B R)))*diagramFirstTranspose D -
      diagramFirstTranspose D*(((1 : Matrix A A R) ⊗ₖ K) - (Lᵀ ⊗ₖ (1 : Matrix B B R))) := by
  have hi : (1 : Matrix A A R) ⊗ₖ (1 : Matrix B B R) = 1 := by
    exact Matrix.one_kronecker_one
  have h1 := diagram_first_transpose_product D L (1 : Matrix A A R)
    (1 : Matrix B B R) (1 : Matrix B B R)
  have h2 := diagram_first_transpose_product D (1 : Matrix A A R) L
    (1 : Matrix B B R) (1 : Matrix B B R)
  have h3 := diagram_first_transpose_product D (1 : Matrix A A R) (1 : Matrix A A R)
    K (1 : Matrix B B R)
  have h4 := diagram_first_transpose_product D (1 : Matrix A A R) (1 : Matrix A A R)
    (1 : Matrix B B R) K
  simp only [hi,Matrix.mul_one,Matrix.one_mul,Matrix.transpose_one] at h1 h2 h3 h4
  have hadd (X Y : Matrix (A × B) (A × B) R) :
      diagramFirstTranspose (X+Y)=diagramFirstTranspose X+diagramFirstTranspose Y := by
    ext i j
    rfl
  rw [Matrix.add_mul,Matrix.mul_add,diagram_first_transpose_sub,hadd,hadd,h1,h2,h3,h4]
  noncomm_ring

/-- The partially transposed diagram commutes with the action on
dual inputs paired with the ordinary action on all other sites. -/
theorem diagram_first_transpose_commutes_infinitesimal
    (D : Matrix (A × B) (A × B) R) (L : Matrix A A R) (K : Matrix B B R)
    (h : ((L ⊗ₖ (1 : Matrix B B R)) + ((1 : Matrix A A R) ⊗ₖ K))*D =
      D*((L ⊗ₖ (1 : Matrix B B R)) + ((1 : Matrix A A R) ⊗ₖ K))) :
    (((1 : Matrix A A R) ⊗ₖ K) - (Lᵀ ⊗ₖ (1 : Matrix B B R)))*diagramFirstTranspose D =
      diagramFirstTranspose D*(((1 : Matrix A A R) ⊗ₖ K) - (Lᵀ ⊗ₖ (1 : Matrix B B R))) := by
  apply sub_eq_zero.mp
  rw [← diagram_first_transpose_commutator,h,sub_self] <;> rfl

end PartialTranspose

section SitePermutations

variable {ι χ R : Type*} [Fintype ι] [Fintype χ] [DecidableEq ι] [DecidableEq χ]
  [CommSemiring R]

/-- Derivative of the uniform tensor action. Each summand applies
the generator at one site and the identity at every other site. -/
def diagramOneBodySum (E : Matrix χ χ R) : Matrix (ι → χ) (ι → χ) R :=
  Matrix.of fun x y => ∑ i : ι, if ∀ j : ι, j≠i → x j=y j then E (x i) (y i) else 0

/-- A permutation diagram commutes with the sum of the same
one-body action on all word sites. -/
theorem diagram_permutation_commutes_one_body (π : Equiv.Perm ι) (E : Matrix χ χ R) :
    diagramOneBodySum (ι := ι) E * diagramSitePermutation π =
      diagramSitePermutation π * diagramOneBodySum E := by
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
  simp only [Matrix.mul_apply,diagramSitePermutation,Matrix.of_apply,
    mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul]
  simp_rw [h]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]
  unfold diagramOneBodySum
  apply Fintype.sum_equiv π.symm
  intro i
  simp only [Matrix.of_apply,Function.comp_apply,π.apply_symm_apply]
  congr 1
  apply propext
  constructor
  · intro he j hj
    have hne : π j≠i := fun heq => hj (by simpa using congrArg π.symm heq)
    simpa using he (π j) hne
  · intro he j hj
    have hne : π.symm j≠π.symm i := fun heq => hj (π.symm.injective heq)
    simpa using he (π.symm j) hne

end SitePermutations

end WernerNPT.Tabia
