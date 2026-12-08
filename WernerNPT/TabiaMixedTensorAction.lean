import WernerNPT.TabiaInfinitesimalCovariance
import WernerNPT.TabiaDiagramCounts
import Mathlib.LinearAlgebra.Matrix.Reindex

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

section

variable {A B χ R : Type*} [Fintype A] [Fintype B] [Fintype χ]
  [DecidableEq A] [DecidableEq B] [DecidableEq χ] [CommRing R]

private abbrev splitWords := Equiv.sumArrowEquivProdArrow A B χ

def diagramLeftSites : Finset (A ⊕ B) :=
  Finset.univ.filter (fun x => Sum.isLeft x = true)

/-- Splitting the sites into two groups rewrites the sum of all
one-site generators as the sum of two tensor-factor generators. -/
theorem diagram_one_body_split (E : Matrix χ χ R) :
    Matrix.reindex (splitWords (A := A) (B := B) (χ := χ)) splitWords
        (diagramOneBodySum (ι := A ⊕ B) E) =
      (diagramOneBodySum (ι := A) E ⊗ₖ (1 : Matrix (B → χ) (B → χ) R)) +
        ((1 : Matrix (A → χ) (A → χ) R) ⊗ₖ diagramOneBodySum (ι := B) E) := by
  classical
  ext x y
  have left (i : A) :
      (∀ k : A ⊕ B, k≠Sum.inl i →
        (splitWords (A := A) (B := B) (χ := χ)).symm x k=splitWords.symm y k) ↔
      (∀ k : A, k≠i → x.1 k=y.1 k) ∧ x.2=y.2 := by
    constructor
    · intro h
      exact ⟨fun k hk => h (Sum.inl k) (fun he => hk (Sum.inl.inj he)),
        funext fun k => h (Sum.inr k) (by simp)⟩
    · rintro ⟨h,hB⟩ (k | k) hk
      · exact h k (fun he => hk (congrArg Sum.inl he))
      · exact congrFun hB k
  have right (i : B) :
      (∀ k : A ⊕ B, k≠Sum.inr i →
        (splitWords (A := A) (B := B) (χ := χ)).symm x k=splitWords.symm y k) ↔
      x.1=y.1 ∧ (∀ k : B, k≠i → x.2 k=y.2 k) := by
    constructor
    · intro h
      exact ⟨funext fun k => h (Sum.inl k) (by simp),
        fun k hk => h (Sum.inr k) (fun he => hk (Sum.inr.inj he))⟩
    · rintro ⟨hA,h⟩ (k | k) hk
      · exact congrFun hA k
      · exact h k (fun he => hk (congrArg Sum.inr he))
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,diagramOneBodySum,Matrix.add_apply,
    Matrix.kronecker_apply,Matrix.kroneckerMap_apply,Matrix.of_apply,Matrix.one_apply,
    Fintype.sum_sum_type,left,right]
  change (∑ i : A, if (∀ k, k≠i → x.1 k=y.1 k) ∧ x.2=y.2
      then E (x.1 i) (y.1 i) else 0) +
    (∑ i : B, if x.1=y.1 ∧ (∀ k, k≠i → x.2 k=y.2 k)
      then E (x.2 i) (y.2 i) else 0) = _
  by_cases hA : x.1=y.1 <;> by_cases hB : x.2=y.2 <;> simp [hA,hB]

/-- On the split two-factor basis, exchanging word endpoints in
the first group is ordinary matrix partial transpose. -/
theorem diagram_word_matrix_split_transpose (π : Equiv.Perm (A ⊕ B)) :
    Matrix.reindex (splitWords (A := A) (B := B) (χ := χ)) splitWords
        ((diagramWordMatrix diagramLeftSites π).map (Nat.castRingHom R)) =
      diagramFirstTranspose (Matrix.reindex splitWords splitWords
        (diagramSitePermutation π)) := by
  classical
  ext x y
  have hswap :
      diagramSwapSites diagramLeftSites
        (splitWords.symm x,splitWords.symm y) =
      (splitWords.symm (y.1,x.2),splitWords.symm (x.1,y.2)) := by
    apply Prod.ext <;> funext i <;> cases i <;> simp [diagramSwapSites,diagramLeftSites] <;> rfl
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.map_apply,diagramWordMatrix,
    Matrix.of_apply,hswap,diagramFirstTranspose,diagramSitePermutation]
  split <;> simp

/-- The physical, partially transposed permutation diagram commutes
with the dual action on its transposed sites and the ordinary action
on all remaining sites. -/
theorem diagram_word_matrix_mixed_commutes
    (π : Equiv.Perm (A ⊕ B)) (E : Matrix χ χ R) :
    let L := diagramOneBodySum (ι := A) E
    let K := diagramOneBodySum (ι := B) E
    let T := ((1 : Matrix (A → χ) (A → χ) R) ⊗ₖ K) -
      (Lᵀ ⊗ₖ (1 : Matrix (B → χ) (B → χ) R))
    let X := Matrix.reindex (splitWords (A := A) (B := B) (χ := χ)) splitWords
      ((diagramWordMatrix diagramLeftSites π).map (Nat.castRingHom R))
    T*X=X*T := by
  classical
  dsimp only
  rw [diagram_word_matrix_split_transpose]
  apply diagram_first_transpose_commutes_infinitesimal
  rw [← diagram_one_body_split E]
  simp only [Matrix.reindex_apply,Matrix.submatrix_mul_equiv,diagram_permutation_commutes_one_body]

end

end WernerNPT.Tabia
