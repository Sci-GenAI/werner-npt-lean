import WernerNPT.TabiaFactoredDiagram

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ G m R : Type*} [Fintype ι] [Fintype χ] [Fintype G] [Fintype m]
  [DecidableEq ι] [DecidableEq χ] [DecidableEq G] [CommRing R]

/-- Extend occupation coefficients to all occupation profiles.
Profiles outside the chosen row set contribute zero. -/
def diagramOccupationMoment (index : m → G → χ → ℕ) (v : m → R)
    (h : G → χ → ℕ) : R :=
  ∑ i : m, if index i=h then v i else 0

/-- The physical word matrix pulled back to a finite set of
occupation labels by the unnormalized indicator columns. -/
def diagramOccupationCompression
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G) (index : m → G → χ → ℕ) :
    Matrix m m ℕ :=
  let C := diagramOccupationColumns (groupedWordOccupation label)
  ((Cᵀ * diagramWordMatrix S π)*C : Matrix (G → χ → ℕ) (G → χ → ℕ) ℕ).submatrix
    index index

/-- A physical occupation entry may be evaluated by the factorial
formula without expanding its uncompressed word matrix. -/
theorem diagram_occupation_compression_factorial
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G)
    (index : m → G → χ → ℕ) (i j : m) :
    diagramOccupationCompression S π label index i j =
      diagramOccupationFactorialEntry S π label (index i) (index j) :=
  diagram_grouped_occupation_entry S π label (index i) (index j)

/-- The scalar bilinear entry evaluated on that finite matrix. -/
def diagramOccupationBilinear
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G)
    (index : m → G → χ → ℕ) (u v : m → R) : R :=
  ∑ i : m, ∑ j : m, u i * (diagramOccupationCompression S π label index i j : R) * v j

/-- The equivalent moment in the edge-color representation. -/
def diagramColoringMoment
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G)
    (index : m → G → χ → ℕ) (u v : m → R) : R :=
  ∑ c : ι → χ, let p := diagramSwapSites S (c,c ∘ π)
    diagramOccupationMoment index u (groupedWordOccupation label p.1) *
      diagramOccupationMoment index v (groupedWordOccupation label p.2)

/-- One compressed entry is a bilinear moment over all edge
colorings. This uses the same unnormalized occupation columns on
both sides and permits arbitrary signed test columns. -/
theorem diagram_occupation_bilinear_eq_moment
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G)
    (index : m → G → χ → ℕ) (u v : m → R) :
    diagramOccupationBilinear S π label index u v =
      diagramColoringMoment S π label index u v := by
  unfold diagramOccupationBilinear diagramColoringMoment
  classical
  let p (c : ι → χ) := diagramSwapSites S (c,c ∘ π)
  let f (i j : m) (c : ι → χ) :=
    (if index i=groupedWordOccupation label (p c).1 then u i else 0) *
      (if index j=groupedWordOccupation label (p c).2 then v j else 0)
  calc
    _ = ∑ i : m, ∑ j : m, ∑ c : ι → χ, f i j c := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [diagramOccupationCompression,Matrix.submatrix_apply,diagram_occupation_matrix_entry,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hi : index i=groupedWordOccupation label (p c).1 <;>
        by_cases hj : index j=groupedWordOccupation label (p c).2 <;>
        simp [f,p,hi,hj,eq_comm]
    _ = ∑ c : ι → χ, ∑ i : m, ∑ j : m, f i j c := by
      calc
        _ = ∑ i : m, ∑ c : ι → χ, ∑ j : m, f i j c := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      unfold diagramOccupationMoment
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

end WernerNPT.Tabia
