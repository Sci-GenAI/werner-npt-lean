import WernerNPT.TabiaFactoredCompression

open scoped BigOperators

namespace WernerNPT.Tabia

variable {m G χ R : Type*} [Fintype m] [Fintype G] [Fintype χ]
  [DecidableEq m] [DecidableEq G] [DecidableEq χ] [CommRing R]

/-- Read a column of the certificate stored as occupation and
coefficient pairs. Repeated occupation labels add. -/
def occupationSparseColumn (r : List (m × R)) (i : m) : R :=
  (r.map fun p => if p.1=i then p.2 else 0).sum

/-- Evaluating at a profile only visits the listed occupations.
No enumeration of the ambient occupation index is needed. -/
def occupationSparseMoment (index : m → G → χ → ℕ) (r : List (m × R))
    (h : G → χ → ℕ) : R :=
  (r.map fun p => if index p.1=h then p.2 else 0).sum

theorem diagram_occupation_moment_of_sparse (index : m → G → χ → ℕ)
    (r : List (m × R)) (h : G → χ → ℕ) :
    diagramOccupationMoment index (occupationSparseColumn r) h =
      occupationSparseMoment index r h := by
  classical
  induction r with
  | nil => simp [diagramOccupationMoment,occupationSparseColumn,occupationSparseMoment]
  | cons a tail ih =>
    unfold diagramOccupationMoment at *
    change (∑ i : m, if index i=h then
      (if a.1=i then a.2 else 0)+occupationSparseColumn tail i else 0) =
      (if index a.1=h then a.2 else 0)+occupationSparseMoment index tail h
    have hs (i : m) :
        (if index i=h then (if a.1=i then a.2 else 0)+occupationSparseColumn tail i else 0) =
          (if i=a.1 then (if index a.1=h then a.2 else 0) else 0) +
            (if index i=h then occupationSparseColumn tail i else 0) := by
      by_cases ha : i=a.1
      · subst i
        by_cases hh : index a.1=h <;> simp [hh]
      · by_cases hh : index i=h <;> simp [ha, Ne.symm ha, hh]
    simp_rw [hs,Finset.sum_add_distrib,ih]
    simp

/-- Each sparse bilinear test is exactly the factorized contraction
using its two short lookup lists. -/
theorem diagram_sparse_contraction_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (π : Equiv.Perm ι) (label : ι → G) (index : m → G → χ → ℕ) (u v : List (m × R)) :
    diagramOccupationBilinear S π label index (occupationSparseColumn u) (occupationSparseColumn v) =
      diagramFactorizedMoment S π label (occupationSparseMoment index u) (occupationSparseMoment index v) := by
  rw [diagram_occupation_bilinear_eq_moment]
  unfold diagramColoringMoment
  simp_rw [diagram_occupation_moment_of_sparse]
  exact diagram_factored_bilinear S π label
    (occupationSparseMoment index u) (occupationSparseMoment index v)

end WernerNPT.Tabia
