import WernerNPT.TabiaFactoredCompression
import WernerNPT.TabiaKroneckerCompression

open Matrix
open scoped Kronecker

namespace WernerNPT.Tabia

/-- Abstract the size of the word space when transporting the
occupation compression along the physical site partition. -/
theorem diagram_occupation_compression_product
    {ι χ G m X Y A B : Type*}
    [Fintype ι] [Fintype χ] [Fintype G] [DecidableEq ι] [DecidableEq χ] [DecidableEq G]
    [Fintype X] [Fintype Y]
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G) (index : m → G → χ → ℕ)
    (e : X × Y ≃ (ι → χ)) (g : A × B → m)
    (Ca : Matrix X A ℕ) (Cb : Matrix Y B ℕ)
    (Da : Matrix X X ℕ) (Db : Matrix Y Y ℕ)
    (hC : (diagramOccupationColumns (groupedWordOccupation label)).submatrix e (index ∘ g) =
      Ca ⊗ₖ Cb)
    (hD : (diagramWordMatrix S π).submatrix e e = Da ⊗ₖ Db) :
    (diagramOccupationCompression S π label index).submatrix g g =
      (Caᵀ * Da * Ca) ⊗ₖ (Cbᵀ * Db * Cb) := by
  rw [diagramOccupationCompression,Matrix.submatrix_submatrix]
  exact kronecker_compression_of_submatrix e (index ∘ g)
    (diagramOccupationColumns (groupedWordOccupation label)) (diagramWordMatrix S π)
    Ca Cb Da Db hC hD

theorem submatrix_kronecker_entry {W A B : Type*} (D : Matrix W W ℕ)
    (e : A × B → W) (L : Matrix A A ℕ) (R : Matrix B B ℕ)
    (h : D.submatrix e e=L ⊗ₖ R) (r t : A × B) :
    D (e r) (e t) = L r.1 t.1 * R r.2 t.2 := by
  calc
    _ = (D.submatrix e e) r t := (Matrix.submatrix_apply _ _ _ _ _).symm
    _ = (L ⊗ₖ R) r t := congrArg (fun M : Matrix (A × B) (A × B) ℕ => M r t) h
    _ = _ := Matrix.kroneckerMap_apply _ _ _ _ _

end WernerNPT.Tabia
