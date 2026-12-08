import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped Kronecker

namespace WernerNPT.Tabia

/-- Compression by product columns preserves a Kronecker
factorization under the indicated change of word coordinates. -/
theorem kronecker_compression_of_submatrix {W P X Y A B : Type*}
    [Fintype W] [Fintype X] [Fintype Y]
    (e : X × Y ≃ W) (g : A × B → P)
    (C : Matrix W P ℕ) (D : Matrix W W ℕ)
    (Ca : Matrix X A ℕ) (Cb : Matrix Y B ℕ)
    (Da : Matrix X X ℕ) (Db : Matrix Y Y ℕ)
    (hC : C.submatrix e g=Ca ⊗ₖ Cb)
    (hD : D.submatrix e e=Da ⊗ₖ Db) :
    (Cᵀ*D*C).submatrix g g = (Caᵀ*Da*Ca) ⊗ₖ (Cbᵀ*Db*Cb) := by
  have hCt : Cᵀ.submatrix g e=Caᵀ ⊗ₖ Cbᵀ := congrArg Matrix.transpose hC
  rw [← Matrix.submatrix_mul_equiv (Cᵀ*D) C g e g,
      ← Matrix.submatrix_mul_equiv Cᵀ D g e e,hCt,hD,hC,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]

end WernerNPT.Tabia
