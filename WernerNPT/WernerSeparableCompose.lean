import WernerNPT.WernerLocalRankTwo

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT

/-- A finite separable operation, specified by pairs of local
compression matrices. No normalization is imposed on the output. -/
noncomputable def wernerSeparableCompress {α β γ δ ζ : Type*}
    [Fintype α] [Fintype β] [Fintype ζ]
    (M : Matrix (α × β) (α × β) ℂ) (A : ζ → Matrix α γ ℂ) (B : ζ → Matrix β δ ℂ) :
    Matrix (γ × δ) (γ × δ) ℂ :=
  ∑ i, (wernerLocalProduct (A i) (B i))ᴴ * M * wernerLocalProduct (A i) (B i)

/-- Composition of independent local Kraus factors multiplies the two
factors separately and takes the product of the two branch sets. -/
theorem werner_separable_compress_comp {α β γ δ ε θ ζ η : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ζ] [Fintype η]
    (M : Matrix (α × β) (α × β) ℂ)
    (A : ζ → Matrix α γ ℂ) (B : ζ → Matrix β δ ℂ)
    (C : η → Matrix γ ε ℂ) (D : η → Matrix δ θ ℂ) :
    wernerSeparableCompress (wernerSeparableCompress M A B) C D =
      wernerSeparableCompress M (fun p : η × ζ => A p.2*C p.1) (fun p => B p.2*D p.1) := by
  simp only [wernerSeparableCompress, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type,
    ← werner_local_product_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private def wernerRegroup {α β γ δ : Type*} : ((α × γ) × (β × δ)) ≃ ((α × β) × (γ × δ)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor two bipartite states and collect Alice's registers together. -/
def wernerBipartiteTensor {α β γ δ : Type*}
    (M : Matrix (α × β) (α × β) ℂ) (N : Matrix (γ × δ) (γ × δ) ℂ) :
    Matrix ((α × γ) × (β × δ)) ((α × γ) × (β × δ)) ℂ :=
  (M⊗ₖN).submatrix wernerRegroup wernerRegroup

private theorem werner_bipartite_tensor_filter {α β γ δ ε θ ι κ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : Matrix (α × β) (α × β) ℂ) (N : Matrix (γ × δ) (γ × δ) ℂ)
    (A : Matrix α ε ℂ) (B : Matrix β θ ℂ) (C : Matrix γ ι ℂ) (D : Matrix δ κ ℂ) :
    (wernerLocalProduct (A⊗ₖC) (B⊗ₖD))ᴴ * wernerBipartiteTensor M N *
        wernerLocalProduct (A⊗ₖC) (B⊗ₖD) =
      wernerBipartiteTensor ((wernerLocalProduct A B)ᴴ*M*wernerLocalProduct A B)
        ((wernerLocalProduct C D)ᴴ*N*wernerLocalProduct C D) := by
  have hcol : wernerLocalProduct (A⊗ₖC) (B⊗ₖD) =
      ((wernerLocalProduct A B)⊗ₖ(wernerLocalProduct C D)).submatrix
        wernerRegroup wernerRegroup := by
    ext i j
    change (A i.1.1 j.1.1*C i.1.2 j.1.2)*(B i.2.1 j.2.1*D i.2.2 j.2.2) =
      (A i.1.1 j.1.1*B i.2.1 j.2.1)*(C i.1.2 j.1.2*D i.2.2 j.2.2)
    ring
  simp only [hcol, wernerBipartiteTensor, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- Running two separable operations on independent states gives a
separable operation on the grouped tensor, branch by branch. -/
theorem werner_separable_compress_tensor {α β γ δ ε θ ι κ ζ η : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ζ] [Fintype η]
    (M : Matrix (α × β) (α × β) ℂ) (N : Matrix (γ × δ) (γ × δ) ℂ)
    (A : ζ → Matrix α ε ℂ) (B : ζ → Matrix β θ ℂ)
    (C : η → Matrix γ ι ℂ) (D : η → Matrix δ κ ℂ) :
    wernerBipartiteTensor (wernerSeparableCompress M A B) (wernerSeparableCompress N C D) =
      wernerSeparableCompress (wernerBipartiteTensor M N)
        (fun p : ζ × η => A p.1⊗ₖC p.2) (fun p => B p.1⊗ₖD p.2) := by
  unfold wernerSeparableCompress
  rw [Fintype.sum_prod_type]
  simp_rw [werner_bipartite_tensor_filter]
  ext i j
  simp only [wernerBipartiteTensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem werner_local_product_conjTranspose {α β γ δ : Type*}
    (A : Matrix α γ ℂ) (B : Matrix β δ ℂ) :
    (wernerLocalProduct A B)ᴴ = wernerLocalProduct Aᴴ Bᴴ := by
  ext i j
  simp [wernerLocalProduct, Matrix.conjTranspose_apply, star_mul, mul_comm]

theorem werner_local_product_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    wernerLocalProduct (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  change (1 : Matrix α α ℂ)⊗ₖ(1 : Matrix β β ℂ) = 1
  simp

theorem werner_filter_dyad {α γ : Type*} [Fintype α]
    (P : Matrix α γ ℂ) (x y : α → ℂ) :
    Pᴴ*Matrix.vecMulVec x (star y)*P =
      Matrix.vecMulVec (Pᴴ*ᵥ x) (star (Pᴴ*ᵥ y)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

theorem werner_separable_compress_sum {α β γ δ ζ η : Type*}
    [Fintype α] [Fintype β] [Fintype ζ] [Fintype η]
    (R : η → Matrix (α × β) (α × β) ℂ)
    (A : ζ → Matrix α γ ℂ) (B : ζ → Matrix β δ ℂ) :
    wernerSeparableCompress (∑ i, R i) A B = ∑ i, wernerSeparableCompress (R i) A B := by
  simp only [wernerSeparableCompress, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem werner_separable_compress_smul {α β γ δ ζ : Type*}
    [Fintype α] [Fintype β] [Fintype ζ]
    (R : Matrix (α × β) (α × β) ℂ) (c : ℂ)
    (A : ζ → Matrix α γ ℂ) (B : ζ → Matrix β δ ℂ) :
    wernerSeparableCompress (c • R) A B = c • wernerSeparableCompress R A B := by
  simp only [wernerSeparableCompress, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

open scoped ComplexOrder in
theorem werner_separable_compress_psd {α β γ δ ζ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ζ]
    {R : Matrix (α × β) (α × β) ℂ} (hR : R.PosSemidef)
    (A : ζ → Matrix α γ ℂ) (B : ζ → Matrix β δ ℂ) :
    (wernerSeparableCompress R A B).PosSemidef := by
  unfold wernerSeparableCompress
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => hR.conjTranspose_mul_mul_same
    (wernerLocalProduct (A i) (B i)))

end WernerNPT
