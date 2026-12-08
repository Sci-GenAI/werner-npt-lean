import WernerNPT.FaisalTensorSandwich
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT

variable {ι η α β : Type*}
variable [Fintype ι] [Fintype η] [Fintype α] [Fintype β]

/-- An input matrix element of a finite-dimensional operator. -/
noncomputable def faisalPairing (M : Matrix ι ι ℂ) (x y : ι → ℂ) : ℂ :=
  dotProduct (star y) (M *ᵥ x)

/-- Pull a rank-one output effect back through a Choi matrix. -/
noncomputable def faisalRankOneEffect [DecidableEq ι]
    (J : Matrix (ι × η) (ι × η) ℂ) (a : η → ℂ) : Matrix ι ι ℂ :=
  ((faisalColumns a)ᴴ * J.submatrix Prod.swap Prod.swap * faisalColumns a).transpose

theorem faisal_rank_one_effect_apply [DecidableEq ι]
    (J : Matrix (ι × η) (ι × η) ℂ) (a : η → ℂ) (i j : ι) :
    faisalRankOneEffect J a i j =
      ∑ r, ∑ s, star (a r) * (J (j,r) (i,s) * a s) := by
  exact faisal_column_entry (J.submatrix Prod.swap Prod.swap) a a j i

/-- The expectation of a Choi output on a rank-one effect is the
matrix element of the pulled-back effect on the input. -/
theorem faisal_rank_one_choi_pairing [DecidableEq ι] [DecidableEq η]
    (J : Matrix (ι × η) (ι × η) ℂ) (x y : ι → ℂ) (a : η → ℂ) :
    faisalPairing ((faisalColumns (star x))ᴴ * J * faisalColumns (star y)) a a =
      faisalPairing (faisalRankOneEffect J a) x y := by
  let f (r s : η) (i j : ι) := star (a r) * a s * x i * star (y j) * J (i,r) (j,s)
  calc
    _ = ∑ r, ∑ s, ∑ i, ∑ j, f r s i j := by
      change faisalPairing (faisalCompression J (faisalColumns (star x)) (faisalColumns (star y))) a a = _
      simp only [faisalPairing, Matrix.mulVec, dotProduct, Pi.star_apply,
        faisal_column_entry, star_star, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring
    _ = ∑ j, ∑ i, ∑ r, ∑ s, f r s i j := by
      calc
        _ = ∑ r, ∑ s, ∑ j, ∑ i, f r s i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ j, ∑ s, ∑ i, f r s i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ r, ∑ s, ∑ i, f r s i j := Finset.sum_comm
        _ = ∑ j, ∑ r, ∑ i, ∑ s, f r s i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [faisalPairing, Matrix.mulVec, dotProduct, Pi.star_apply,
        faisal_rank_one_effect_apply, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      dsimp [f]
      ring

/-- Finite product test vectors in the paired coordinate system. -/
def faisalProductVector (a : η → ℂ) (b : β → ℂ) : η × β → ℂ :=
  fun p => a p.1 * b p.2

/-- The Choi matrix of a product map with input and output indices
grouped by register. -/
def faisalProductChoi (J : Matrix (ι × η) (ι × η) ℂ)
    (K : Matrix (α × β) (α × β) ℂ) :
    Matrix ((ι × α) × (η × β)) ((ι × α) × (η × β)) ℂ :=
  Matrix.of fun p q => J (p.1.1,p.2.1) (q.1.1,q.2.1) *
    K (p.1.2,p.2.2) (q.1.2,q.2.2)

/-- Product rank-one effects pull back separately through the two
local Choi matrices. -/
theorem faisal_product_choi_rank_one_effect [DecidableEq ι] [DecidableEq α]
    (J : Matrix (ι × η) (ι × η) ℂ) (K : Matrix (α × β) (α × β) ℂ)
    (a : η → ℂ) (b : β → ℂ) :
    faisalRankOneEffect (faisalProductChoi J K) (faisalProductVector a b) =
      (faisalRankOneEffect J a) ⊗ₖ (faisalRankOneEffect K b) := by
  ext i j
  change faisalRankOneEffect (faisalProductChoi J K) (faisalProductVector a b) i j =
    faisalRankOneEffect J a i.1 j.1 * faisalRankOneEffect K b i.2 j.2
  simp only [faisal_rank_one_effect_apply, faisalProductChoi,
    faisalProductVector, Matrix.of_apply, Fintype.sum_prod_type, star_mul]
  let f (r s : η) := star (a r) * (J (j.1,r) (i.1,s) * a s)
  let g (r s : β) := star (b r) * (K (j.2,r) (i.2,s) * b s)
  calc
    _ = ∑ r, ∑ u, ∑ s, ∑ v, f r s * g u v := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro v _
      dsimp [f,g]
      ring
    _ = ∑ r, ∑ s, ∑ u, ∑ v, f r s * g u v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (∑ r, ∑ s, f r s) * (∑ u, ∑ v, g u v) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    _ = _ := rfl

/-- Positive Choi matrices pull back positive rank-one effects. -/
theorem faisal_rank_one_effect_psd [DecidableEq ι]
    {J : Matrix (ι × η) (ι × η) ℂ} (hJ : J.PosSemidef) (a : η → ℂ) :
    (faisalRankOneEffect J a).PosSemidef :=
  ((hJ.submatrix Prod.swap).conjTranspose_mul_mul_same (faisalColumns a)).transpose

/-- A nonzero rank-one output test pulls a strictly positive
Choi matrix back to a positive definite input effect. -/
theorem faisal_rank_one_effect_posDef [DecidableEq ι]
    {J : Matrix (ι × η) (ι × η) ℂ} (hJ : J.PosDef) (a : η → ℂ)
    (ha : a ≠ 0) : (faisalRankOneEffect J a).PosDef := by
  classical
  have hswap : Function.Injective (Prod.swap : η × ι → ι × η) :=
    (Equiv.prodComm η ι).injective
  have ha' : ∃ r, a r ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨r,hr⟩ := ha'
  have hcol : Function.Injective (faisalColumns a : Matrix (η × ι) ι ℂ).mulVec := by
    intro x y h
    funext i
    have he := congrFun h (r,i)
    simp only [Matrix.mulVec, dotProduct, faisalColumns, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
    exact mul_left_cancel₀ hr he
  exact ((hJ.submatrix hswap).conjTranspose_mul_mul_same hcol).transpose

/-- The grouped coordinates of a positive tensor Choi matrix remain positive. -/
theorem faisal_grouped_tensor_psd {κ : Type*} [Fintype κ] [DecidableEq κ]
    {J : Matrix (ι × η) (ι × η) ℂ} (hJ : J.PosSemidef) :
    (faisalGroupedTensor (κ := κ) J).PosSemidef :=
  (faisal_tensor_psd J hJ (Finset.univ : Finset κ)).submatrix faisalWordEquiv

/-- A strictly positive identity contribution survives tensor powers
and the regrouping of the input and output coordinates. -/
theorem faisal_grouped_tensor_posDef {κ : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq ι] [DecidableEq η]
    {J : Matrix (ι × η) (ι × η) ℂ} (s : ℝ) (hs : 0 < s)
    (hJ : (J - s • (1 : Matrix (ι × η) (ι × η) ℂ)).PosSemidef) :
    (faisalGroupedTensor (κ := κ) J).PosDef := by
  classical
  let D := s • (1 : Matrix (ι × η) (ι × η) ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.one.smul hs.le
  have hplus : (J + D).PosSemidef := by
    convert (hJ.add hD).add hD using 1
    abel
  have hcmp := (faisal_tensor_sandwich J D hplus hJ (Finset.univ : Finset κ)).2
  have h := hcmp.submatrix (faisalWordEquiv (ι := ι) (η := η) (κ := κ))
  change (faisalGroupedTensor (κ := κ) J - faisalGroupedTensor (κ := κ) D).PosSemidef at h
  have hdiag : faisalGroupedTensor (κ := κ) D =
      s^Fintype.card κ • (1 : Matrix ((κ → ι) × (κ → η)) ((κ → ι) × (κ → η)) ℂ) := by
    ext p q
    by_cases he : p=q
    · subst q
      simp [faisalGroupedTensor, faisalTensor, D, Matrix.one_apply, Complex.real_smul]
    · have hex : ∃ i : κ, (p.1 i,p.2 i) ≠ (q.1 i,q.2 i) := by
        by_contra! hh
        exact he (Prod.ext (funext fun i => congrArg Prod.fst (hh i))
          (funext fun i => congrArg Prod.snd (hh i)))
      obtain ⟨i, hi⟩ := hex
      change (∏ j, D (p.1 j,p.2 j) (q.1 j,q.2 j)) = _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [D, hi])]
      simp [he]
  rw [hdiag] at h
  have hp : (s^Fintype.card κ •
      (1 : Matrix ((κ → ι) × (κ → η)) ((κ → ι) × (κ → η)) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (pow_pos hs _)
  convert hp.add_posSemidef h using 1
  abel

/-- Reindex a pulled-back output effect together with the input and
output bases of its Choi matrix. -/
theorem faisal_rank_one_effect_reindex [DecidableEq ι] [DecidableEq α]
    (J : Matrix (ι × η) (ι × η) ℂ) (a : η → ℂ) (e : α ≃ ι) (f : β ≃ η) :
    (faisalRankOneEffect J a).submatrix e e =
      faisalRankOneEffect (J.submatrix (e.prodCongr f) (e.prodCongr f)) (a ∘ f) := by
  ext i j
  simp only [Matrix.submatrix_apply, faisal_rank_one_effect_apply,
    Function.comp_apply, Equiv.prodCongr_apply]
  apply Fintype.sum_equiv f.symm
  intro r
  apply Fintype.sum_equiv f.symm
  intro s
  simp [Prod.map, Equiv.apply_symm_apply]

/-- A finite basis relabeling preserves matrix elements. -/
theorem faisal_pairing_reindex (M : Matrix ι ι ℂ) (x y : ι → ℂ) (e : α ≃ ι) :
    faisalPairing (M.submatrix e e) (x ∘ e) (y ∘ e) = faisalPairing M x y := by
  simp only [faisalPairing, Matrix.mulVec, dotProduct, Pi.star_apply,
    Function.comp_apply, Matrix.submatrix_apply]
  apply Fintype.sum_equiv e
  intro i
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end WernerNPT
