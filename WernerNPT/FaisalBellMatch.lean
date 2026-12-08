import WernerNPT.FaisalBellBasis
import WernerNPT.WernerSeparableCompose

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

/-- The columns of one party's CNOT followed by its target-bit test. -/
def faisalMatchColumn (m : Bool) : Matrix (Bool × Bool) Bool ℂ :=
  Matrix.of fun p j => if p.1=j ∧ Bool.xor p.1 p.2=m then 1 else 0

/-- The physical two-copy matching step with both accepted outcomes. -/
noncomputable def faisalMatchOp
    (R : Matrix ((Bool × Bool) × (Bool × Bool)) ((Bool × Bool) × (Bool × Bool)) ℂ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  wernerSeparableCompress R faisalMatchColumn faisalMatchColumn

private def bellPairAmplitude (a b : FaisalBellIndex) :
    ((Bool × Bool) × (Bool × Bool)) → ℂ :=
  fun p => faisalBellVector a (p.1.1,p.2.1) * faisalBellVector b (p.1.2,p.2.2)

private theorem bell_projector_tensor (a b : FaisalBellIndex) :
    wernerBipartiteTensor (faisalBellProjector a) (faisalBellProjector b) =
      (1/4 : ℝ) • Matrix.vecMulVec (bellPairAmplitude a b) (star (bellPairAmplitude a b)) := by
  ext i j
  change faisalBellProjector a (i.1.1,i.2.1) (j.1.1,j.2.1) *
    faisalBellProjector b (i.1.2,i.2.2) (j.1.2,j.2.2) = _
  simp [faisalBellProjector,faisalBellDyad,bellPairAmplitude,Matrix.smul_apply,
    Matrix.vecMulVec_apply,Complex.real_smul,star_mul]
  ring

private theorem faisal_match_amplitude (a b : FaisalBellIndex) (m : Bool) :
    (wernerLocalProduct (faisalMatchColumn m) (faisalMatchColumn m))ᴴ *ᵥ
        bellPairAmplitude a b =
      ((if a.1=b.1 then if b.2 && m then -1 else 1 else 0 : ℤ) : ℂ) •
        faisalBellVector (a.1,Bool.xor a.2 b.2) := by
  funext r
  have hp :
      ((wernerLocalProduct (faisalMatchColumn m) (faisalMatchColumn m))ᴴ *ᵥ
        bellPairAmplitude a b) r =
      faisalBellVector a r * faisalBellVector b (Bool.xor r.1 m,Bool.xor r.2 m) := by
    rcases r with ⟨i,j⟩
    cases i <;> cases j <;> cases m <;>
      simp [wernerLocalProduct,faisalMatchColumn,bellPairAmplitude,Matrix.conjTranspose_apply,
        Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,apply_ite (starRingEnd ℂ)]
  rw [hp]
  change ((bellInteger a r : ℂ)*(bellInteger b (Bool.xor r.1 m,Bool.xor r.2 m) : ℂ)) =
    ((if a.1=b.1 then if b.2 && m then -1 else 1 else 0 : ℤ) : ℂ) *
      (bellInteger (a.1,Bool.xor a.2 b.2) r : ℂ)
  exact_mod_cast (faisal_bell_matching_outcome a b r m)

/-- Matching CNOT outcomes on two Bell projectors retain exactly
the label predicted by the integer amplitude calculation. -/
theorem faisal_match_bell_projectors (a b : FaisalBellIndex) :
    faisalMatchOp (wernerBipartiteTensor (faisalBellProjector a) (faisalBellProjector b)) =
      if a.1=b.1 then faisalBellProjector (a.1,Bool.xor a.2 b.2) else 0 := by
  unfold faisalMatchOp wernerSeparableCompress
  rw [bell_projector_tensor]
  simp only [Matrix.mul_smul,Matrix.smul_mul,werner_filter_dyad,faisal_match_amplitude]
  by_cases h : a.1=b.1
  · simp only [h, ite_true]
    ext i j
    simp [faisalBellProjector,faisalBellDyad,Matrix.smul_apply,Matrix.sum_apply,
      Matrix.vecMulVec_apply,Complex.real_smul,smul_eq_mul,Fintype.sum_bool,apply_ite (starRingEnd ℂ)]
    cases b.2 <;> simp <;> ring
  · simp [h,Matrix.vecMulVec_zero]

/-- The physical matching step expands as a sum of Bell projectors
weighted by the accepted label pairs. -/
theorem faisal_match_bell_mix (w : FaisalBellIndex → ℝ) :
    faisalMatchOp (wernerBipartiteTensor (faisalBellMix w) (faisalBellMix w)) =
      ∑ a, ∑ b, (w a*w b) •
        (if a.1=b.1 then faisalBellProjector (a.1,Bool.xor a.2 b.2) else 0) := by
  have he :
      wernerBipartiteTensor (faisalBellMix w) (faisalBellMix w) =
        ∑ a, ∑ b, (w a*w b) •
          wernerBipartiteTensor (faisalBellProjector a) (faisalBellProjector b) := by
    ext i j
    simp only [faisalBellMix,wernerBipartiteTensor,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
      Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he]
  unfold faisalMatchOp
  simp_rw [werner_separable_compress_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [show (w a*w b) • wernerBipartiteTensor (faisalBellProjector a) (faisalBellProjector b) =
    ((w a*w b : ℝ) : ℂ) • wernerBipartiteTensor (faisalBellProjector a) (faisalBellProjector b) from rfl]
  rw [werner_separable_compress_smul]
  exact congrArg (fun M : Matrix FaisalBellIndex FaisalBellIndex ℂ => ((w a*w b : ℝ) : ℂ) • M)
    (faisal_match_bell_projectors a b)

end WernerNPT
