import WernerNPT.FaisalBellPauli

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

/-- The Clifford that fixes the standard Bell vector and cycles the
other three Bell labels under bilateral conjugation. -/
noncomputable def faisalClifford : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => (1/2 : ℝ) •
    ((cliffordRe i j : ℂ) + (cliffordIm i j : ℂ)*Complex.I)

private noncomputable def cliffordBob : Matrix Bool Bool ℂ :=
  faisalClifford.map (starRingEnd ℂ)

private def cliffordPhase (a : FaisalBellIndex) : ℂ :=
  if a.1 then if a.2 then Complex.I else -Complex.I else 1

private theorem faisal_clifford_action (a : FaisalBellIndex) :
    wernerLocalProduct faisalClifford cliffordBob *ᵥ faisalBellVector a =
      cliffordPhase a • faisalBellVector (faisalCliffordBellLabel a) := by
  funext r
  rcases a with ⟨a,b⟩
  rcases r with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    apply Complex.ext <;>
    norm_num [faisalClifford,cliffordBob,cliffordPhase,cliffordRe,cliffordIm,
      faisalCliffordBellLabel,faisalBellVector,bellInteger,wernerLocalProduct,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,
      Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.star_def]

private noncomputable def cliffordProduct : Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  wernerLocalProduct faisalCliffordᴴ cliffordBobᴴ

private noncomputable def cliffordOnce (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  cliffordProductᴴ*R*cliffordProduct

private theorem faisal_clifford_projector (a : FaisalBellIndex) :
    cliffordOnce (faisalBellProjector a)=faisalBellProjector (faisalCliffordBellLabel a) := by
  unfold cliffordOnce faisalBellProjector faisalBellDyad
  rw [Matrix.mul_smul, Matrix.smul_mul, werner_filter_dyad]
  simp only [cliffordProduct, werner_local_product_conjTranspose,
    Matrix.conjTranspose_conjTranspose, faisal_clifford_action]
  have hI (z : ℂ) : Complex.I*(Complex.I*z) = -z := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  ext i j
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [cliffordPhase,Matrix.smul_apply,Matrix.vecMulVec_apply,
      Pi.star_apply,Complex.real_smul,smul_eq_mul,hI]

/-- The sum of the three Clifford powers, implemented as local branches. -/
noncomputable def faisalCycleAverage (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  wernerSeparableCompress R (fun k : Fin 3 => (faisalCliffordᴴ)^k.1)
    (fun k : Fin 3 => (cliffordBobᴴ)^k.1)

private theorem faisal_cycle_average_projector (a : FaisalBellIndex) :
    faisalCycleAverage (faisalBellProjector a) =
      faisalBellProjector a + faisalBellProjector (faisalCliffordBellLabel a) +
        faisalBellProjector (faisalCliffordBellLabel (faisalCliffordBellLabel a)) := by
  have h (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
      faisalCycleAverage R=R+cliffordOnce R+cliffordOnce (cliffordOnce R) := by
    unfold faisalCycleAverage wernerSeparableCompress cliffordOnce
    simp [Fin.sum_univ_three, pow_two, werner_local_product_one, ← werner_local_product_mul,
      cliffordProduct, Matrix.conjTranspose_mul, Matrix.mul_assoc, add_assoc]
  rw [h,faisal_clifford_projector,faisal_clifford_projector]

/-- The Clifford averaging redistributes the three error weights equally. -/
theorem faisal_cycle_average_mix (w : FaisalBellIndex → ℝ) :
    faisalCycleAverage (faisalBellMix w) =
      faisalBellMix fun a => if a=(false,false) then 3*w a else
        w (true,false)+w (false,true)+w (true,true) := by
  unfold faisalBellMix
  dsimp only [faisalCycleAverage]
  rw [werner_separable_compress_sum]
  have hx (a : FaisalBellIndex) :
      wernerSeparableCompress (w a • faisalBellProjector a)
        (fun k : Fin 3 => faisalCliffordᴴ^k.1) (fun k : Fin 3 => cliffordBobᴴ^k.1) =
      w a • faisalCycleAverage (faisalBellProjector a) :=
    werner_separable_compress_smul _ (w a : ℂ) _ _
  simp only [hx, faisal_cycle_average_projector]
  ext i j
  simp [Fintype.sum_prod_type,Fintype.sum_bool,Matrix.sum_apply,Matrix.add_apply,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_add, faisalCliffordBellLabel]
  ring

/-- The unnormalized version of the twirl needed for the recurrence.
The twelve branches all are products of local matrices. -/
noncomputable def faisalBellTwirl (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  faisalCycleAverage (faisalPauliTwirl R)

noncomputable def faisalBellIsotropic (mass f : ℝ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  faisalBellMix fun a => mass * diagWeight f a

theorem faisal_bell_twirl_isotropic (R : Matrix FaisalBellIndex FaisalBellIndex ℂ)
    (hR : R.PosSemidef) (ht : 0 < R.trace.re) :
    faisalBellTwirl R =
      faisalBellIsotropic (12*R.trace.re) (faisalBellProbability R (false,false)/R.trace.re) := by
  unfold faisalBellTwirl
  rw [faisal_pauli_twirl_is_bell_mix R hR]
  have hscale (M : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
      faisalCycleAverage ((4 : ℝ) • M)=(4 : ℝ) • faisalCycleAverage M :=
    werner_separable_compress_smul _ (4 : ℂ) _ _
  rw [hscale, faisal_cycle_average_mix]
  unfold faisalBellIsotropic faisalBellMix
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hsum := faisal_bell_prob_sum R
  simp [Fintype.sum_prod_type,Fintype.sum_bool] at hsum
  rw [smul_smul]
  congr 1
  by_cases h : a=(false,false)
  · subst a
    simp [diagWeight]
    field_simp [ht.ne'] <;> ring
  · simp [h,diagWeight]
    have he : faisalBellProbability R (true,false)+faisalBellProbability R (false,true)+
        faisalBellProbability R (true,true) = R.trace.re-faisalBellProbability R (false,false) :=
      by linarith only [hsum]
    rw [he]
    field_simp [ht.ne'] <;> ring

end WernerNPT
