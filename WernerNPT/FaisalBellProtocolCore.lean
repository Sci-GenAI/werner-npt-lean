import WernerNPT.FaisalBellClifford
import WernerNPT.FaisalBellMatch

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT

abbrev FaisalQubitPair := Bool × Bool

/-- With unnormalized data this is trace times Bell fidelity. -/
noncomputable def faisalBellWeight (R : Matrix FaisalQubitPair FaisalQubitPair ℂ) : ℝ :=
  (faisalPairing R wernerFilterBell wernerFilterBell).re/2

theorem faisal_bell_weight_entries (R : Matrix FaisalQubitPair FaisalQubitPair ℂ)
    (hR : R.IsHermitian) :
    faisalBellWeight R = ((R (false,false) (false,false)).re + (R (true,true) (true,true)).re +
      2*(R (false,false) (true,true)).re)/2 := by
  have h := congrArg Complex.re (hR.apply (false,false) (true,true))
  norm_num [Complex.star_def] at h
  norm_num [faisalBellWeight, faisalPairing, Matrix.mulVec, dotProduct, wernerFilterBell,
    Fintype.sum_prod_type, Fintype.sum_bool]
  linarith only [h]

theorem faisal_bell_weight_add (A B : Matrix FaisalQubitPair FaisalQubitPair ℂ) :
    faisalBellWeight (A+B) = faisalBellWeight A + faisalBellWeight B := by
  simp [faisalBellWeight, faisalPairing, Matrix.add_mulVec, dotProduct_add, Complex.add_re, add_div]

/-- Relabeling both input bases and the filter columns leaves the
separable output unchanged. -/
theorem werner_separable_compress_input_reindex {α β γ δ α' β' ζ : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype ζ]
    (M : Matrix (α × β) (α × β) ℂ) (A : ζ → Matrix α γ ℂ) (B : ζ → Matrix β δ ℂ)
    (e : α' ≃ α) (f : β' ≃ β) :
    wernerSeparableCompress (M.submatrix (e.prodCongr f) (e.prodCongr f))
      (fun j => (A j).submatrix e id) (fun j => (B j).submatrix f id) =
      wernerSeparableCompress M A B := by
  unfold wernerSeparableCompress
  apply Finset.sum_congr rfl
  intro j _
  let P := wernerLocalProduct (A j) (B j)
  change (P.submatrix (e.prodCongr f) id)ᴴ *
    M.submatrix (e.prodCongr f) (e.prodCongr f) * P.submatrix (e.prodCongr f) id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem faisal_bell_standard_probability (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    faisalBellProbability R (false,false)=faisalBellWeight R := by
  have he : faisalBellVector (false,false) = (wernerFilterBell : FaisalBellIndex → ℂ) := by
    funext i
    obtain ⟨a,b⟩ := i
    cases a <;> cases b <;> simp [faisalBellVector,bellInteger,wernerFilterBell]
  unfold faisalBellProbability faisalBellCoefficient faisalBellWeight
  rw [he]

private theorem faisal_bell_probability_sum_matrix {ζ : Type*} [Fintype ζ]
    (B : ζ → Matrix FaisalBellIndex FaisalBellIndex ℂ) (a : FaisalBellIndex) :
    faisalBellProbability (∑ j, B j) a = ∑ j, faisalBellProbability (B j) a := by
  simp [faisal_bell_prob_trace,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

private theorem faisal_bell_probability_smul (t : ℝ)
    (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) (a : FaisalBellIndex) :
    faisalBellProbability (t • R) a=t*faisalBellProbability R a := by
  simp [faisal_bell_prob_trace,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

private theorem faisal_bell_prob_projector (a b : FaisalBellIndex) :
    faisalBellProbability (faisalBellProjector a) b=if a=b then 1 else 0 := by
  have h : faisalBellMix (fun l => if a=l then 1 else 0) = faisalBellProjector a := by
    simp [faisalBellMix,ite_smul,Finset.sum_ite_eq]
  rw [← h,faisal_bell_mix_prob]

theorem faisal_bell_isotropic_trace (t f : ℝ) :
    (faisalBellIsotropic t f).trace.re=t := by
  rw [faisalBellIsotropic, faisal_bell_mix_trace, Complex.ofReal_re]
  norm_num [diagWeight,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem faisal_bell_isotropic_weight (t f : ℝ) :
    faisalBellWeight (faisalBellIsotropic t f)=t*f := by
  rw [← faisal_bell_standard_probability, faisalBellIsotropic, faisal_bell_mix_prob]
  simp [diagWeight]

private theorem faisal_bell_isotropic_psd (t f : ℝ) (ht : 0 ≤ t) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    (faisalBellIsotropic t f).PosSemidef := by
  unfold faisalBellIsotropic faisalBellMix
  apply Matrix.posSemidef_sum
  intro i _
  apply Matrix.PosSemidef.smul
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0 : ℝ) ≤ 1/2)
  · apply mul_nonneg ht
    unfold diagWeight
    split_ifs
    · exact hf
    · exact div_nonneg (sub_nonneg.mpr hf') (by norm_num)

private theorem faisal_bell_prob_zero (a : FaisalBellIndex) :
    faisalBellProbability 0 a=0 := by
  simp [faisal_bell_prob_trace]

private theorem faisal_bell_match_isotropic (t f : ℝ) :
    let ρ := faisalBellIsotropic t f
    let R := faisalMatchOp (wernerBipartiteTensor ρ ρ)
    R.trace.re=t^2*(9*f^2+6*f*(1-f)+5*(1-f)^2)/9 ∧
      faisalBellProbability R (false,false)=t^2*(9*f^2+(1-f)^2)/9 := by
  dsimp only
  unfold faisalBellIsotropic
  rw [faisal_match_bell_mix]
  constructor
  · norm_num [Fintype.sum_prod_type,Fintype.sum_bool,diagWeight,Matrix.trace_sum,
      Matrix.trace_smul,Complex.re_sum,Complex.real_smul,faisal_bell_projector_trace]
    ring
  · simp only [faisal_bell_probability_sum_matrix,faisal_bell_probability_smul]
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,diagWeight,faisal_bell_prob_projector,
      faisal_bell_prob_zero]
    ring

/-- Apply the matching protocol to two copies, then twirl the output. -/
noncomputable def faisalBellProtocolStep (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  faisalBellTwirl (faisalMatchOp (wernerBipartiteTensor R R))

theorem faisal_bell_protocol_step (t f : ℝ) (ht : 0 < t)
    (hf : 1/2 < f) (hf' : f ≤ 1) :
    ∃ t' : ℝ, 0 < t' ∧
      faisalBellProtocolStep (faisalBellIsotropic t f)=faisalBellIsotropic t' (faisalBellStep f) := by
  let ρ := faisalBellIsotropic t f
  let R := faisalMatchOp (wernerBipartiteTensor ρ ρ)
  have hp : ρ.PosSemidef := faisal_bell_isotropic_psd t f ht.le (by linarith) hf'
  have hTensor : (wernerBipartiteTensor ρ ρ).PosSemidef := by
    unfold wernerBipartiteTensor
    exact (hp.kronecker hp).submatrix _
  have hR : R.PosSemidef := werner_separable_compress_psd hTensor _ _
  obtain ⟨htrace, hprob⟩ := faisal_bell_match_isotropic t f
  change R.trace.re=_ at htrace
  change faisalBellProbability R (false,false)=_ at hprob
  have hden : 0 < 9*f^2+6*f*(1-f)+5*(1-f)^2 := by
    nlinarith only [sq_pos_of_pos (show 0 < f by linarith),
      mul_nonneg (show 0 ≤ f by linarith) (sub_nonneg.mpr hf'), sq_nonneg (1-f)]
  have htr : 0 < R.trace.re := by rw [htrace]; positivity
  have hratio : faisalBellProbability R (false,false)/R.trace.re=faisalBellStep f := by
    rw [hprob,htrace]
    change (t^2*(9*f^2+(1-f)^2)/9)/(t^2*(9*f^2+6*f*(1-f)+5*(1-f)^2)/9) =
      (9*f^2+(1-f)^2)/(9*f^2+6*f*(1-f)+5*(1-f)^2)
    field_simp [ht.ne',hden.ne']
  refine ⟨12*R.trace.re, by positivity,?_⟩
  change faisalBellTwirl R = _
  rw [faisal_bell_twirl_isotropic R hR htr, hratio]

end WernerNPT
