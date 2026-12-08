import WernerNPT.WernerMpsRectangularCut
import WernerNPT.WernerMpsRank
import WernerNPT.WernerMpsTransfer
import WernerNPT.WernerRecodingTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT

def wernerBellVector (p : FixedWernerPair) : ℂ :=
  if p.1 = p.2 then 1 else 0

def wernerBellRaw : Matrix FixedWernerPair FixedWernerPair ℂ :=
  vecMulVec wernerBellVector (star wernerBellVector)

/-- The unnormalized signed one-copy kernel in Bell coordinates. -/
noncomputable def wernerLocalBellKernel (t : ℝ) :
    Matrix FixedWernerPair FixedWernerPair ℂ := 1 - t • wernerBellRaw

private def wernerRowLift (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix FixedWernerPair FixedWernerPair ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then M p.1 q.1 else 0

private theorem werner_bell_raw_entry (p q : FixedWernerPair) :
    wernerBellRaw p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [wernerBellRaw, Matrix.vecMulVec_apply, wernerBellVector, Pi.star_apply, hp, hq]

/-- Partial trace of two Bell factors around a one-party matrix.
This is the one-site linear map whose Hilbert-Schmidt form gives
the exact second moment of the crossed Bell-pattern blocks. -/
theorem werner_local_bell_cross_partial_trace
    (M : Matrix (Fin 3) (Fin 3) ℂ) (t u : ℝ) (i j : Fin 3) :
    (∑ b : Fin 3,
      (wernerLocalBellKernel t * wernerRowLift M * wernerLocalBellKernel u)
        (i,b) (j,b)) =
      (3-(t : ℂ)-(u : ℂ))*M i j +
        (t : ℂ)*(u : ℂ)*(if i = j then M.trace else 0) := by
  let D := wernerRowLift M
  have hl (p q : FixedWernerPair) :
      (wernerBellRaw * D) p q = if p.1 = p.2 then M q.2 q.1 else 0 := by
    by_cases hp : p.1 = p.2
    · simp [D, wernerRowLift, Matrix.mul_apply, werner_bell_raw_entry, hp,
        Fintype.sum_prod_type, ite_mul, mul_ite]
    · simp [D, wernerRowLift, Matrix.mul_apply, werner_bell_raw_entry, hp]
  have hr (p q : FixedWernerPair) :
      (D * wernerBellRaw) p q = if q.1 = q.2 then M p.1 p.2 else 0 := by
    by_cases hq : q.1 = q.2
    · simp [D, wernerRowLift, Matrix.mul_apply, werner_bell_raw_entry, hq,
        Fintype.sum_prod_type, and_comm, mul_ite]
    · simp [D, wernerRowLift, Matrix.mul_apply, werner_bell_raw_entry, hq]
  have hlr (p q : FixedWernerPair) :
      (wernerBellRaw * D * wernerBellRaw) p q =
        if p.1 = p.2 ∧ q.1 = q.2 then M.trace else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [hl, werner_bell_raw_entry]
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
      simp [hp, hq, Fintype.sum_prod_type, mul_ite, Matrix.trace, Matrix.diag_apply]
  have h0 : (∑ b : Fin 3, D (i,b) (j,b)) = 3*M i j := by
    simp [D, wernerRowLift, nsmul_eq_mul]
  have h1 : (∑ b : Fin 3, (wernerBellRaw * D) (i,b) (j,b)) = M i j := by
    simp [hl]
  have h2 : (∑ b : Fin 3, (D * wernerBellRaw) (i,b) (j,b)) = M i j := by
    simp [hr]
  have h3 : (∑ b : Fin 3, (wernerBellRaw * D * wernerBellRaw) (i,b) (j,b)) =
      if i = j then M.trace else 0 := by
    by_cases hij : i = j
    · subst j; simp [hlr]
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro b _
      have hb : ¬ (i = b ∧ j = b) := fun h => hij (h.1.trans h.2.symm)
      simpa [hb] using hlr (i,b) (j,b)
  change (∑ b : Fin 3, (wernerLocalBellKernel t * D * wernerLocalBellKernel u)
    (i,b) (j,b)) = _
  simp only [wernerLocalBellKernel, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib,
    Complex.real_smul, ← mul_assoc, ← Finset.mul_sum, h0, h1, h2, h3]
  ring

private theorem werner_bell_vector_norm :
    star wernerBellVector ⬝ᵥ wernerBellVector = (3 : ℂ) := by
  norm_num [wernerBellVector, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem werner_bell_raw_square :
    wernerBellRaw * wernerBellRaw = (3 : ℂ) • wernerBellRaw := by
  unfold wernerBellRaw
  rw [Matrix.vecMulVec_mul_vecMulVec, werner_bell_vector_norm, Matrix.vecMulVec_smul]

private theorem werner_local_q_psd : (wernerLocalBellKernel (1/3)).PosSemidef := by
  let Q := wernerLocalBellKernel (1/3)
  have hP : wernerBellRawᴴ = wernerBellRaw := by
    simp [wernerBellRaw, Matrix.conjTranspose_vecMulVec]
  have hH : Qᴴ = Q := by
    simp [Q, wernerLocalBellKernel, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP]
  have hQ : Q*Q = Q := by
    unfold Q wernerLocalBellKernel
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      werner_bell_raw_square]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  simpa only [hH,hQ] using Matrix.posSemidef_conjTranspose_mul_self Q

private theorem werner_local_bell_sandwich (γ : ℝ) (hγ : 0 ≤ γ) :
    (wernerLocalBellKernel ((1-γ)/3) + wernerLocalBellKernel ((1+γ)/3)).PosSemidef ∧
    (wernerLocalBellKernel ((1-γ)/3) - wernerLocalBellKernel ((1+γ)/3)).PosSemidef := by
  have hp :
      wernerLocalBellKernel ((1-γ)/3) + wernerLocalBellKernel ((1+γ)/3) =
        (2 : ℝ) • wernerLocalBellKernel (1/3) := by
    ext a b
    simp only [wernerLocalBellKernel, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hm :
      wernerLocalBellKernel ((1-γ)/3) - wernerLocalBellKernel ((1+γ)/3) =
        (2*γ/3 : ℝ) • wernerBellRaw := by
    ext a b
    simp only [wernerLocalBellKernel, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hp, hm]
  exact ⟨werner_local_q_psd.smul (by norm_num),
    (Matrix.posSemidef_vecMulVec_self_star wernerBellVector).smul (by positivity)⟩

private theorem werner_local_bell_entry (t : ℝ) (p q : FixedWernerPair) :
    wernerLocalBellKernel t p q = Complex.ofReal (oneCopyCoefficient t p.1 p.2 q.1 q.2) := by
  have h : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
  simp only [wernerLocalBellKernel, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.one_apply, wernerBellRaw, Matrix.vecMulVec_apply, Pi.star_apply, wernerBellVector,
    oneCopyCoefficient, h, Complex.ofReal_sub]
  by_cases hEq : p.1 = q.1 ∧ p.2 = q.2 <;> by_cases hp : p.1 = p.2 <;>
    by_cases hq : q.1 = q.2 <;> simp [hEq,hp,hq] <;> split <;> simp_all

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wernerSitePairAt (i : ι) (a : QutritBipartiteIndex ι) : FixedWernerPair :=
  (a.1 i,a.2 i)

/-- Entrywise product of the one-copy kernels over the selected sites. -/
noncomputable def wernerBellTensor (J : Finset ι) (t : ℝ) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  Matrix.of fun a b => ∏ i ∈ J, wernerLocalBellKernel t (wernerSitePairAt i a) (wernerSitePairAt i b)

private theorem werner_bell_tensor_sandwich (γ : ℝ) (hγ : 0 ≤ γ) (J : Finset ι) :
    (wernerBellTensor J ((1-γ)/3) + wernerBellTensor J ((1+γ)/3)).PosSemidef ∧
    (wernerBellTensor J ((1-γ)/3) - wernerBellTensor J ((1+γ)/3)).PosSemidef := by
  classical
  let v := (1-γ)/3
  let w := (1+γ)/3
  have hlocal := werner_local_bell_sandwich γ hγ
  change (wernerBellTensor J v + wernerBellTensor J w).PosSemidef ∧
    (wernerBellTensor J v - wernerBellTensor J w).PosSemidef
  induction J using Finset.induction_on with
  | empty =>
    let z : QutritBipartiteIndex ι → ℂ := fun _ => 1
    have he (t : ℝ) : wernerBellTensor (∅ : Finset ι) t = vecMulVec z (star z) := by
      ext a b
      simp [wernerBellTensor, z, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [he v, he w, sub_self]
    exact ⟨(Matrix.posSemidef_vecMulVec_self_star z).add
      (Matrix.posSemidef_vecMulVec_self_star z), Matrix.PosSemidef.zero⟩
  | @insert i J hi ih =>
    let L := (wernerLocalBellKernel v).submatrix (wernerSitePairAt i) (wernerSitePairAt i)
    let M := (wernerLocalBellKernel w).submatrix (wernerSitePairAt i) (wernerSitePairAt i)
    have hlp : (L+M).PosSemidef := by
      exact hlocal.1.submatrix (wernerSitePairAt i)
    have hlm : (L-M).PosSemidef := by
      exact hlocal.2.submatrix (wernerSitePairAt i)
    have hp :
        wernerBellTensor (insert i J) v + wernerBellTensor (insert i J) w =
          (1/2 : ℝ) • ((L+M).hadamard (wernerBellTensor J v + wernerBellTensor J w) +
                       (L-M).hadamard (wernerBellTensor J v - wernerBellTensor J w)) := by
      ext a b
      simp only [wernerBellTensor, Matrix.of_apply, Finset.prod_insert hi, L,M,
        Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.hadamard_apply,
        Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have hm :
        wernerBellTensor (insert i J) v - wernerBellTensor (insert i J) w =
          (1/2 : ℝ) • ((L+M).hadamard (wernerBellTensor J v - wernerBellTensor J w) +
                       (L-M).hadamard (wernerBellTensor J v + wernerBellTensor J w)) := by
      ext a b
      simp only [wernerBellTensor, Matrix.of_apply, Finset.prod_insert hi, L,M,
        Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.hadamard_apply,
        Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hp, hm]
    exact ⟨((hlp.hadamard ih.1).add (hlm.hadamard ih.2)).smul (by norm_num),
      ((hlp.hadamard ih.2).add (hlm.hadamard ih.1)).smul (by norm_num)⟩

/-- The full Bell tensor evaluates the physical partial-trace form. -/
theorem werner_bell_tensor_value (t : ℝ) (hden : 0 < 9-3*t) (C : NPT.Op ι 3) :
    let z := fun a : QutritBipartiteIndex ι => C a.1 a.2
    (star z ⬝ᵥ (wernerBellTensor Finset.univ t *ᵥ z)).re = NPT.q t C := by
  let K : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℝ :=
    tensorWernerPartialTranspose (tensorQutritWerner t)
  let z := fun a : QutritBipartiteIndex ι => C a.1 a.2
  let d : ℝ := (9-3*t)^Fintype.card ι
  have hd : 0 < d := pow_pos hden _
  have hK : wernerBellTensor Finset.univ t = d • K.map ((↑) : ℝ → ℂ) := by
    ext a b
    simp only [wernerBellTensor, Matrix.of_apply, werner_local_bell_entry, wernerSitePairAt,
      ← Complex.ofReal_prod, Matrix.smul_apply, Matrix.map_apply, Complex.real_smul, ← Complex.ofReal_mul, K]
    rw [tensor_pt_entry]
    congr 1
    dsimp only [d]
    field_simp [ne_of_gt hden]
  have hV : (star z ⬝ᵥ (K.map ((↑) : ℝ → ℂ) *ᵥ z)).re = NPT.q t C/d := by
    have h := werner_cut_congruence_expectation K
      (1 : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ) z
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec] at h
    rw [h]
    exact tensor_werner_expectation_eq_q t C
  change (star z ⬝ᵥ (wernerBellTensor Finset.univ t *ᵥ z)).re = _
  rw [hK, Matrix.smul_mulVec, dotProduct_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hV]
  field_simp [hd.ne']

/-- The positive absolute-value tensor bounds both signs of the
fixed-sign Werner quadratic, even on contractions of higher rank. -/
theorem werner_signed_abs_bound (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (C : NPT.Op ι 3) :
    |NPT.q ((1+γ)/3) C| ≤ NPT.q ((1-γ)/3) C := by
  let z := fun a : QutritBipartiteIndex ι => C a.1 a.2
  have hf := werner_bell_tensor_sandwich γ hγ (Finset.univ : Finset ι)
  have hv : 0 < 9 - 3*((1-γ)/3) := by linarith
  have hw : 0 < 9 - 3*((1+γ)/3) := by linarith
  have hp := (Complex.nonneg_iff.mp (hf.1.dotProduct_mulVec_nonneg z)).1
  have hm := (Complex.nonneg_iff.mp (hf.2.dotProduct_mulVec_nonneg z)).1
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    werner_bell_tensor_value _ hv C, werner_bell_tensor_value _ hw C] at hp
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
    werner_bell_tensor_value _ hv C, werner_bell_tensor_value _ hw C] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩


private theorem werner_star_self_entry (z : ℂ) :
    star z * z = Complex.ofReal (Complex.normSq z) := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, mul_comm]


/-- The physical swap pairing, expressed on a finite array whose index
permutation swaps the two physical coordinates. -/
noncomputable def wernerCrossedSwapForm {α : Type*} [Fintype α]
    (swap : α ≃ α) (t : ℝ) (x y : α → ℂ) : ℂ :=
  ∑ i, star (x i) * (y i - (t : ℂ) * y (swap i))

private theorem werner_crossed_entry_re (t : ℝ) (a b c : ℂ) :
    (star a * (b - (t : ℂ)*c)).re = (star a*b).re - t*(star a*c).re := by
  have h : star a * ((t : ℂ)*c) = (t : ℂ)*(star a*c) := by ring
  rw [mul_sub, Complex.sub_re, h]
  simp only [Complex.mul_re (t : ℂ), Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem werner_crossed_swap_re_symm {α : Type*} [Fintype α]
    (swap : α ≃ α) (hinv : ∀ i, swap (swap i) = i) (x y : α → ℂ) :
    (∑ i, (star (x i) * y (swap i)).re) =
      ∑ i, (star (y i) * x (swap i)).re := by
  refine Fintype.sum_equiv swap _ _ ?_
  intro i
  rw [hinv i]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The real physical swap pairing is symmetric. -/
theorem werner_crossed_form_re_symm {α : Type*} [Fintype α]
    (swap : α ≃ α) (hinv : ∀ i, swap (swap i) = i) (t : ℝ) (x y : α → ℂ) :
    (wernerCrossedSwapForm swap t x y).re = (wernerCrossedSwapForm swap t y x).re := by
  have he (u v : α → ℂ) :
      (wernerCrossedSwapForm swap t u v).re =
        (∑ i, (star (u i) * v i).re) -
          t * (∑ i, (star (u i) * v (swap i)).re) := by
    unfold wernerCrossedSwapForm
    simp only [Complex.re_sum, werner_crossed_entry_re,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [he x y, he y x, werner_crossed_swap_re_symm swap hinv x y]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The energy of a physical swap is the identity reserve plus its
antisymmetric squared difference, including on all virtual coordinates. -/
theorem werner_crossed_swap_energy {α : Type*} [Fintype α]
    (swap : α ≃ α) (t : ℝ) (x : α → ℂ) :
    (wernerCrossedSwapForm swap t x x).re =
      (1-t) * (∑ i, Complex.normSq (x i)) +
        (t/2) * (∑ i, Complex.normSq (x i - x (swap i))) := by
  have hs : (∑ i, Complex.normSq (x (swap i))) = ∑ i, Complex.normSq (x i) :=
    Fintype.sum_equiv swap _ _ (by intro i; rfl)
  have hdiff :
      (∑ i, Complex.normSq (x i - x (swap i))) =
        2*(∑ i, Complex.normSq (x i)) -
          2*(∑ i, (star (x i) * x (swap i)).re) := by
    calc
      _ = (∑ i, Complex.normSq (x i)) + (∑ i, Complex.normSq (x (swap i))) -
          2*(∑ i, (star (x i) * x (swap i)).re) := by
        simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Complex.star_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      _ = _ := by rw [hs]; ring
  rw [hdiff]
  unfold wernerCrossedSwapForm
  simp only [Complex.re_sum, werner_crossed_entry_re, werner_star_self_entry,
    Complex.ofReal_re, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem werner_crossed_form_sub {α : Type*} [Fintype α]
    (swap : α ≃ α) (t : ℝ) (x y : α → ℂ) :
    wernerCrossedSwapForm swap t (fun i => x i - y i) (fun i => x i - y i) =
      wernerCrossedSwapForm swap t x x + wernerCrossedSwapForm swap t y y -
        wernerCrossedSwapForm swap t x y - wernerCrossedSwapForm swap t y x := by
  unfold wernerCrossedSwapForm
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [star_sub]
  ring

private theorem werner_crossed_form_scale_right {α : Type*} [Fintype α]
    (swap : α ≃ α) (t : ℝ) (x y : α → ℂ) (u : ℂ) :
    wernerCrossedSwapForm swap t x (fun i => u*y i) =
      u * wernerCrossedSwapForm swap t x y := by
  unfold wernerCrossedSwapForm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem werner_crossed_form_scale_unit {α : Type*} [Fintype α]
    (swap : α ≃ α) (t : ℝ) (y : α → ℂ) (u : ℂ) (hu : ‖u‖ = 1) :
    wernerCrossedSwapForm swap t (fun i => u*y i) (fun i => u*y i) =
      wernerCrossedSwapForm swap t y y := by
  rw [werner_crossed_form_scale_right]
  unfold wernerCrossedSwapForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul]
  have hnorm : star u*u = 1 := by
    rw [werner_star_self_entry, Complex.normSq_eq_norm_sq, hu]
    norm_num
  calc
    _ = (star u*u) * (star (y i) * (y i - (t : ℂ) * y (swap i))) := by ring
    _ = _ := by rw [hnorm, one_mul]

/-- A uniform lower bound on the virtual phase-matching defect improves
the crossed Cauchy bound. The estimate applies to arbitrary finite arrays. -/
theorem werner_crossed_phase_gap {α : Type*} [Fintype α]
    (swap : α ≃ α) (hinv : ∀ i, swap (swap i) = i) (t δ : ℝ)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (x y : α → ℂ)
    (hx : (wernerCrossedSwapForm swap t x x).re ≤ 1)
    (hy : (wernerCrossedSwapForm swap t y y).re ≤ 1)
    (hdefect : ∀ u : ℂ, ‖u‖ = 1 →
      δ ≤ ∑ i, Complex.normSq (x i-u*y i)) :
    ‖wernerCrossedSwapForm swap t x y‖ ≤ 1-(1-t)*δ/2 := by
  let z := wernerCrossedSwapForm swap t x y
  have hu : ∃ u : ℂ, ‖u‖ = 1 ∧ (u*z).re = ‖z‖ := by
    by_cases hz : z = 0
    · exact ⟨1, norm_one, by simp [hz]⟩
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      refine ⟨star z / (‖z‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
          div_self hn.ne']
      · have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        have hval : star z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
          rw [div_mul_eq_mul_div, werner_star_self_entry, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hz']
        rw [hval, Complex.ofReal_re]
  obtain ⟨u, hu, huz⟩ := hu
  let yu : α → ℂ := fun i => u*y i
  have henergy := werner_crossed_swap_energy swap t (fun i => x i-yu i)
  have hnonneg : 0 ≤ (t/2)*(∑ i, Complex.normSq
      ((x i-yu i) - (x (swap i)-yu (swap i)))) :=
    mul_nonneg (by linarith only [ht]) (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
  have hlow := mul_le_mul_of_nonneg_left (hdefect u hu) (sub_nonneg.mpr ht₁)
  have hsub : (wernerCrossedSwapForm swap t (fun i => x i-yu i) (fun i => x i-yu i)).re =
      (wernerCrossedSwapForm swap t x x).re + (wernerCrossedSwapForm swap t y y).re -
        2*‖z‖ := by
    rw [werner_crossed_form_sub, Complex.sub_re, Complex.sub_re, Complex.add_re,
      werner_crossed_form_re_symm swap hinv t yu x]
    dsimp only [yu]
    rw [werner_crossed_form_scale_unit swap t y u hu, werner_crossed_form_scale_right]
    change _ + _ - (u*z).re - (u*z).re = _
    rw [huz]
    ring
  rw [hsub] at henergy
  change ‖z‖ ≤ _
  linarith only [henergy, hnonneg, hlow, hx, hy]

private theorem werner_pair_sum_sq_le {α : Type*} [Fintype α] (x y : α → ℂ) :
    Complex.normSq (∑ i, x i * y i) ≤
      (∑ i, Complex.normSq (x i)) * ∑ i, Complex.normSq (y i) := by
  have h := norm_sum_le Finset.univ (fun i => x i * y i)
  simp only [norm_mul] at h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  simpa only [Complex.normSq_eq_norm_sq] using
    (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hcs

/-- Full local qutrit fibers on distinct sites have squared
projection overlap at most one when their anchors are normalized.
The entries are the overlaps of the anchor slices on the common
complement. -/
theorem werner_distinct_qutrit_fibre_overlap {α : Type*} [Fintype α]
    (a b : Fin 3 → α → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (∑ e, star (a j e)*b i e)) ≤
      (∑ j : Fin 3, ∑ e, Complex.normSq (a j e)) *
        (∑ i : Fin 3, ∑ e, Complex.normSq (b i e)) := by
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ e, Complex.normSq (a j e)) * (∑ e, Complex.normSq (b i e)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [Complex.star_def, Complex.normSq_conj] using
        (werner_pair_sum_sq_le (fun e => star (a j e)) (b i))
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]

private theorem werner_adjoint_trace_frob {j : Type*} [Fintype j] (M : Matrix j j ℂ) :
    ((Mᴴ * M).trace).re = ∑ a, ∑ b, Complex.normSq (M a b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, werner_star_self_entry, Complex.ofReal_re]
  exact Finset.sum_comm

/-- Exact trace-overlap bound for a three-by-three matrix with a
two-column factorization. The null direction is allowed to be complex. -/
theorem werner_rank_two_trace_bound (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : ∃ A B : Matrix (Fin 3) (Fin 2) ℂ, M = A*Bᴴ) :
    Complex.normSq M.trace ≤ 2 * ∑ a, ∑ b, Complex.normSq (M a b) := by
  have hker : 0 < Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
    obtain ⟨A,B,rfl⟩ := hM
    exact (show 0 < (3 : ℕ) - 2 by decide).trans_le
      (by simpa only [Fintype.card_fin] using werner_rank_moment_nullity A Bᴴ)
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  let v : Fin 3 → ℂ := x.1
  have hv : v ≠ 0 := fun h => hx (Subtype.ext h)
  have hMv : M *ᵥ v = 0 := LinearMap.mem_ker.mp x.2
  let d : ℝ := ∑ i, Complex.normSq (v i)
  have hd : 0 < d := by
    have hn : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i,hi⟩ := hn
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  have hdot : star v ⬝ᵥ v = (d : ℂ) := by
    simp only [dotProduct, Pi.star_apply, werner_star_self_entry, d, Complex.ofReal_sum]
  let P := vecMulVec v (star v)
  let Q : Matrix (Fin 3) (Fin 3) ℂ := 1 - d⁻¹ • P
  have hPA : Pᴴ = P := by simp [P, Matrix.conjTranspose_vecMulVec]
  have hQA : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPA]
  have hPsq : P*P = (d : ℂ) • P := by
    dsimp only [P]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, Matrix.vecMulVec_smul]
  have hQsq : Q*Q = Q := by
    unfold Q
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hPsq]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
    field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne']
    ring
  have hMQ : M*Q = M := by
    simp only [Q, P, mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec, hMv]
    ext a b
    simp [Matrix.vecMulVec]
  have hPt : P.trace = (d : ℂ) := by
    unfold P
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hdot]
  have hQt : Q.trace = (2 : ℂ) := by
    simp only [Q, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, hPt,
      Fintype.card_fin, Nat.cast_ofNat, Complex.real_smul, Complex.ofReal_inv]
    field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne']
    ring
  have hQf : (∑ a, ∑ b, Complex.normSq (Q a b)) = 2 := by
    rw [← werner_adjoint_trace_frob, hQA, hQsq, hQt]
    norm_num
  have hTm : M.trace = star Q.vec ⬝ᵥ M.vec := by
    rw [Matrix.star_vec_dotProduct_vec, hQA, Matrix.trace_mul_comm, hMQ]
  rw [hTm]
  have h := werner_pair_sum_sq_le (star Q.vec) M.vec
  simp only [Pi.star_apply, Complex.star_def, Complex.normSq_conj, Fintype.sum_prod_type, Matrix.vec] at h
  rw [Finset.sum_comm (f := fun a b => Complex.normSq (Q b a)), hQf] at h
  rw [Finset.sum_comm (f := fun a b => Complex.normSq (M b a))] at h
  simpa only [dotProduct, Pi.star_apply, Complex.star_def, Matrix.vec, Fintype.sum_prod_type] using h


private theorem werner_vec_outer_value {j : Type*} [Fintype j] (v z : j → ℂ) :
    (star z ⬝ᵥ (vecMulVec (star v) v *ᵥ z)).re = Complex.normSq (v ⬝ᵥ z) := by
  have hm : vecMulVec (star v) v *ᵥ z = (v ⬝ᵥ z) • star v := by
    funext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hm, dotProduct_smul, Matrix.star_dotProduct_star, smul_eq_mul, mul_comm,
    werner_star_self_entry, Complex.ofReal_re]

/-- Evaluation on the full tensor of an entrywise local product frame.
Weights may be chosen for the positive absolute kernel. -/
theorem werner_q_product_frame {α : Type*} [Fintype α]
    (t : ℝ) (hden : 0 < 9-3*t) (weight : α → ℝ) (f g : α → Fin 3 → ℂ)
    (hLocal : ∀ p q : FixedWernerPair,
      Complex.ofReal (oneCopyCoefficient t p.1 p.2 q.1 q.2) =
        ∑ k, Complex.ofReal (weight k) *
          (star (f k p.1 * g k p.2) * (f k q.1 * g k q.2)))
    (C : NPT.Op ι 3) :
    NPT.q t C = ∑ k : ι → α, (∏ i, weight (k i)) *
      Complex.normSq (∑ p : QutritBipartiteIndex ι,
        (∏ i, f (k i) (p.1 i) * g (k i) (p.2 i)) * C p.1 p.2) := by
  let v (k : ι → α) (p : QutritBipartiteIndex ι) := ∏ i, f (k i) (p.1 i) * g (k i) (p.2 i)
  let W (k : ι → α) := ∏ i, weight (k i)
  let z := fun p : QutritBipartiteIndex ι => C p.1 p.2
  let H (k : ι → α) := W k • vecMulVec (star (v k)) (v k)
  have hK : wernerBellTensor Finset.univ t = ∑ k, H k := by
    ext a b
    simp only [wernerBellTensor, Matrix.of_apply, werner_local_bell_entry,
      wernerSitePairAt, Matrix.sum_apply, H, Matrix.smul_apply,
      Complex.real_smul, Matrix.vecMulVec_apply, Pi.star_apply]
    have he (i : ι) : Complex.ofReal (oneCopyCoefficient t (a.1 i) (a.2 i) (b.1 i) (b.2 i)) =
        ∑ k, Complex.ofReal (weight k) *
          (star (f k (a.1 i) * g k (a.2 i)) * (f k (b.1 i) * g k (b.2 i))) :=
      hLocal (a.1 i,a.2 i) (b.1 i,b.2 i)
    simp_rw [he]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [W,v, Finset.prod_mul_distrib, ← Complex.ofReal_prod, Complex.star_def,
      ← map_prod]
  have hsum : (∑ k, H k) *ᵥ z = ∑ k, H k *ᵥ z := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [← werner_bell_tensor_value t hden C]
  change (star z ⬝ᵥ (wernerBellTensor Finset.univ t *ᵥ z)).re =
    ∑ k, W k * Complex.normSq (v k ⬝ᵥ z)
  rw [hK, hsum, dotProduct_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [H, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, werner_vec_outer_value]

/-- Weighted product branches transport the signed form relative to
its positive absolute kernel. The trace block may have higher rank. -/
theorem werner_relative_erasure_branch {α : Type*} [Fintype α]
    (γ a : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (ha : -1 ≤ a)
    (D : α → NPT.Op ι 3) (hD : ∀ i, NPT.RankLE2 (D i))
    (weight : α → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (E : NPT.Op ι 3)
    (hCap : NPT.q ((1-γ)/3) E ≤ 6*∑ i, weight i * NPT.q ((1-γ)/3) (D i))
    (hPos : 0 < (∑ i, weight i * NPT.q ((1-γ)/3) (D i)) + (γ/3)*NPT.q ((1-γ)/3) E)
    (hInput : (∑ i, weight i * NPT.q ((1+γ)/3) (D i)) - (γ/3)*NPT.q ((1+γ)/3) E ≤
      a*((∑ i, weight i * NPT.q ((1-γ)/3) (D i)) + (γ/3)*NPT.q ((1-γ)/3) E)) :
    ∃ i, NPT.RankLE2 (D i) ∧ 0 < NPT.q ((1-γ)/3) (D i) ∧
      NPT.q ((1+γ)/3) (D i) ≤ ((1+2*γ)*(1+a)-1) * NPT.q ((1-γ)/3) (D i) := by
  classical
  let u i := NPT.q ((1-γ)/3) (D i)
  let s i := NPT.q ((1+γ)/3) (D i)
  let U := ∑ i, weight i * u i
  let S := ∑ i, weight i * s i
  let c := (1+2*γ)*(1+a)-1
  have hBound (i : α) : |s i| ≤ u i := werner_signed_abs_bound γ hγ hγ' (D i)
  have hTrace := (abs_le.mp (werner_signed_abs_bound γ hγ hγ' E)).2
  have hγ3 : 0 ≤ γ/3 := div_nonneg hγ (by norm_num)
  have hCap' : (γ/3)*NPT.q ((1-γ)/3) E ≤ (2*γ)*U := by
    have h := mul_le_mul_of_nonneg_left hCap hγ3
    change (γ/3)*NPT.q ((1-γ)/3) E ≤ (γ/3)*(6*U) at h
    nlinarith only [h]
  have hU : 0 < U := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hγ hn
    change 0 < U + (γ/3)*NPT.q ((1-γ)/3) E at hPos
    linarith only [hPos,hn,hh,hCap']
  have hS : S ≤ c * U := by
    have h1 := mul_le_mul_of_nonneg_left hTrace hγ3
    have h2 := mul_le_mul_of_nonneg_left hCap' (show 0 ≤ 1+a by linarith only [ha])
    change S - (γ/3)*NPT.q ((1+γ)/3) E ≤
      a*(U + (γ/3)*NPT.q ((1-γ)/3) E) at hInput
    dsimp only [c]
    nlinarith only [h1,h2,hInput,hCap']
  suffices ∃ i, 0 < u i ∧ s i ≤ c * u i by
    obtain ⟨i,hi,hsi⟩ := this
    exact ⟨i,hD i,hi,hsi⟩
  by_contra! hn
  have hle (i : α) : weight i * (c*u i) ≤ weight i * s i := by
    by_cases hi : u i = 0
    · have hz : s i = 0 := abs_eq_zero.mp (le_antisymm (hi ▸ hBound i) (abs_nonneg _))
      simp [hi,hz]
    · have hp : 0 < u i := lt_of_le_of_ne ((abs_nonneg _).trans (hBound i)) (Ne.symm hi)
      exact mul_le_mul_of_nonneg_left (hn i hp).le (hWeight i)
  have he : ∃ i, 0 < weight i * u i := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => hn i)) hU
  obtain ⟨i,hi⟩ := he
  have hw : 0 < weight i := by
    by_contra! h
    exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h ((abs_nonneg _).trans (hBound i)))
  have hu : 0 < u i := pos_of_mul_pos_right hi (hWeight i)
  have hlt := Finset.sum_lt_sum (fun j _ => hle j)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn i hu) hw⟩
  have hEq : (∑ j, weight j * (c*u j)) = c*U := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hEq] at hlt
  exact (not_lt_of_ge hS) hlt


/-- One orientation of the qutrit branch kernel, after partial transpose
in the second qutrit. -/
noncomputable def wernerBranchPTEntry (t : ℝ) (s : Fin 3 × Fin 4)
    (p q : FixedWernerPair) : ℂ :=
  let u : ℂ := 4*(t : ℂ)/(3*(1+(t : ℂ)))
  let S := wernerReadoutPlaneEntry s.1 s.2
  (if p.1 = q.1 ∧ q.2 = p.2 then 1 else 0) -
    u*(if p.1 = p.2 ∧ q.2 = q.1 then 1 else 0) -
    u*(2*(S p.1 q.1 * S q.2 p.2)-S p.1 p.2 * S q.2 q.1)

/-- Summing the twelve partial-transposed branch kernels recovers the
signed local target up to a positive scale. -/
theorem werner_branch_pt_sum (t : ℝ) (ht : 0 < 1+t) (p q : FixedWernerPair) :
    (∑ s : Fin 3 × Fin 4, wernerBranchPTEntry t s p q) =
      (12/(1+t) : ℝ) • wernerLocalBellKernel t p q := by
  have hd : (p.1 = q.1 ∧ q.2 = p.2) ↔ (p.1 = q.1 ∧ p.2 = q.2) :=
    ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
  have hp : (p.1 = p.2 ∧ q.2 = q.1) ↔ (p.1 = p.2 ∧ q.1 = q.2) :=
    ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
  have hl : ((if p.1 = q.1 ∧ q.2 = p.2 then (1 : ℂ) else 0) -
        (t : ℂ)*(if p.1 = p.2 ∧ q.2 = q.1 then 1 else 0)) =
      wernerLocalBellKernel t p q := by
    rw [werner_local_bell_entry]
    unfold oneCopyCoefficient
    simp only [hd,hp]
    split_ifs <;> norm_num
  have ht' : 1+(t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := werner_readout_average_physical_core (t : ℂ) ht' p.1 q.2 q.1 p.2
  dsimp only at h
  rw [hl] at h
  have hdiv : ((∑ i : Fin 3, ∑ j : Fin 4, wernerBranchPTEntry t (i,j) p q)/12) =
      wernerLocalBellKernel t p q/(1+(t : ℂ)) := h
  rw [Fintype.sum_prod_type, (div_eq_iff (by norm_num : (12 : ℂ) ≠ 0)).1 hdiv]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Tensor of branch kernels with independently chosen local orientations. -/
noncomputable def wernerBranchTensor (t : ℝ) (s : ι → Fin 3 × Fin 4) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  Matrix.of fun a b => ∏ i, wernerBranchPTEntry t (s i) (wernerSitePairAt i a) (wernerSitePairAt i b)

/-- The exact finite branch average, at every copy count and with no
normalization assumption on the tensor indices. -/
theorem werner_branch_tensor_sum (t : ℝ) (ht : 0 < 1+t) :
    (∑ s : ι → Fin 3 × Fin 4, wernerBranchTensor t s) =
      ((12/(1+t))^Fintype.card ι : ℝ) • (wernerBellTensor (Finset.univ : Finset ι) t) := by
  classical
  ext a b
  simp only [wernerBranchTensor, Matrix.sum_apply, Matrix.of_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_pow, wernerBellTensor]
  rw [← Fintype.prod_sum (fun i s =>
    wernerBranchPTEntry t s (wernerSitePairAt i a) (wernerSitePairAt i b))]
  simp only [werner_branch_pt_sum t ht, Complex.real_smul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- A rank-two proof for the finite family of branch tensors suffices
for the physical fixed Werner proposition, with its original copy quantifier. -/
theorem all_copy_fixed_of_branch_tensor
    (h : ∀ (n : ℕ) (s : Fin n → Fin 3 × Fin 4) (C : NPT.Op (Fin n) 3),
      NPT.RankLE2 C →
      let z := fun a : QutritBipartiteIndex (Fin n) => C a.1 a.2
      0 ≤ (star z ⬝ᵥ (wernerBranchTensor fixedWernerParameter s *ᵥ z)).re) :
    AllCopyFixedCandidate := by
  classical
  intro n C hC
  let t := fixedWernerParameter
  let z := fun a : QutritBipartiteIndex (Fin n) => C a.1 a.2
  let H := fun s : Fin n → Fin 3 × Fin 4 => wernerBranchTensor t s
  have ht : 0 < 1+t := by
    dsimp [t]
    linarith only [fixed_werner_candidate_parameter_range.1]
  have hden : 0 < 9-3*t := by
    dsimp [t]
    linarith only [fixed_werner_candidate_parameter_range.2]
  have hvec : (∑ s, H s) *ᵥ z = ∑ s, H s *ᵥ z := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  have hsum : 0 ≤ ∑ s, (star z ⬝ᵥ (H s *ᵥ z)).re :=
    Finset.sum_nonneg fun s _ => h n s C hC
  rw [← Complex.re_sum, ← dotProduct_sum, ← hvec] at hsum
  change 0 ≤ (star z ⬝ᵥ ((∑ s, wernerBranchTensor t s) *ᵥ z)).re at hsum
  rw [werner_branch_tensor_sum t ht] at hsum
  simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsum
  have hQ : (star z ⬝ᵥ (wernerBellTensor Finset.univ t *ᵥ z)).re = NPT.q t C :=
    werner_bell_tensor_value t hden C
  rw [hQ] at hsum
  by_contra! hn
  exact (not_lt_of_ge hsum) (mul_neg_of_pos_of_neg
    (pow_pos (div_pos (by norm_num) ht) _) hn)


private noncomputable def wernerReadoutLineEntry (i : Fin 3) (j : Fin 4) (a b : Fin 3) : ℂ :=
  wernerSwapReadoutEntry i j a b/2

private theorem werner_readout_line_frame (a b c d : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 4,
      wernerReadoutLineEntry i j a b * wernerReadoutLineEntry i j c d) =
      (if a = b ∧ c = d then (1 : ℂ) else 0) +
      (if a = d ∧ c = b then (1 : ℂ) else 0) := by
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 4, (1/4 : ℂ)*
        (wernerSwapReadoutEntry i j a b * wernerSwapReadoutEntry i j c d) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold wernerReadoutLineEntry
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, werner_qutrit_swap_readout_frame]
      split_ifs <;> norm_num

private noncomputable def wernerReadoutMismatchEntry (i : Fin 3) (j : Fin 4)
    (a b c d : Fin 3) : ℂ :=
  wernerReadoutPlaneEntry i j a b * wernerReadoutLineEntry i j c d +
    wernerReadoutLineEntry i j a b * wernerReadoutPlaneEntry i j c d

private theorem werner_readout_mismatch_frame (a b c d : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 4, wernerReadoutMismatchEntry i j a b c d) =
      (if a = b ∧ c = d then (6 : ℂ) else 0) -
      (if a = d ∧ c = b then (2 : ℂ) else 0) := by
  let p : ℂ := if a = b ∧ c = d then 1 else 0
  have hd : ((if a = b then 1 else 0)*(if c = d then 1 else 0) : ℂ) = p := by
    by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [p,hab,hcd]
  have hp : (∑ _ : Fin 3, ∑ _ : Fin 4, p) = 12*p := by
    simp [Finset.sum_const, nsmul_eq_mul] <;> ring
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 4,
        (p-wernerReadoutPlaneEntry i j a b * wernerReadoutPlaneEntry i j c d -
          wernerReadoutLineEntry i j a b * wernerReadoutLineEntry i j c d) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← hd]
      unfold wernerReadoutMismatchEntry wernerReadoutPlaneEntry wernerReadoutLineEntry
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib]
      rw [hp,werner_readout_plane_frame,werner_readout_line_frame]
      dsimp [p]
      split_ifs <;> norm_num

/-- The weighted vacuum-active kernel in the chosen frame orientation,
after partial transpose. -/
noncomputable def wernerWeightedStarPTEntry (s h : ℝ) (r : Fin 3 × Fin 4)
    (p q : FixedWernerPair) : ℂ :=
  let T := wernerReadoutLineEntry r.1 r.2
  let S := wernerReadoutPlaneEntry r.1 r.2
  S p.1 q.1 * S q.2 p.2 + 2*(T p.1 q.1 * T q.2 p.2) +
    (s : ℂ)*wernerReadoutMismatchEntry r.1 r.2 p.1 q.1 q.2 p.2 -
    (h : ℂ)*wernerReadoutMismatchEntry r.1 r.2 p.1 p.2 q.2 q.1

/-- The exact twelve-orientation average for freely chosen mismatch
weight and tuned hopping. -/
theorem werner_weighted_star_pt_sum (t s h : ℝ)
    (hr : 2*s+6*h-3 = t*(7+6*s+2*h)) (a b : FixedWernerPair) :
    (∑ r, wernerWeightedStarPTEntry s h r a b) =
      (7+6*s+2*h : ℝ) • wernerLocalBellKernel t a b := by
  let p : ℂ := if a.1 = b.1 ∧ a.2 = b.2 then 1 else 0
  let q : ℂ := if a.1 = a.2 ∧ b.1 = b.2 then 1 else 0
  have hd : (a.1 = b.1 ∧ b.2 = a.2) ↔ (a.1 = b.1 ∧ a.2 = b.2) :=
    ⟨fun k => ⟨k.1,k.2.symm⟩, fun k => ⟨k.1,k.2.symm⟩⟩
  have he : (a.1 = a.2 ∧ b.2 = b.1) ↔ (a.1 = a.2 ∧ b.1 = b.2) :=
    ⟨fun k => ⟨k.1,k.2.symm⟩, fun k => ⟨k.1,k.2.symm⟩⟩
  have hK : wernerLocalBellKernel t a b = p-(t : ℂ)*q := by
    rw [werner_local_bell_entry]
    unfold oneCopyCoefficient
    dsimp [p,q]
    split_ifs <;> norm_num
  have hS : (∑ i : Fin 3, ∑ j : Fin 4,
      wernerReadoutPlaneEntry i j a.1 b.1 * wernerReadoutPlaneEntry i j b.2 a.2) = 5*p+q := by
    rw [werner_readout_plane_frame]
    simp only [hd,he]
    dsimp [p,q]
    split_ifs <;> norm_num
  have hT : (∑ i : Fin 3, ∑ j : Fin 4,
      wernerReadoutLineEntry i j a.1 b.1 * wernerReadoutLineEntry i j b.2 a.2) = p+q := by
    rw [werner_readout_line_frame]
    simp only [hd,he]
    rfl
  have hD : (∑ i : Fin 3, ∑ j : Fin 4,
      wernerReadoutMismatchEntry i j a.1 b.1 b.2 a.2) = 6*p-2*q := by
    rw [werner_readout_mismatch_frame]
    simp only [hd,he]
    dsimp [p,q]
    split_ifs <;> norm_num
  have hF : (∑ i : Fin 3, ∑ j : Fin 4,
      wernerReadoutMismatchEntry i j a.1 a.2 b.2 b.1) = 6*q-2*p := by
    rw [werner_readout_mismatch_frame]
    simp only [hd,he]
    dsimp [p,q]
    split_ifs <;> norm_num
  rw [Fintype.sum_prod_type]
  simp only [wernerWeightedStarPTEntry, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hS, hT, hD, hF, hK, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hr' : 2*(s : ℂ)+6*(h : ℂ)-3 = (t : ℂ)*(7+6*(s : ℂ)+2*(h : ℂ)) := by
    exact_mod_cast hr
  linear_combination -q*hr'

/-- A fixed rational mismatch weight for the weighted-star route. -/
noncomputable def fixedWernerStarWeight : ℝ := 2^128

/-- The exact hopping strength that keeps the target Werner parameter
fixed after the local branch average. -/
noncomputable def fixedWernerStarHopping : ℝ :=
  let γ : ℝ := (1/2)^256
  1+3*γ*(3+2*fixedWernerStarWeight)/(2*(8-γ))

theorem fixed_werner_star_parameter_range :
    2 < fixedWernerStarWeight ∧ 1 < fixedWernerStarHopping ∧
      fixedWernerStarHopping < 11/10 := by
  norm_num [fixedWernerStarWeight, fixedWernerStarHopping]

/-- A tensor of rotated weighted-star partial transposes, at the
original fixed target. -/
noncomputable def fixedWernerStarTensor (r : ι → Fin 3 × Fin 4) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  Matrix.of fun a b => ∏ i, wernerWeightedStarPTEntry fixedWernerStarWeight fixedWernerStarHopping
    (r i) (wernerSitePairAt i a) (wernerSitePairAt i b)

theorem fixed_werner_star_tensor_sum :
    (∑ r : ι → Fin 3 × Fin 4, fixedWernerStarTensor r) =
      ((7+6*fixedWernerStarWeight+2*fixedWernerStarHopping)^Fintype.card ι : ℝ) •
        wernerBellTensor (Finset.univ : Finset ι) fixedWernerParameter := by
  classical
  have hγ : (8 : ℝ)-(1/2)^256 ≠ 0 := by norm_num
  have ht : 2*fixedWernerStarWeight+6*fixedWernerStarHopping-3 =
      fixedWernerParameter*(7+6*fixedWernerStarWeight+2*fixedWernerStarHopping) :=
    werner_weighted_star_parameter ((1/2)^256) fixedWernerStarWeight hγ
  ext a b
  simp only [fixedWernerStarTensor, Matrix.sum_apply, Matrix.of_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_pow, wernerBellTensor]
  rw [← Fintype.prod_sum (fun i s =>
    wernerWeightedStarPTEntry fixedWernerStarWeight fixedWernerStarHopping s
      (wernerSitePairAt i a) (wernerSitePairAt i b))]
  simp only [werner_weighted_star_pt_sum _ _ _ ht, Complex.real_smul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- A rank-two proof for the tuned weighted-star tensors implies the
unchanged fixed Werner proposition at every copy count. -/
theorem all_copy_fixed_of_weighted_star_family
    (h : ∀ (n : ℕ) (r : Fin n → Fin 3 × Fin 4) (C : NPT.Op (Fin n) 3),
      NPT.RankLE2 C →
      let z := fun a : QutritBipartiteIndex (Fin n) => C a.1 a.2
      0 ≤ (star z ⬝ᵥ (fixedWernerStarTensor r *ᵥ z)).re) :
    AllCopyFixedCandidate := by
  classical
  intro n C hC
  let z := fun a : QutritBipartiteIndex (Fin n) => C a.1 a.2
  let H := fun r : Fin n → Fin 3 × Fin 4 => fixedWernerStarTensor r
  have hden : 0 < 9-3*fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  have hscale : 0 < 7+6*fixedWernerStarWeight+2*fixedWernerStarHopping := by
    linarith only [fixed_werner_star_parameter_range.1, fixed_werner_star_parameter_range.2.1]
  have hvec : (∑ r, H r) *ᵥ z = ∑ r, H r *ᵥ z := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  have hsum : 0 ≤ ∑ r, (star z ⬝ᵥ (H r *ᵥ z)).re :=
    Finset.sum_nonneg fun r _ => h n r C hC
  rw [← Complex.re_sum, ← dotProduct_sum, ← hvec] at hsum
  change 0 ≤ (star z ⬝ᵥ ((∑ r, fixedWernerStarTensor r) *ᵥ z)).re at hsum
  rw [fixed_werner_star_tensor_sum] at hsum
  simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsum
  have hQ : (star z ⬝ᵥ (wernerBellTensor Finset.univ fixedWernerParameter *ᵥ z)).re =
      NPT.q fixedWernerParameter C :=
    werner_bell_tensor_value fixedWernerParameter hden C
  rw [hQ] at hsum
  by_contra! hn
  exact (not_lt_of_ge hsum) (mul_neg_of_pos_of_neg (pow_pos hscale _) hn)

private def wernerStarOuter (D E : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix FixedWernerPair FixedWernerPair ℂ :=
  Matrix.vecMulVec (fun p => D p.1 p.2) (star (fun q => Eᴴ q.1 q.2))

private noncomputable def wernerStarFromLine (s h : ℝ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix FixedWernerPair FixedWernerPair ℂ :=
  let S := 1-T
  S ⊗ₖ Sᵀ + (2 : ℝ) • (T ⊗ₖ Tᵀ) + s • (S ⊗ₖ Tᵀ + T ⊗ₖ Sᵀ) -
    h • (wernerStarOuter S T + wernerStarOuter T S)

private theorem werner_star_from_readout (s h : ℝ) (r : Fin 3 × Fin 4) (p q : FixedWernerPair) :
    wernerStarFromLine s h
        (wernerReadoutUnitary r.1 r.2 * wernerVacuumLine * (wernerReadoutUnitary r.1 r.2)ᴴ) p q =
      wernerWeightedStarPTEntry s h r p q := by
  let T := wernerReadoutUnitary r.1 r.2 * wernerVacuumLine * (wernerReadoutUnitary r.1 r.2)ᴴ
  have hT (a b : Fin 3) : T a b = wernerReadoutLineEntry r.1 r.2 a b :=
    werner_readout_unitary_vacuum r.1 r.2 a b
  have hS (a b : Fin 3) : (1-T) a b = wernerReadoutPlaneEntry r.1 r.2 a b := by
    simp [Matrix.sub_apply, Matrix.one_apply, hT, wernerReadoutPlaneEntry, wernerReadoutLineEntry]
  change wernerStarFromLine s h T p q = _
  simp only [wernerStarFromLine, wernerStarOuter, wernerWeightedStarPTEntry,
    wernerReadoutMismatchEntry, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.conjTranspose_apply, star_star, Complex.real_smul,
    Complex.ofReal_ofNat, hT, hS]

private def wernerStarBasis (U : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix FixedWernerPair FixedWernerPair ℂ :=
  U ⊗ₖ (Uᴴ)ᵀ

private theorem werner_star_basis_adjoint (U : Matrix (Fin 3) (Fin 3) ℂ) :
    (wernerStarBasis U)ᴴ = Uᴴ ⊗ₖ Uᵀ := by
  rw [wernerStarBasis, Matrix.conjTranspose_kronecker]
  congr 1
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private theorem werner_star_basis_diagonal (U D E : Matrix (Fin 3) (Fin 3) ℂ) :
    wernerStarBasis U * (D ⊗ₖ Eᵀ) * (wernerStarBasis U)ᴴ =
      (U*D*Uᴴ) ⊗ₖ (U*E*Uᴴ)ᵀ := by
  rw [werner_star_basis_adjoint, wernerStarBasis, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [mul_assoc]

private theorem werner_star_basis_mulVec (U D : Matrix (Fin 3) (Fin 3) ℂ) :
    wernerStarBasis U *ᵥ (fun p => D p.1 p.2) = fun p => (U*D*Uᴴ) p.1 p.2 := by
  funext p
  simp only [wernerStarBasis, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem werner_star_basis_outer (U D E : Matrix (Fin 3) (Fin 3) ℂ) :
    wernerStarBasis U * wernerStarOuter D E * (wernerStarBasis U)ᴴ =
      wernerStarOuter (U*D*Uᴴ) (U*E*Uᴴ) := by
  unfold wernerStarOuter
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    werner_star_basis_mulVec, werner_star_basis_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

private theorem werner_star_covariance (s h : ℝ) (U T : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U*Uᴴ = 1) :
    wernerStarFromLine s h (U*T*Uᴴ) =
      wernerStarBasis U * wernerStarFromLine s h T * (wernerStarBasis U)ᴴ := by
  have hS : 1-U*T*Uᴴ = U*(1-T)*Uᴴ := by simp [mul_sub, sub_mul, hU]
  simp only [wernerStarFromLine, hS, add_mul, sub_mul, mul_add, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, werner_star_basis_diagonal, werner_star_basis_outer]

private def wernerStarLift (K : ι → Matrix FixedWernerPair FixedWernerPair ℂ) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  Matrix.of fun a b => ∏ i, K i (wernerSitePairAt i a) (wernerSitePairAt i b)

private def wernerStarPairWords : QutritBipartiteIndex ι ≃ (ι → FixedWernerPair) where
  toFun a i := wernerSitePairAt i a
  invFun v := (fun i => (v i).1, fun i => (v i).2)
  left_inv a := rfl
  right_inv v := by
    funext i
    exact Prod.eta (v i)

private theorem werner_star_lift_mul (A B : ι → Matrix FixedWernerPair FixedWernerPair ℂ) :
    wernerStarLift A * wernerStarLift B = wernerStarLift (fun i => A i * B i) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [wernerStarLift, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.sum_equiv (wernerStarPairWords (ι:=ι)) _ (fun p =>
    ∏ i, A i (wernerSitePairAt i a) (p i) * B i (p i) (wernerSitePairAt i b)) (by intro p; rfl)]
  rw [← Fintype.prod_sum (fun (i : ι) (p : FixedWernerPair) =>
    A i (wernerSitePairAt i a) p * B i p (wernerSitePairAt i b))]
  rfl

omit [DecidableEq ι] in
private theorem werner_star_lift_adjoint (A : ι → Matrix FixedWernerPair FixedWernerPair ℂ) :
    (wernerStarLift A)ᴴ = wernerStarLift (fun i => (A i)ᴴ) := by
  ext a b
  simp only [wernerStarLift, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

private def wernerStarPartyLift (U : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (NPT.Idx ι 3) (NPT.Idx ι 3) ℂ :=
  Matrix.of fun a b => ∏ i, U i (a i) (b i)

omit [DecidableEq ι] in
private theorem werner_star_lift_basis (U : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    wernerStarLift (fun i => wernerStarBasis (U i)) =
      wernerStarPartyLift U ⊗ₖ wernerStarPartyLift (fun i => ((U i)ᴴ)ᵀ) := by
  ext a b
  simp only [wernerStarLift, wernerStarBasis, wernerStarPartyLift, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Finset.prod_mul_distrib, wernerSitePairAt]

/-- The two parties are on different sides of the vacuum/active split. -/
abbrev WernerStarMismatch (p : FixedWernerPair) : Prop :=
  (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 ≠ 0 ∧ p.2 = 0)

/-- The ordered pair is retained on a mismatch site. Matched sites
are allowed to change simultaneously on both parties. -/
def wernerStarSignature (p : FixedWernerPair) : Option FixedWernerPair :=
  if WernerStarMismatch p then some p else none

/-- The auxiliary one-copy kernel in computational coordinates. -/
noncomputable def wernerComputationalStarKernel (s h : ℝ) :
    Matrix FixedWernerPair FixedWernerPair ℂ :=
  wernerStarFromLine s h wernerVacuumLine

theorem werner_computational_star_entry (s h : ℝ) (p q : FixedWernerPair) :
    wernerComputationalStarKernel s h p q =
      if p = q then
        if p.1 = 0 ∧ p.2 = 0 then 2 else if WernerStarMismatch p then (s : ℂ) else 1
      else if p.1 = p.2 ∧ q.1 = q.2 ∧ WernerStarMismatch (p.1,q.1) then -(h : ℂ) else 0 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [wernerComputationalStarKernel, wernerStarFromLine, wernerStarOuter,
      wernerVacuumLine, WernerStarMismatch, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, Complex.real_smul]

private theorem werner_computational_star_entry_scale (s h : ℝ) (p q : FixedWernerPair) :
    wernerComputationalStarKernel s h p q =
      (if WernerStarMismatch p then (s : ℂ) else 1) * wernerComputationalStarKernel 1 h p q := by
  rw [werner_computational_star_entry, werner_computational_star_entry]
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [WernerStarMismatch]

private theorem werner_computational_star_entry_zero (s h : ℝ) (p q : FixedWernerPair)
    (hpq : wernerStarSignature p ≠ wernerStarSignature q) :
    wernerComputationalStarKernel s h p q = 0 := by
  rw [werner_computational_star_entry]
  have hn : p ≠ q := fun he => hpq (congrArg wernerStarSignature he)
  rw [if_neg hn]
  apply if_neg
  intro he
  simp [wernerStarSignature, WernerStarMismatch, he.1, he.2.1] at hpq

/-- The computational weighted-star tensor with arbitrary parameters. -/
noncomputable def wernerComputationalStarTensor (s h : ℝ) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  wernerStarLift fun _ => wernerComputationalStarKernel s h

/-- The weighted-star tensor at the parameters tuned to the fixed Werner state. -/
noncomputable def fixedWernerComputationalStarTensor :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  wernerComputationalStarTensor fixedWernerStarWeight fixedWernerStarHopping

omit [DecidableEq ι] in
/-- Tensor entries vanish between different mismatch signatures. -/
theorem werner_computational_star_tensor_zero (s h : ℝ) (a b : QutritBipartiteIndex ι)
    (hne : ∃ i, wernerStarSignature (wernerSitePairAt i a) ≠
      wernerStarSignature (wernerSitePairAt i b)) :
    wernerComputationalStarTensor s h a b = 0 := by
  obtain ⟨i,hi⟩ := hne
  exact Finset.prod_eq_zero (Finset.mem_univ i) (werner_computational_star_entry_zero s h _ _ hi)

omit [DecidableEq ι] in
/-- Each row carries exactly its own power of the mismatch weight.
The unit-weight tensor has the same signature blocks. -/
theorem werner_computational_star_tensor_weight (s h : ℝ) (a b : QutritBipartiteIndex ι) :
    wernerComputationalStarTensor s h a b =
      (s : ℂ)^((Finset.univ.filter fun i => WernerStarMismatch (wernerSitePairAt i a)).card) *
        wernerComputationalStarTensor 1 h a b := by
  change (∏ i, wernerComputationalStarKernel s h (wernerSitePairAt i a) (wernerSitePairAt i b)) =
    _
  simp_rw [werner_computational_star_entry_scale s h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite]
  simp [wernerComputationalStarTensor, wernerStarLift]

private def wernerStarMixedDifference (b : Fin 3) (p : FixedWernerPair) : ℂ :=
  (if p = (0,b) then 1 else 0) - (if p = (b,0) then 1 else 0)

private theorem werner_star_physical_gram (s h : ℝ) :
    qutritWernerPartialTranspose (wernerComputationalStarKernel s h) =
      Matrix.diagonal (fun p : FixedWernerPair =>
        if WernerStarMismatch p then (↑(s-h) : ℂ) else
          if p = (0,0) then 2 else 1) +
      h • (Matrix.vecMulVec (wernerStarMixedDifference 1) (star (wernerStarMixedDifference 1)) +
           Matrix.vecMulVec (wernerStarMixedDifference 2) (star (wernerStarMixedDifference 2))) := by
  ext p q
  simp only [qutritWernerPartialTranspose, Matrix.of_apply, werner_computational_star_entry]
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [wernerStarMixedDifference, WernerStarMismatch, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul, Complex.ofReal_sub] <;> ring

private theorem werner_star_physical_local_psd (s h : ℝ) (hh : 0 ≤ h) (hs : h ≤ s) :
    (qutritWernerPartialTranspose (wernerComputationalStarKernel s h)).PosSemidef := by
  rw [werner_star_physical_gram]
  apply Matrix.PosSemidef.add
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro p
    split_ifs
    · exact_mod_cast sub_nonneg.mpr hs
    · norm_num
    · norm_num
  · exact ((Matrix.posSemidef_vecMulVec_self_star _).add
      (Matrix.posSemidef_vecMulVec_self_star _)).smul hh

open scoped MatrixOrder in
private theorem werner_star_lift_psd
    (A : ι → Matrix FixedWernerPair FixedWernerPair ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (wernerStarLift A).PosSemidef := by
  classical
  have hf (i : ι) : ∃ F : Matrix FixedWernerPair FixedWernerPair ℂ, A i = Fᴴ * F := by
    obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨F, by simpa only [Matrix.star_eq_conjTranspose] using hF⟩
  choose F hF using hf
  rw [show A = (fun i => (F i)ᴴ * F i) from funext hF, ← werner_star_lift_mul,
    ← werner_star_lift_adjoint]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The physical auxiliary operator is positive at every copy count. -/
theorem werner_computational_star_physical_psd (s h : ℝ) (hh : 0 ≤ h) (hs : h ≤ s) :
    (tensorWernerPartialTranspose (wernerComputationalStarTensor (ι:=ι) s h)).PosSemidef := by
  change (wernerStarLift (fun _ =>
    qutritWernerPartialTranspose (wernerComputationalStarKernel s h))).PosSemidef
  exact werner_star_lift_psd _ (fun _ => werner_star_physical_local_psd s h hh hs)

private theorem werner_swap_bob_sum {κ R : Type*} [Fintype κ] [AddCommMonoid R]
    (f : (κ × κ) → (κ × κ) → R) :
    (∑ p : κ × κ, ∑ q : κ × κ, f (p.1,q.2) (q.1,p.2)) =
      ∑ p : κ × κ, ∑ q : κ × κ, f p q := by
  let flip : ((κ × κ) × (κ × κ)) ≃ ((κ × κ) × (κ × κ)) :=
    { toFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      invFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ t : (κ × κ) × (κ × κ), f (t.1.1,t.2.2) (t.2.1,t.1.2) :=
      (Fintype.sum_prod_type (fun t : (κ × κ) × (κ × κ) =>
        f (t.1.1,t.2.2) (t.2.1,t.1.2))).symm
    _ = ∑ t : (κ × κ) × (κ × κ), f t.1 t.2 := by
      apply Fintype.sum_equiv flip
      intro p
      rfl
    _ = _ := Fintype.sum_prod_type (fun t : (κ × κ) × (κ × κ) => f t.1 t.2)

/-- Partial transpose changes the real rank-two expectation by the
contraction of the two exterior products of its factor columns. -/
theorem werner_partial_transpose_exterior_split {κ : Type*} [Fintype κ]
    (B : Matrix (κ × κ) (κ × κ) ℝ) (u v x y : κ → ℝ) :
    let C := fun a b => u a * x b + v a * y b
    (∑ p : κ × κ, ∑ q : κ × κ, C p.1 p.2 * B (p.1,q.2) (q.1,p.2) * C q.1 q.2) =
      (∑ p : κ × κ, ∑ q : κ × κ, C p.1 p.2 * B p q * C q.1 q.2) -
        ∑ p : κ × κ, ∑ q : κ × κ,
          B p q * ((u p.1 * v q.1 - v p.1 * u q.1) *
            (x p.2 * y q.2 - y p.2 * x q.2)) := by
  intro C
  have hflip :
      (∑ p : κ × κ, ∑ q : κ × κ, C p.1 p.2 * B (p.1,q.2) (q.1,p.2) * C q.1 q.2) =
        ∑ p : κ × κ, ∑ q : κ × κ, B p q * (C p.1 q.2 * C q.1 p.2) := by
    calc
      _ = ∑ p : κ × κ, ∑ q : κ × κ, B (p.1,q.2) (q.1,p.2) * (C p.1 p.2 * C q.1 q.2) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        ring
      _ = _ := werner_swap_bob_sum (fun p q => B p q * (C p.1 q.2 * C q.1 p.2))
  rw [hflip, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [C]
  ring

/-- Bilinear physical expectation of the vector with entries \(z_a z_b\). -/
noncomputable def wernerPhysicalPhaseQuartic {κ : Type*} [Fintype κ]
    (B : Matrix (κ × κ) (κ × κ) ℝ) (z : κ → ℂ) : ℂ :=
  ∑ p : κ × κ, ∑ q : κ × κ,
    (z p.1 * z p.2) * (B p q : ℂ) * (z q.1 * z q.2)

/-- Hermitian physical expectation of the vector with entries \(z_a\overline{z_b}\). -/
noncomputable def wernerPhysicalConjugateEnergy {κ : Type*} [Fintype κ]
    (B : Matrix (κ × κ) (κ × κ) ℝ) (z : κ → ℂ) : ℝ :=
  ∑ p : κ × κ, ∑ q : κ × κ,
    B p q * (((star (z p.1) * z p.2) * (z q.1 * star (z q.2))).re)

/-- Partial-transpose expectation on the real symmetric phase matrix. -/
noncomputable def wernerPhaseValue {κ : Type*} [Fintype κ]
    (B : Matrix (κ × κ) (κ × κ) ℝ) (z : κ → ℂ) (w : ℂ) : ℝ :=
  ∑ p : κ × κ, ∑ q : κ × κ, (w*(z p.1*z p.2)).im *
    B (p.1,q.2) (q.1,p.2) * (w*(z q.1*z q.2)).im

/-- The signed phase quadratic is a difference of two physical quartics. -/
theorem werner_phase_quartic_identity {κ : Type*} [Fintype κ]
    (B : Matrix (κ × κ) (κ × κ) ℝ) (z : κ → ℂ) (w : ℂ) :
    ‖w‖^2 * wernerPhysicalConjugateEnergy B z -
      (w^2 * wernerPhysicalPhaseQuartic B z).re = 2 * wernerPhaseValue B z w := by
  have hswap : wernerPhaseValue B z w =
      ∑ p : κ × κ, ∑ q : κ × κ, (w*(z p.1*z q.2)).im * B p q * (w*(z q.1*z p.2)).im :=
    werner_swap_bob_sum (fun p q => (w*(z p.1*z q.2)).im * B p q * (w*(z q.1*z p.2)).im)
  rw [hswap]
  unfold wernerPhysicalConjugateEnergy wernerPhysicalPhaseQuartic
  simp only [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- A single modulus comparison tests the entire real symmetric phase plane. -/
theorem werner_phase_quartic_iff {κ : Type*} [Fintype κ]
    (B : Matrix (κ × κ) (κ × κ) ℝ) (z : κ → ℂ) :
    (∀ w : ℂ, 0 ≤ wernerPhaseValue B z w) ↔
      ‖wernerPhysicalPhaseQuartic B z‖ ≤ wernerPhysicalConjugateEnergy B z := by
  let F := wernerPhysicalPhaseQuartic B z
  let R := wernerPhysicalConjugateEnergy B z
  change (∀ w : ℂ, 0 ≤ wernerPhaseValue B z w) ↔ ‖F‖ ≤ R
  constructor
  · intro hv
    by_cases hF : F = 0
    · have h := werner_phase_quartic_identity B z 1
      change ‖(1 : ℂ)‖^2 * R - ((1 : ℂ)^2 * F).re = _ at h
      simp [hF] at h
      have hr : 0 ≤ R := by linarith only [h, hv 1]
      simpa [hF] using hr
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (star F) (by norm_num : 0 < (2 : ℕ))
      have hn : ‖w‖^2 = ‖F‖ := by simpa only [norm_pow,norm_star] using congrArg norm hw
      have hreal : (star F*F).re = ‖F‖^2 := by
        rw [Complex.sq_norm]
        simp [Complex.normSq_apply, Complex.mul_re] <;> ring
      have h := werner_phase_quartic_identity B z w
      change ‖w‖^2 * R - (w^2 * F).re = _ at h
      rw [hn, hw, hreal] at h
      have hm : 0 ≤ ‖F‖ * (R-‖F‖) := by
        nlinarith only [h, hv w]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (norm_pos_iff.mpr hF))
  · intro h w
    have hreal : (w^2*F).re ≤ ‖w‖^2 * R := calc
      _ ≤ ‖w^2*F‖ := Complex.re_le_norm _
      _ = ‖w‖^2 * ‖F‖ := by rw [norm_mul,norm_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    have hq := werner_phase_quartic_identity B z w
    change ‖w‖^2 * R - (w^2 * F).re = _ at hq
    linarith only [hreal, hq]

/-- An isotropic complex vector produces traceless real phase matrices. -/
theorem werner_phase_matrix_trace {κ : Type*} [Fintype κ]
    (z : κ → ℂ) (hz : ∑ a, z a * z a = 0) (w : ℂ) :
    (∑ a, (w*(z a*z a)).im) = 0 := by
  rw [← Complex.im_sum, ← Finset.mul_sum, hz, mul_zero, Complex.zero_im]

omit [Fintype ι] [DecidableEq ι] in
/-- The phase construction retains the genuine global rank bound. -/
theorem werner_phase_matrix_rank (z : NPT.Idx ι 3 → ℂ) (w : ℂ) :
    NPT.RankLE2 (fun a b => ((w*(z a*z b)).im : ℂ) : NPT.Op ι 3) := by
  apply (vectorized_two_product_terms_iff _).1
  refine ⟨fun a k => if k = 0 then ((w*z a).re : ℂ) else ((w*z a).im : ℂ),
    fun b k => if k = 0 then ((z b).im : ℂ) else ((z b).re : ℂ), ?_⟩
  intro a b
  simp [Fin.sum_univ_two, ←mul_assoc, Complex.mul_im, Complex.ofReal_add, Complex.ofReal_mul]

/-- The ordered product of stationary virtual matrices along a physical word. -/
noncomputable def wernerMpsWordProduct {σ κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : σ → Matrix κ κ ℂ) : (n : ℕ) → (Fin n → σ) → Matrix κ κ ℂ
  | 0, _ => 1
  | n+1, x => A (x 0) * wernerMpsWordProduct A n (fun i => x i.succ)


/-- A virtual state stores a target physical word and a position in it. -/
abbrev WernerWordReadout (σ : Type*) (length : ℕ) :=
  (Fin length → σ) × Fin (length+1)

/-- A letter advances the position only when it matches the stored word. -/
def wernerWordReadoutLetter {σ : Type*} [DecidableEq σ] (length : ℕ) (a : σ) :
    Matrix (WernerWordReadout σ length) (WernerWordReadout σ length) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ q.2.val = p.2.val+1 ∧
      (∃ i : Fin length, i.val = p.2.val ∧ p.1 i = a) then 1 else 0

private theorem werner_word_readout_product {σ : Type*} [Fintype σ] [DecidableEq σ]
    (length n : ℕ) (x : Fin n → σ) (p q : WernerWordReadout σ length) :
    wernerMpsWordProduct (wernerWordReadoutLetter length) n x p q =
      if p.1 = q.1 ∧ q.2.val = p.2.val+n ∧
        (∀ j : Fin n, ∃ i : Fin length, i.val = p.2.val+j.val ∧ p.1 i = x j)
      then 1 else 0 := by
  classical
  induction n generalizing p q with
  | zero =>
    have hpq : (p.1 = q.1 ∧ q.2.val = p.2.val) ↔ p = q :=
      ⟨fun h => Prod.ext h.1 (Fin.ext h.2.symm), fun h => by subst q; simp⟩
    simp [wernerMpsWordProduct, Matrix.one_apply, hpq]
  | succ n ih =>
    rw [wernerMpsWordProduct, Matrix.mul_apply]
    by_cases hp : p.2.val < length
    · let next : WernerWordReadout σ length := (p.1, ⟨p.2.val+1, by omega⟩)
      have hz (r : WernerWordReadout σ length) (hr : r ≠ next) :
          wernerWordReadoutLetter length (x 0) p r = 0 := by
        apply ite_eq_right
        rintro ⟨hw, hi, _⟩
        exact hr (Prod.ext hw.symm (Fin.ext hi))
      rw [Finset.sum_eq_single next]
      · rw [ih]
        have hstep :
            (∃ i : Fin length, i.val = p.2.val ∧ p.1 i = x 0) ↔
              p.1 ⟨p.2.val, hp⟩ = x 0 := by
          constructor
          · rintro ⟨i, hi, h⟩
            simpa only [show i = ⟨p.2.val, hp⟩ from Fin.ext hi] using h
          · exact fun h => ⟨⟨p.2.val, hp⟩, rfl, h⟩
        have htail (j : Fin n) : next.2.val+j.val = p.2.val+j.succ.val := by
          dsimp [next]
          omega
        have hend : p.2.val+1+n = p.2.val+(n+1) := by omega
        simp only [wernerWordReadoutLetter, Matrix.of_apply, next, true_and, hstep]
        have hfull :
            (p.1 ⟨p.2.val, hp⟩ = x 0 ∧
              (p.1 = q.1 ∧ q.2.val = p.2.val+1+n ∧
                ∀ j : Fin n, ∃ i : Fin length,
                  i.val = p.2.val+1+j.val ∧ p.1 i = x j.succ)) ↔
              (p.1 = q.1 ∧ q.2.val = p.2.val+(n+1) ∧
                ∀ j : Fin (n+1), ∃ i : Fin length,
                  i.val = p.2.val+j.val ∧ p.1 i = x j) := by
          have htail' (j : Fin n) : p.2.val+1+j.val = p.2.val+j.succ.val := htail j
          rw [Fin.forall_fin_succ]
          simp only [Fin.val_zero, Nat.add_zero, hstep, hend, htail']
          tauto
        by_cases hhead : p.1 ⟨p.2.val, hp⟩ = x 0
        · by_cases hrest : p.1 = q.1 ∧ q.2.val = p.2.val+1+n ∧
              ∀ j : Fin n, ∃ i : Fin length,
                i.val = p.2.val+1+j.val ∧ p.1 i = x j.succ
          · rw [ite_eq_left hhead, ite_eq_left hrest,
              ite_eq_left (hfull.mp ⟨hhead,hrest⟩), one_mul]
          · have hnot := mt hfull.mpr (fun h => hrest h.2)
            rw [ite_eq_left hhead, ite_eq_right hrest, ite_eq_right hnot, mul_zero]
        · have hnot := mt hfull.mpr (fun h => hhead h.1)
          rw [ite_eq_right hhead, ite_eq_right hnot, zero_mul]
      · intro r _ hr
        rw [hz r hr, zero_mul]
      · simp
    · have hno (a : σ) : ¬ ∃ i : Fin length, i.val = p.2.val ∧ p.1 i = a := by
        rintro ⟨i, hi, _⟩
        exact hp (hi ▸ i.isLt)
      have hrow (r : WernerWordReadout σ length) :
          wernerWordReadoutLetter length (x 0) p r = 0 := by
        simp [wernerWordReadoutLetter, hno]
      have hword : ¬ ∀ j : Fin (n+1), ∃ i : Fin length,
          i.val = p.2.val+j.val ∧ p.1 i = x j :=
        fun h => hno (x 0) (by simpa only [Fin.val_zero, Nat.add_zero] using h 0)
      simp [hrow, hword]

/-- The boundary weights the path of each stored word by its desired amplitude. -/
noncomputable def wernerWordReadoutBoundary {σ : Type*} [DecidableEq σ] (length : ℕ)
    (z : (Fin length → σ) → ℂ) :
    Matrix (WernerWordReadout σ length) (WernerWordReadout σ length) ℂ :=
  Matrix.of fun q p =>
    if q.1 = p.1 ∧ q.2 = Fin.last length ∧ p.2 = 0 then z q.1 else 0

/-- Every finite physical vector is an exact stationary word trace with a
boundary. All vectors at a given length use the same letter matrices. -/
theorem werner_word_readout_exact {σ : Type*} [Fintype σ] [DecidableEq σ]
    (n : ℕ) (z : (Fin n → σ) → ℂ) (x : Fin n → σ) :
    (wernerWordReadoutBoundary n z *
      wernerMpsWordProduct (wernerWordReadoutLetter n) n x).trace = z x := by
  classical
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]
  let finish : WernerWordReadout σ n := (x,Fin.last n)
  let start : WernerWordReadout σ n := (x,0)
  have hsupport (q p : WernerWordReadout σ n) :
      wernerWordReadoutBoundary n z q p *
        wernerMpsWordProduct (wernerWordReadoutLetter n) n x p q =
          if q = finish ∧ p = start then z x else 0 := by
    rw [werner_word_readout_product]
    by_cases h : q.1 = p.1 ∧ q.2 = Fin.last n ∧ p.2 = 0
    · obtain ⟨hw, hq, hp⟩ := h
      have hwords :
          (∀ j : Fin n, ∃ i : Fin n, i.val = p.2.val+j.val ∧ p.1 i = x j) ↔ p.1 = x := by
        constructor
        · intro h
          funext j
          obtain ⟨i, hi, h⟩ := h j
          have hij : i = j := Fin.ext (by simpa [hp] using hi)
          simpa only [hij] using h
        · intro he j
          exact ⟨j, by simp [hp], congrFun he j⟩
      have hclock : q.2.val = p.2.val+n := by simp [hq, hp]
      have hpair : (q = finish ∧ p = start) ↔ p.1 = x := by
        constructor
        · exact fun he => congrArg Prod.fst he.2
        · exact fun he => ⟨Prod.ext (hw.trans he) hq, Prod.ext he hp⟩
      have hproduct :
          (p.1 = q.1 ∧ q.2.val = p.2.val+n ∧
            ∀ j : Fin n, ∃ i : Fin n, i.val = p.2.val+j.val ∧ p.1 i = x j) ↔ p.1 = x :=
        ⟨fun h => hwords.mp h.2.2, fun h => ⟨hw.symm, hclock, hwords.mpr h⟩⟩
      have hboundary : q.1 = p.1 ∧ q.2 = Fin.last n ∧ p.2 = 0 := ⟨hw,hq,hp⟩
      simp only [wernerWordReadoutBoundary, Matrix.of_apply, ite_eq_left hboundary]
      by_cases he : p.1 = x
      · rw [ite_eq_left (hproduct.mpr he), ite_eq_left (hpair.mpr he), mul_one, hw, he]
      · rw [ite_eq_right (mt hproduct.mp he), ite_eq_right (mt hpair.mp he), mul_zero]
    · have hpair : ¬ (q = finish ∧ p = start) := by
        rintro ⟨rfl,rfl⟩
        exact h ⟨rfl,rfl,rfl⟩
      simp [wernerWordReadoutBoundary, h, hpair]
  simp_rw [hsupport]
  rw [Finset.sum_eq_single finish]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem werner_mps_trace_expand_words {σ α β : Type*} [Fintype σ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (w : σ → ℂ) (A : σ → Matrix α α ℂ) (C : σ → Matrix β β ℂ)
    (n : ℕ) (L : Matrix α α ℂ) (R : Matrix β β ℂ) :
    wernerMpsTraceExpand w A C n L R =
      ∑ x : Fin n → σ, (∏ i, w (x i)) *
        ((L * wernerMpsWordProduct A n x).trace * (R * wernerMpsWordProduct C n x).trace) := by
  induction n generalizing L R with
  | zero =>
    simp [wernerMpsTraceExpand, wernerMpsWordProduct]
  | succ n ih =>
    let e : σ × (Fin n → σ) ≃ (Fin (n+1) → σ) := Fin.consEquiv (fun _ => σ)
    have he (f : (Fin (n+1) → σ) → ℂ) :
        (∑ x, f x) = ∑ p : σ × (Fin n → σ), f (e p) :=
      (Fintype.sum_equiv e (fun p => f (e p)) f (by intro p; rfl)).symm
    rw [wernerMpsTraceExpand, he, Fintype.sum_prod_type]
    simp_rw [ih, Finset.mul_sum]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, wernerMpsWordProduct, ← mul_assoc]

private theorem werner_mps_word_relabel {σ τ κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : τ → Matrix κ κ ℂ) (f : σ → τ) {n : ℕ} (x : Fin n → σ) :
    wernerMpsWordProduct (fun a => A (f a)) n x = wernerMpsWordProduct A n (fun i => f (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wernerMpsWordProduct, ih]

private theorem werner_mps_word_kronecker {σ α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : σ → Matrix α α ℂ) (C : σ → Matrix β β ℂ) {n : ℕ} (x : Fin n → σ) :
    wernerMpsWordProduct (fun a => A a ⊗ₖ C a) n x =
      wernerMpsWordProduct A n x ⊗ₖ wernerMpsWordProduct C n x := by
  induction n with
  | zero => simp [wernerMpsWordProduct]
  | succ n ih => simp [wernerMpsWordProduct, ih, Matrix.mul_kronecker_mul]

private theorem werner_mps_word_conj {σ κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : σ → Matrix κ κ ℂ) {n : ℕ} (x : Fin n → σ) :
    wernerMpsWordProduct (fun a => (A a).map (starRingEnd ℂ)) n x =
      (wernerMpsWordProduct A n x).map (starRingEnd ℂ) := by
  induction n with
  | zero => simp [wernerMpsWordProduct]
  | succ n ih => simp [wernerMpsWordProduct, ih, Matrix.map_mul]

/-- Physical tensor written on the two full physical words of each party. -/
noncomputable def wernerMpsPhysicalTensor {σ : Type*}
    (B : Matrix (σ × σ) (σ × σ) ℝ) (n : ℕ) :
    Matrix ((Fin n → σ) × (Fin n → σ)) ((Fin n → σ) × (Fin n → σ)) ℝ :=
  Matrix.of fun p q => ∏ i, B (p.1 i,p.2 i) (q.1 i,q.2 i)

/-- The stationary transfer on four virtual factors with physical kernel B. -/
noncomputable def wernerMpsQuarticTransfer {σ κ : Type*} [Fintype σ]
    (B : Matrix (σ × σ) (σ × σ) ℝ) (A C D G : σ → Matrix κ κ ℂ) :
    Matrix ((κ × κ) × (κ × κ)) ((κ × κ) × (κ × κ)) ℂ :=
  ∑ p : (σ × σ) × (σ × σ), (B p.1 p.2 : ℂ) •
    ((A p.1.1 ⊗ₖ C p.1.2) ⊗ₖ (D p.2.1 ⊗ₖ G p.2.2))

private theorem werner_mps_four_words_sum {σ R : Type*} [Fintype σ] [AddCommMonoid R]
    (n : ℕ) (f : (Fin n → (σ × σ) × (σ × σ)) → R) :
    (∑ x, f x) = ∑ p : (Fin n → σ) × (Fin n → σ), ∑ q : (Fin n → σ) × (Fin n → σ),
      f (fun i => ((p.1 i,p.2 i),(q.1 i,q.2 i))) := by
  let e : (((Fin n → σ) × (Fin n → σ)) × ((Fin n → σ) × (Fin n → σ))) ≃
      (Fin n → (σ × σ) × (σ × σ)) :=
    { toFun := fun p i => ((p.1.1 i,p.1.2 i),(p.2.1 i,p.2.2 i))
      invFun := fun x => ((fun i => (x i).1.1,fun i => (x i).1.2),
        (fun i => (x i).2.1,fun i => (x i).2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p, f (e p) := (Fintype.sum_equiv e (fun p => f (e p)) f (by intro p; rfl)).symm
    _ = _ := Fintype.sum_prod_type (fun p => f (e p))

/-- The same stationary transfer power computes the entire weighted physical
contraction, with the virtual boundary kept on every factor. -/
theorem werner_mps_quartic_transfer_boundary {σ κ : Type*} [Fintype σ]
    [Fintype κ] [DecidableEq κ]
    (B : Matrix (σ × σ) (σ × σ) ℝ) (A C D G : σ → Matrix κ κ ℂ)
    (L₁ L₂ L₃ L₄ : Matrix κ κ ℂ) (n : ℕ) :
    (((L₁ ⊗ₖ L₂) ⊗ₖ (L₃ ⊗ₖ L₄)) * (wernerMpsQuarticTransfer B A C D G)^n).trace =
      ∑ p : (Fin n → σ) × (Fin n → σ), ∑ q : (Fin n → σ) × (Fin n → σ),
        (wernerMpsPhysicalTensor B n p q : ℂ) *
          ((L₁ * wernerMpsWordProduct A n p.1).trace *
           (L₂ * wernerMpsWordProduct C n p.2).trace *
           (L₃ * wernerMpsWordProduct D n q.1).trace *
           (L₄ * wernerMpsWordProduct G n q.2).trace) := by
  unfold wernerMpsQuarticTransfer
  rw [werner_mps_transfer_trace, werner_mps_trace_expand_words, werner_mps_four_words_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [wernerMpsPhysicalTensor, Matrix.of_apply, werner_mps_word_kronecker,
    werner_mps_word_relabel, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.ofReal_prod]
  ring

/-- Stationary boundary transfer for the bilinear phase quartic. -/
theorem werner_mps_phase_quartic_transfer {σ κ : Type*} [Fintype σ]
    [Fintype κ] [DecidableEq κ]
    (B : Matrix (σ × σ) (σ × σ) ℝ) (A : σ → Matrix κ κ ℂ)
    (L : Matrix κ κ ℂ) (n : ℕ) :
    (((L ⊗ₖ L) ⊗ₖ (L ⊗ₖ L)) * (wernerMpsQuarticTransfer B A A A A)^n).trace =
      wernerPhysicalPhaseQuartic (wernerMpsPhysicalTensor B n)
        (fun x => (L * wernerMpsWordProduct A n x).trace) := by
  rw [werner_mps_quartic_transfer_boundary]
  unfold wernerPhysicalPhaseQuartic
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private theorem werner_mps_conj_boundary {σ κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : σ → Matrix κ κ ℂ) (L : Matrix κ κ ℂ) {n : ℕ} (x : Fin n → σ) :
    ((L.map (starRingEnd ℂ) * wernerMpsWordProduct (fun a => (A a).map (starRingEnd ℂ)) n x)).trace =
      star ((L * wernerMpsWordProduct A n x).trace) := by
  rw [werner_mps_word_conj, ← Matrix.map_mul]
  exact (AddMonoidHom.map_trace (starRingEnd ℂ) _).symm



/-- The transfer that pairs two virtual representations along one
physical word. Conjugate the first representation for an overlap. -/
noncomputable def wernerMpsPairedTransfer {σ α β : Type*} [Fintype σ]
    (A : σ → Matrix α α ℂ) (B : σ → Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  ∑ a, A a ⊗ₖ B a

/-- A power of the single-party overlap transfer evaluates the full
physical overlap with arbitrary virtual boundaries. -/
theorem werner_mps_overlap_transfer_trace {σ α β : Type*} [Fintype σ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : σ → Matrix α α ℂ) (C : σ → Matrix β β ℂ)
    (L : Matrix α α ℂ) (R : Matrix β β ℂ) (n : ℕ) :
    let Ac := fun a => (A a).map (starRingEnd ℂ)
    (((L.map (starRingEnd ℂ) ⊗ₖ R) * (wernerMpsPairedTransfer Ac C)^n).trace) =
      ∑ x : Fin n → σ, star ((L * wernerMpsWordProduct A n x).trace) *
        (R * wernerMpsWordProduct C n x).trace := by
  dsimp only
  unfold wernerMpsPairedTransfer
  have h := werner_mps_transfer_trace (fun _ : σ => (1 : ℂ))
    (fun a => (A a).map (starRingEnd ℂ)) C n (L.map (starRingEnd ℂ)) R
  rw [werner_mps_trace_expand_words] at h
  simpa only [one_smul, Finset.prod_const_one, one_mul, werner_mps_conj_boundary] using h

private theorem werner_mps_local_pair_sum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (t : ℝ) (a b c d : σ → ℂ) :
    (∑ p : σ × σ, ∑ q : σ × σ,
      (oneCopyCoefficient t p.1 p.2 q.1 q.2 : ℂ) *
        ((a p.1*b p.2)*(c q.1*d q.2))) =
      (∑ i, a i*c i)*(∑ j, b j*d j) -
        (t : ℂ)*((∑ i, a i*b i)*(∑ j, c j*d j)) := by
  classical
  let X := fun p : σ × σ => a p.1*b p.2
  let Y := fun q : σ × σ => c q.1*d q.2
  let DX := fun p : σ × σ => if p.1 = p.2 then X p else 0
  let DY := fun q : σ × σ => if q.1 = q.2 then Y q else 0
  have hterm (p q : σ × σ) :
      (oneCopyCoefficient t p.1 p.2 q.1 q.2 : ℂ) * (X p*Y q) =
        (if p = q then X p*Y q else 0) - (t : ℂ)*(DX p*DY q) := by
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,l⟩
    by_cases hij : i = j <;> by_cases hkl : k = l <;> by_cases hid : i = k ∧ j = l <;>
      simp [oneCopyCoefficient, Prod.mk.injEq, hij, hkl, hid, DX, DY] <;>
      (try split_ifs) <;> (try simp) <;> ring
  have hdiag :
      (∑ p : σ × σ, ∑ q : σ × σ, if p = q then X p*Y q else 0) =
        (∑ i, a i*c i)*(∑ j, b j*d j) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [X,Y]
    ring
  have hbX : (∑ p, DX p) = ∑ i, a i*b i := by
    rw [Fintype.sum_prod_type]
    simp [DX, X]
  have hbY : (∑ q, DY q) = ∑ j, c j*d j := by
    rw [Fintype.sum_prod_type]
    simp [DY, Y]
  have hbell :
      (∑ p, ∑ q, (t : ℂ)*(DX p*DY q)) =
        (t : ℂ)*((∑ i, a i*b i)*(∑ j, c j*d j)) := by
    rw [← hbX, ← hbY]
    calc
      _ = ∑ p, (t : ℂ)*(DX p*(∑ q, DY q)) := by simp only [Finset.mul_sum]
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]
  change (∑ p : σ × σ, ∑ q : σ × σ,
      (oneCopyCoefficient t p.1 p.2 q.1 q.2 : ℂ) * (X p*Y q)) = _
  simp only [hterm, Finset.sum_sub_distrib, hdiag, hbell]

/-- The signed four-leg transfer is the two single-party overlaps,
with the middle factors exchanged, minus the paired Bell transfer. -/
theorem werner_mps_polarized_transfer_split {σ κ : Type*} [Fintype σ] [DecidableEq σ]
    (t : ℝ) (A B C D : σ → Matrix κ κ ℂ) :
    let K : Matrix (σ × σ) (σ × σ) ℝ :=
      Matrix.of fun p q => oneCopyCoefficient t p.1 p.2 q.1 q.2
    let relabel := fun p : (κ × κ) × (κ × κ) =>
      ((p.1.1,p.2.1),(p.1.2,p.2.2))
    wernerMpsQuarticTransfer K A B C D =
      ((wernerMpsPairedTransfer A C) ⊗ₖ (wernerMpsPairedTransfer B D)).submatrix
          relabel relabel -
        (t : ℂ) • ((wernerMpsPairedTransfer A B) ⊗ₖ (wernerMpsPairedTransfer C D)) := by
  dsimp only
  ext p q
  simp only [wernerMpsQuarticTransfer, wernerMpsPairedTransfer, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, Matrix.sub_apply]
  rw [Fintype.sum_prod_type]
  exact werner_mps_local_pair_sum t (fun i => A i p.1.1 q.1.1)
    (fun i => B i p.1.2 q.1.2) (fun i => C i p.2.1 q.2.1) (fun i => D i p.2.2 q.2.2)

/-- A vanishing power of the overlap term gives an exact finite
factorization of the eigenvalue equation, in any matrix ring. -/
theorem werner_nilpotent_overlap_factor {R : Type*} [Ring R]
    (x y : R) (n : ℕ) (h : x^n = 0) :
    (∑ j ∈ Finset.range n, x^j) * (1-x+y) =
      1 + (∑ j ∈ Finset.range n, x^j) * y := by
  have hg (k : ℕ) : (∑ j ∈ Finset.range k, x^j) * (1-x) = 1-x^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  rw [mul_add, hg, h, sub_zero]

/-- The two-component resolvent estimate of a square-zero operator.
The identity isolates the sharp root of the perturbation bound. -/
theorem werner_square_zero_resolvent_identity (r c s u v : ℝ) :
    r^4*(u^2+v^2) - c^2*((r*u+s*v)^2+(r*v)^2) =
      (r^2-c*(c+s))*(r^2*(u^2+v^2)+c*s*v^2) +
        c*s*(r*u-c*v)^2 := by ring

/-- A square-zero transfer with a perturbation of norm at most c
has squared radius at most c(c+s), where s bounds the nilpotent part. -/
theorem werner_square_zero_radius_bound (r c s u v : ℝ)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hinput : u^2+v^2 ≤ c^2)
    (hres : r^4 ≤ (r*u+s*v)^2+(r*v)^2) :
    r^2 ≤ c*(c+s) := by
  by_contra! hbad
  have hrp : 0 < r := by
    by_contra! hn
    have he : r = 0 := le_antisymm hn hr
    subst r
    exact (not_lt_of_ge (mul_nonneg hc (add_nonneg hc hs))) (by simpa using hbad)
  have huv : 0 < u^2+v^2 := by
    by_contra! h
    have hu : u = 0 := by nlinarith only [h, sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith only [h, sq_nonneg u, sq_nonneg v]
    have hpow : 0 < r^4 := pow_pos hrp 4
    simp [hu,hv] at hres
    linarith only [hpow,hres]
  have hpos : 0 < (r^2-c*(c+s))*(r^2*(u^2+v^2)+c*s*v^2) := by
    apply mul_pos (sub_pos.mpr hbad)
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hrp) huv) (by positivity)
  have hsq : 0 ≤ c*s*(r*u-c*v)^2 := by positivity
  have ht := werner_square_zero_resolvent_identity r c s u v
  have hl := mul_le_mul_of_nonneg_left hinput (pow_nonneg hr 4)
  have hh := mul_le_mul_of_nonneg_left hres (sq_nonneg c)
  nlinarith only [hpos,hsq,ht,hl,hh]

/-- Exponential averaging with a finite probability distribution,
as used for the antisymmetric swap count of a stationary process. -/
theorem werner_swap_count_exp_bound {α : Type*} [Fintype α]
    (p x : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
    Real.exp (∑ i, p i*x i) ≤ ∑ i, p i*Real.exp (x i) := by
  let m := ∑ i, p i*x i
  have h (i : α) :
      p i*(1+x i-m) ≤ p i*(Real.exp (x i) / Real.exp m) := by
    rw [← Real.exp_sub]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [Real.add_one_le_exp (x i-m)] :
        1+x i-m ≤ Real.exp (x i-m)) (hp i)
  have hsum : (∑ i, p i*(1+x i-m)) ≤ ∑ i, p i*(Real.exp (x i)/Real.exp m) :=
    Finset.sum_le_sum (fun i _ => h i)
  have hl : (∑ i, p i*(1+x i-m)) = 1 := by
    calc
      _ = (∑ i, p i) + (∑ i, p i*x i) - (∑ i, p i)*m := by
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          mul_one, Finset.sum_mul]
      _ = 1 := by
        rw [hn]
        change 1+m-1*m = 1
        ring
  have hh : (∑ i, p i*(Real.exp (x i) / Real.exp m)) =
      (∑ i, p i*Real.exp (x i)) / Real.exp m := by
    simp only [mul_div_assoc, Finset.sum_div]
  rw [hl, hh] at hsum
  have hret := (le_div_iff₀ (Real.exp_pos m)).1 hsum
  simpa only [one_mul] using hret

/-- The fixed candidate lies exactly one Bell coefficient above
the sharp square-zero threshold, with a uniform diagonal reserve. -/
theorem fixed_werner_square_zero_budget :
    (1-fixedWernerParameter)^2 =
      fixedWernerParameter*(1+fixedWernerParameter) - (1/2 : ℝ)^256 ∧
    (1/7 : ℝ) ≤ (1-fixedWernerParameter)^2 * fixedWernerParameter := by
  constructor
  · unfold fixedWernerParameter
    ring
  · norm_num [fixedWernerParameter]


/-- The Bell inverse can be truncated at any return length, with
an exact noncommutative remainder. -/
theorem werner_feedback_partial_sum {R : Type*} [Ring R]
    (T J x y : R) (n : ℕ) (h : y+J*y=x) :
    T*y = T*(∑ j ∈ Finset.range n, (-J)^j)*x + T*(-J)^n*y := by
  have hy : x+(-J)*y=y := by
    rw [← h]
    noncomm_ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    symm
    calc
      _ = T*(∑ j ∈ Finset.range n, (-J)^j)*x + T*(-J)^n*(x+(-J)*y) := by
        noncomm_ring
      _ = _ := by rw [hy, ← ih]

/-- With the identity return absent, the first Bell return and a
second-order remainder give the complete feedback equation. -/
theorem werner_feedback_two_step {R : Type*} [Ring R]
    (T J x y : R) (h : y+J*y=x) (hT : T*x=0) :
    T*y = -(T*J*x)+T*J*J*y := by
  have hp := werner_feedback_partial_sum T J x y 2 h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
    pow_one, zero_add, pow_two] at hp
  calc
    _ = T*(1+(-J))*x + T*((-J)*(-J))*y := hp
    _ = T*x - T*J*x + T*J*J*y := by noncomm_ring
    _ = _ := by rw [hT, zero_sub]

private theorem werner_feedback_div_le (a b d e : ℝ)
    (hab : a ≤ b) (hb : 0 ≤ b) (hd : 0 < d) (hde : d ≤ e) :
    a/e ≤ b/d := by
  exact (div_le_div_of_nonneg_right hab (hd.le.trans hde)).trans
    (div_le_div_of_nonneg_left hb hd hde)

/-- The real Choi coefficient on the three matching clock labels. -/
noncomputable def wernerMatchedChoiCoefficient (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j then 1 - (t : ℂ) else 1

set_option maxHeartbeats 1500000 in
/-- A positive majorant of both signs must pay the sum of the signed
Choi eigenvalue magnitudes on the three matched labels. -/
theorem werner_cp_envelope_three_diag_trace (t : ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hp : (B + wernerMatchedChoiCoefficient t).PosSemidef)
    (hm : (B - wernerMatchedChoiCoefficient t).PosSemidef) :
    3+t ≤ (B 0 0).re+(B 1 1).re+(B 2 2).re := by
  let Q := wernerMatchedChoiCoefficient t
  let u : Fin 3 → ℂ := ![1,1,1]
  let v : Fin 3 → ℂ := ![1,-1,0]
  let w : Fin 3 → ℂ := ![1,1,-2]
  let energy (M : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) : ℝ :=
    (star x ⬝ᵥ (M *ᵥ x)).re
  have hu : 0 ≤ energy (B-Q) u := (Complex.nonneg_iff.mp (hm.dotProduct_mulVec_nonneg u)).1
  have hv : 0 ≤ energy (B+Q) v := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).1
  have hw : 0 ≤ energy (B+Q) w := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg w)).1
  have hsum : energy (B-Q) u/3+energy (B+Q) v/2+energy (B+Q) w/6 =
      (B 0 0).re+(B 1 1).re+(B 2 2).re-(3+t) := by
    simp [energy,u,v,w,Q,wernerMatchedChoiCoefficient,dotProduct,Matrix.mulVec,
      Fin.sum_univ_three,Pi.star_apply,Complex.mul_re] <;> ring
  linarith only [hu,hv,hw,hsum]

/-- Domination of both signs pairs any two diagonal weights against
the unchanged coherence between two distinct matching labels. -/
theorem werner_cp_envelope_three_offdiag_product (t : ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hp : (B + wernerMatchedChoiCoefficient t).PosSemidef)
    (hm : (B - wernerMatchedChoiCoefficient t).PosSemidef)
    (i j : Fin 3) (hij : i ≠ j) :
    1 ≤ (B i i).re*(B j j).re := by
  let Q := wernerMatchedChoiCoefficient t
  let a := (B i i).re
  let b := (B j j).re
  have hb : 0 ≤ b := by
    have hpj := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := j))).1
    have hmj := (Complex.nonneg_iff.mp (hm.diag_nonneg (i := j))).1
    simp only [Matrix.add_apply,Matrix.sub_apply,Complex.add_re,Complex.sub_re] at hpj hmj
    dsimp [b]
    linarith only [hpj,hmj]
  have hQij : Q i j = 1 := by simp [Q,wernerMatchedChoiCoefficient,hij]
  have hQji : Q j i = 1 := by simp [Q,wernerMatchedChoiCoefficient,Ne.symm hij]
  have htest (r s : ℝ) : 0 ≤ a*r^2+b*s^2+2*r*s := by
    let x : Fin 3 → ℂ := Pi.single i (r : ℂ)
    let y : Fin 3 → ℂ := Pi.single j (s : ℂ)
    have he (D : Matrix (Fin 3) (Fin 3) ℂ) (k l : Fin 3) (u v : ℝ) :
        (star (Pi.single k (u : ℂ)) ⬝ᵥ (D *ᵥ Pi.single l (v : ℂ))).re =
          u*(D k l).re*v := by
      classical
      simp [dotProduct,Matrix.mulVec,Pi.single_apply,Pi.star_apply,Complex.mul_re,
        apply_ite] <;> ring
    have hcalc :
        (star (x+y) ⬝ᵥ ((B+Q) *ᵥ (x+y))).re +
          (star (x-y) ⬝ᵥ ((B-Q) *ᵥ (x-y))).re =
          2*(a*r^2+b*s^2+2*r*s) := by
      simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_sub,
        star_add,star_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
        Complex.add_re,Complex.sub_re]
      dsimp only [x,y,a,b]
      rw [he B i i r r,he B j j s s,he B i j r s,he B j i s r,
        he Q i i r r,he Q j j s s,he Q i j r s,he Q j i s r,hQij,hQji]
      simp <;> ring
    have hpp := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (x+y))).1
    have hmm := (Complex.nonneg_iff.mp (hm.dotProduct_mulVec_nonneg (x-y))).1
    linarith only [hcalc,hpp,hmm]
  by_cases hb0 : b = 0
  · have h := htest 1 (-(a+1))
    rw [hb0] at h
    norm_num at h
    linarith [htest 1 0]
  · have h := htest b (-1)
    have h' : 0 ≤ b*(a*b-1) := by nlinarith only [h]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (lt_of_le_of_ne hb (Ne.symm hb0)))

/-- Even the optimal joint majorant has an expanding stage cycle
for the length-96 pair of balanced clocks. -/
theorem werner_cp_envelope_balanced_cycle (t a b c d e : ℝ)
    (ht : 1/3 ≤ t) (ht' : t ≤ 67/200)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1-t ≤ c)
    (hd : t ≤ d) (he : t ≤ e) (htrace : 3+t ≤ a+b+c)
    (hab : 1 ≤ a*b) (hac : 1 ≤ a*c) (hbc : 1 ≤ b*c) :
    1 < (a*b*c)^31*c*d*e := by
  have hc0 : 0 ≤ c := (by linarith : 0 ≤ 1-t).trans hc
  have hpa : a ≤ a*b*c := by
    simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left hbc ha
  have hpb : b ≤ a*b*c := by
    calc
      b = b*1 := by ring
      _ ≤ b*(a*c) := mul_le_mul_of_nonneg_left hac hb
      _ = _ := by ring
  have hpc : c ≤ a*b*c := by
    simpa using mul_le_mul_of_nonneg_right hab hc0
  have hprod : (10/9 : ℝ) ≤ a*b*c := by linarith only [hpa,hpb,hpc,htrace,ht]
  have hcp : (133/200 : ℝ) ≤ c := by linarith only [ht',hc]
  have hdp : (1/3 : ℝ) ≤ d := ht.trans hd
  have hep : (1/3 : ℝ) ≤ e := ht.trans he
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10/9) hprod 31
  calc
    _ < (10/9 : ℝ)^31*(133/200)*(1/3)*(1/3) := by norm_num
    _ ≤ _ := mul_le_mul
      (mul_le_mul (mul_le_mul hp hcp (by positivity) (by positivity)) hdp
        (by positivity) (by positivity)) hep
      (by positivity) (by positivity)


/-- The balanced clock construction gives an expanding cycle for
every fixed majorant block size. Here n+1 is the block size. -/
theorem werner_cp_envelope_fixed_block_budget (t : ℝ)
    (ht : 1/3 ≤ t) (ht' : t ≤ 67/200) (n : ℕ) :
    1 < (10/9 : ℝ)^(32*n+31)*t^2*(1-t)^(3*n+1) := by
  have hk : (133/200 : ℝ) ≤ 1-t := by linarith only [ht']
  have hk0 : 0 ≤ 1-t := (by norm_num : (0 : ℝ) ≤ 133/200).trans hk
  have ht2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3) ht 2
  have hbase : 1 < (10/9 : ℝ)^31*t^2*(1-t) := by
    calc
      _ < (10/9 : ℝ)^31*(1/3)^2*(133/200) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by positivity)) hk
        (by positivity) (by positivity)
  have hratio : 1 ≤ (10/9 : ℝ)^32*(1-t)^3 := by
    calc
      _ ≤ (10/9 : ℝ)^32*(133/200)^3 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hk 3)
        (by positivity)
  have hpow : 1 ≤ ((10/9 : ℝ)^32*(1-t)^3)^n := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hratio n
  calc
    _ < (10/9 : ℝ)^31*t^2*(1-t) := hbase
    _ ≤ ((10/9 : ℝ)^31*t^2*(1-t))*((10/9 : ℝ)^32*(1-t)^3)^n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [pow_add, pow_mul, pow_add, pow_mul, mul_pow]; ring


/-- Expanding the squared intertwining defects gives the exact
crossed Gram terms before the Perron functional is applied. -/
theorem werner_twist_intertwining_gram {ι R : Type*} [Fintype ι] [Ring R] [StarRing R]
    (V W : ι → R) (X Y : R) :
    (∑ i, (V i*X-Y*W i)*star (V i*X-Y*W i)) =
      (∑ i, V i*(X*star X)*star (V i)) +
      Y*(∑ i, W i*star (W i))*star Y -
      (∑ i, V i*X*star (W i))*star Y -
      Y*star (∑ i, V i*X*star (W i)) := by
  calc
    _ = ∑ i, (V i*(X*star X)*star (V i)+Y*(W i*star (W i))*star Y -
        (V i*X*star (W i))*star Y - Y*star (V i*X*star (W i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [star_sub,star_mul,star_star]
      noncomm_ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,star_sum]

/-- Once the right Kraus row is unital, the positive defect of a
normalized eigenmatrix is the difference of its two squared energies. -/
theorem werner_twist_intertwining_defect {ι R : Type*} [Fintype ι] [Ring R] [StarRing R]
    (V W : ι → R) (X Y : R) (f : R →+ ℝ)
    (hstat : f (∑ i, V i*(X*star X)*star (V i)) = f (X*star X))
    (hunital : (∑ i, W i*star (W i)) = 1)
    (heig : (∑ i, V i*X*star (W i)) = Y) :
    (∑ i, f ((V i*X-Y*W i)*star (V i*X-Y*W i))) =
      f (X*star X)-f (Y*star Y) := by
  rw [← map_sum, werner_twist_intertwining_gram, hunital, heig, mul_one]
  simp only [map_add,map_sub,hstat]
  ring

/-- Orthogonality with respect to bounded positive word weights
limits the unweighted coherence, uniformly in the number of words. -/
theorem werner_twist_weighted_zero_bound {ι : Type*} [Fintype ι]
    (x y : ι → ℂ) (w : ι → ℝ) (lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hw : ∀ i, lo ≤ w i ∧ w i ≤ hi)
    (hzero : (∑ i, (w i : ℂ)*(star (x i)*y i)) = 0) :
    Complex.normSq (∑ i, star (x i)*y i) ≤
      ((hi-lo)/(hi+lo))^2 *
        ((∑ i, Complex.normSq (x i))*(∑ i, Complex.normSq (y i))) := by
  let d := (hi-lo)/(hi+lo)
  let c (i : ι) := (hi+lo-2*w i)/(hi+lo)
  have hpos : 0 < hi+lo := by linarith only [hlo,hhi]
  have hc (i : ι) : |c i| ≤ d := by
    dsimp only [c,d]
    rw [abs_div,abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    have hh := hw i
    apply abs_le.mpr
    constructor <;> linarith only [hh.1,hh.2]
  have hcoef (i : ι) : c i = 1-(2/(hi+lo))*w i := by
    dsimp only [c]
    field_simp [hpos.ne']
  have hinner : (∑ i, star (x i)*y i) = ∑ i, star (x i)*((c i : ℂ)*y i) := by
    symm
    calc
      _ = ∑ i, ((star (x i)*y i)-(((2/(hi+lo) : ℝ) : ℂ)*
            ((w i : ℂ)*(star (x i)*y i)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoef,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,hzero,mul_zero,sub_zero]
  have hterm (i : ι) :
      Complex.normSq ((c i : ℂ)*y i) ≤ d^2*Complex.normSq (y i) := by
    rw [Complex.normSq_mul,Complex.normSq_ofReal]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    calc
      c i * c i = |c i|^2 := by rw [sq_abs, pow_two]
      _ ≤ d^2 := pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
  calc
    _ ≤ (∑ i, Complex.normSq (x i))*(∑ i, Complex.normSq ((c i : ℂ)*y i)) := by
      rw [hinner]
      simpa only [Complex.star_def,Complex.normSq_conj] using
        werner_pair_sum_sq_le (fun i => star (x i)) (fun i => (c i : ℂ)*y i)
    _ ≤ (∑ i, Complex.normSq (x i))*(∑ i, d^2*Complex.normSq (y i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i)
        (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring


/-- With weighted cancellation, centering the weights against the actual
squared amplitudes can improve the uniform weighted-zero bound. -/
theorem werner_twist_reciprocal_moment_bound {ι : Type*} [Fintype ι]
    (x y : ι → ℂ) (w : ι → ℝ)
    (hzero : (∑ i, (w i : ℂ) * (x i * y i)) = 0)
    (hsecond : 0 < ∑ i, (w i)^2 * Complex.normSq (y i)) :
    Complex.normSq (∑ i, x i * y i) *
          (∑ i, (w i)^2 * Complex.normSq (y i)) +
        (∑ i, Complex.normSq (x i)) * (∑ i, w i * Complex.normSq (y i))^2 ≤
      (∑ i, Complex.normSq (x i)) * (∑ i, Complex.normSq (y i)) *
        (∑ i, (w i)^2 * Complex.normSq (y i)) := by
  let m₁ := ∑ i, w i * Complex.normSq (y i)
  let m₂ := ∑ i, (w i)^2 * Complex.normSq (y i)
  let c := m₁ / m₂
  have hm₂ : 0 < m₂ := hsecond
  have hcenter : (∑ i, x i * y i) =
      ∑ i, x i * (((1 - c*w i : ℝ) : ℂ) * y i) := by
    symm
    calc
      _ = ∑ i, (x i * y i - (c : ℂ) * ((w i : ℂ) * (x i*y i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
  have henergy :
      (∑ i, Complex.normSq (((1 - c*w i : ℝ) : ℂ) * y i)) =
        (∑ i, Complex.normSq (y i)) - (2*c)*m₁ + c^2*m₂ := by
    calc
      _ = ∑ i, (Complex.normSq (y i) -
          (2*c)*(w i*Complex.normSq (y i)) + c^2*((w i)^2*Complex.normSq (y i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.normSq_mul, Complex.normSq_ofReal]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, m₁, m₂]
  have hcs := werner_pair_sum_sq_le x (fun i => (((1 - c*w i : ℝ) : ℂ) * y i))
  rw [← hcenter, henergy] at hcs
  have hres :
      ((∑ i, Complex.normSq (y i)) - (2*c)*m₁ + c^2*m₂) * m₂ =
        (∑ i, Complex.normSq (y i)) * m₂ - m₁^2 := by
    dsimp only [c]
    field_simp [hm₂.ne']
    <;> ring
  have hmul := mul_le_mul_of_nonneg_right hcs hm₂.le
  rw [mul_assoc (∑ i, Complex.normSq (x i)), hres, mul_sub, ← mul_assoc] at hmul
  exact (le_sub_iff_add_le).mp hmul



/-- Taking equal roots cannot increase the ratio of deficits from one,
in cross-multiplied form. -/
theorem werner_relative_gap_power_bound {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (n : ℕ) :
    (1 - y) * (1 - x ^ n) ≤ (1 - x) * (1 - y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy n
    have hstep : 0 ≤ (1 - x) * (1 - y) * (y ^ n - x ^ n) :=
      mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hxy.trans hy)) (sub_nonneg.mpr hy))
        (sub_nonneg.mpr hpow)
    simp only [pow_succ]
    apply sub_nonneg.mp
    convert add_nonneg (sub_nonneg.mpr ih) hstep using 1
    ring


/-- Four diagonal branch weights tensorize, so a fixed multiplicative
loss on all repeat lengths can be removed. -/
theorem werner_four_branch_bound_of_constant (a b c d C : ℝ) (z : ℂ)
    (hdiag : 0 < a*b*c*d)
    (h : ∀ m : ℕ, (Complex.normSq (z^m))^2 ≤ C*(a^m*b^m*c^m*d^m)) :
    (Complex.normSq z)^2 ≤ a*b*c*d := by
  by_contra! hbad
  let x := (Complex.normSq z)^2/(a*b*c*d)
  have hx : 1 < x := (one_lt_div hdiag).2 hbad
  obtain ⟨m, hm⟩ := exists_nat_gt ((C-1)/(x-1))
  have hlarge : C < 1+(m : ℝ)*(x-1) := by
    have hmul := (div_lt_iff₀ (sub_pos.mpr hx)).1 hm
    linarith
  have hBern : 1+(m : ℝ)*(x-1) ≤ x^m := by
    have hb := one_add_mul_le_pow (a := x-1) (by linarith : (-2 : ℝ) ≤ x-1) m
    rwa [show 1+(x-1) = x by ring] at hb
  have hpower : x^m ≤ C := by
    unfold x
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hdiag m)).2
    have htest := h m
    rw [map_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul] at htest
    simpa only [mul_pow] using htest
  exact (not_lt_of_ge hpower) (hlarge.trans_le hBern)

/-- For one Werner copy with orthonormal local branches the rectangle
bound follows from the substochastic overlap square of the two bases.
The threshold is sharp at the swapped pair of identical planes. -/
theorem werner_four_branch_one_copy (t a b c d : ℝ)
    (ht : 0 ≤ t) (hgold : t^2 ≤ 1-t)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hb' : b ≤ 1) (hc' : c ≤ 1)
    (hab : a+b ≤ 1) (hac : a+c ≤ 1)
    (hdb : d+b ≤ 1) (hdc : d+c ≤ 1) :
    (t^2*b*c)^2 ≤ (1-t*a)*(1-t*b)*(1-t*c)*(1-t*d) := by
  let m := max b c
  have hm0 : 0 ≤ m := hb.trans (le_max_left _ _)
  have hm1 : m ≤ 1 := max_le hb' hc'
  have ha : a ≤ 1-m := by
    dsimp [m]
    rcases le_total b c with hbc | hcb
    · rw [max_eq_right hbc]; linarith only [hac]
    · rw [max_eq_left hcb]; linarith only [hab]
  have hd : d ≤ 1-m := by
    dsimp [m]
    rcases le_total b c with hbc | hcb
    · rw [max_eq_right hbc]; linarith only [hdc]
    · rw [max_eq_left hcb]; linarith only [hdb]
  have hκ : 0 ≤ 1-t := (sq_nonneg t).trans hgold
  have htm : 0 ≤ t*m := mul_nonneg ht hm0
  have hL : 0 ≤ 1-t+t*m := add_nonneg hκ htm
  have hR : 0 ≤ 1-t*m := by
    have := mul_le_mul_of_nonneg_left hm1 ht
    linarith only [this, hκ]
  have ha' : 1-t+t*m ≤ 1-t*a := by
    nlinarith only [mul_le_mul_of_nonneg_left ha ht]
  have hd' : 1-t+t*m ≤ 1-t*d := by
    nlinarith only [mul_le_mul_of_nonneg_left hd ht]
  have hb'' : 1-t*m ≤ 1-t*b := by
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left b c : b ≤ m) ht]
  have hc'' : 1-t*m ≤ 1-t*c := by
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_right b c : c ≤ m) ht]
  have hdiag := mul_le_mul ha' hd' hL (hL.trans ha')
  have hcross := mul_le_mul hb'' hc'' hR (hR.trans hb'')
  have hbc : b*c ≤ 1 := by
    simpa using mul_le_mul hb' hc' hc (show (0 : ℝ) ≤ 1 by norm_num)
  have hz : t^2*b*c ≤ (1-t+t*m)*(1-t*m) := by
    have hzκ := (mul_le_mul_of_nonneg_left hbc (sq_nonneg t)).trans
      (by simpa using hgold : t^2*1 ≤ 1-t)
    have hprod := mul_nonneg (sq_nonneg t) (mul_nonneg hm0 (sub_nonneg.mpr hm1))
    nlinarith only [hzκ,hprod]
  calc
    _ ≤ ((1-t+t*m)*(1-t*m))^2 := pow_le_pow_left₀ (by positivity) hz 2
    _ = ((1-t+t*m)*(1-t+t*m))*((1-t*m)*(1-t*m)) := by ring
    _ ≤ ((1-t*a)*(1-t*d))*((1-t*b)*(1-t*c)) :=
      mul_le_mul hdiag hcross (mul_nonneg hR hR) (mul_nonneg (hL.trans ha') (hL.trans hd'))
    _ = _ := by ring

/-- A singlet-rich exact logical Werner output violates the quartic
rectangle test. The five-qubit recurrence can enter this interval. -/
theorem werner_four_branch_logical_violation (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/5) :
    (2*x*(1+x))^2 < (1-x)^4 := by
  have hsum : 2*x*(1+x) ≤ 12/25 := by
    have h := mul_le_mul (show 2*x ≤ (2 : ℝ)/5 by linarith)
      (show 1+x ≤ (6 : ℝ)/5 by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 2/5)
    linarith only [h]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*x*(1+x)) hsum 2
  have hq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4/5)
    (show (4 : ℝ)/5 ≤ 1-x by linarith) 4
  exact hp.trans_lt ((by norm_num : ((12 : ℝ)/25)^2 < (4/5)^4).trans_le hq)

/-- At t=3/5 the positive square root of the physical Werner operator is
proportional to the PPT boundary operator. A five-qubit projection of
the two-level restriction is already past the quartic rectangle bound. -/
theorem werner_four_branch_square_root_obstruction :
    (9/10 : ℝ)*(1+(1/3 : ℝ)^2) = 1 ∧
    2*(9/10 : ℝ)*(1/3) = 3/5 ∧
    ((10*(1/4 : ℝ)^3+6*(1/4)^5)/(1+15*(1/4)^4)) ≤ 1/5 := by
  norm_num


/-- The four diagonal rates pay for a near-square-zero mixed transfer
with a dimension-independent margin at the fixed Werner parameter. -/
theorem werner_four_branch_near_square_zero_budget (t u loss : ℝ)
    (ht : 1/3 ≤ t) (ht' : t ≤ 67/200)
    (hu : 0 ≤ u) (hu' : u ≤ (t+1/32)*(1+t+1/32))
    (hloss : 31/32 ≤ loss) :
    u^2 < (1-t)^4 * Real.exp (t*loss) := by
  have ht0 : 0 ≤ t := by linarith
  have hleft : u ≤ (293/800 : ℝ)*(1093/800) := by
    have hh := mul_le_mul
      (show t+1/32 ≤ (293/800 : ℝ) by linarith)
      (show 1+t+1/32 ≤ (1093/800 : ℝ) by linarith)
      (by positivity : 0 ≤ 1+t+1/32) (by norm_num : (0 : ℝ) ≤ 293/800)
    exact hu'.trans hh
  have hr1 := pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 133/200)
    (show (133/200 : ℝ) ≤ 1-t by linarith) 4
  have htl := mul_le_mul ht hloss
    (by norm_num : (0 : ℝ) ≤ 31/32) ht0
  have hr2 : 1+(1/3 : ℝ)*(31/32) ≤ Real.exp (t*loss) := by
    have hpow := Real.add_one_le_exp (t*loss)
    linarith only [htl,hpow]
  calc
    _ ≤ ((293/800 : ℝ)*(1093/800))^2 := pow_le_pow_left₀ hu hleft 2
    _ < (133/200 : ℝ)^4 * (1+(1/3 : ℝ)*(31/32)) := by norm_num
    _ ≤ _ := mul_le_mul hr1 hr2 (by positivity) (by positivity)

/-- With zero two-step overlap, the four-rate reserve persists through
t = 9/25, beyond the interval needed for the fixed candidate. -/
theorem werner_four_branch_square_zero_cap (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 9/25) :
    t^4*(1+t)^3 < (1-t)^7 := by
  have hm := mul_le_mul (pow_le_pow_left₀ ht ht' 4)
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+t)
      (show 1+t ≤ (34/25 : ℝ) by linarith) 3)
    (by positivity) (by positivity : 0 ≤ (9/25 : ℝ)^4)
  calc
    _ ≤ (9/25 : ℝ)^4*(34/25 : ℝ)^3 := hm
    _ < (16/25 : ℝ)^7 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 7


/-- On a two-step kernel layer, the diagonal block of the overlap
term squares to zero. The projections can be arbitrarily large. -/
theorem werner_even_layer_overlap_square_zero {R : Type*} [Ring R]
    (T P Q : R) (hP : P*P = P) (hQ : Q*Q = Q)
    (hPQ : P*Q = P) (hQP : Q*P = P)
    (hTP : P*T*P = T*P) (hTQ : Q*T*Q = T*Q)
    (h2 : P*T^2*Q = T^2*Q) :
    ((Q-P)*T*(Q-P))^2 = 0 := by
  let E := Q-P
  have hE : E*E = E := by
    dsimp [E]
    calc
      _ = Q*Q-Q*P-P*Q+P*P := by noncomm_ring
      _ = _ := by rw [hQ,hQP,hPQ,hP]; abel
  have hQE : Q*E = E := by dsimp [E]; rw [mul_sub,hQ,hQP]
  have heP : E*P = 0 := by dsimp [E]; rw [sub_mul,hQP,hP,sub_self]
  have heTP : E*T*P = 0 := by
    calc
      _ = E*(P*T*P) := by rw [hTP, mul_assoc]
      _ = (E*P)*T*P := by noncomm_ring
      _ = _ := by rw [heP, zero_mul, zero_mul]
  have hTE : Q*T*E = T*E := by
    calc
      _ = (Q*T*Q)*E := by rw [mul_assoc (Q*T),hQE]
      _ = _ := by rw [hTQ,mul_assoc T,hQE]
  have hT2E : P*T^2*E = T^2*E := by
    calc
      _ = (P*T^2*Q)*E := by rw [mul_assoc (P*T^2),hQE]
      _ = _ := by rw [h2,mul_assoc (T^2),hQE]
  have heT2 : E*T^2*E = 0 := by
    calc
      _ = E*(P*T^2*E) := by rw [hT2E,mul_assoc]
      _ = E*P*T^2*E := by noncomm_ring
      _ = _ := by rw [heP,zero_mul,zero_mul]
  have hET : E*T*E = E*T*Q := by
    dsimp only [E] at ⊢
    rw [mul_sub]
    change E*T*Q-E*T*P = _
    rw [heTP,sub_zero]
  calc
    _ = E*T*E*T*E := by
      change (E*T*E)^2 = _
      calc
        _ = E*T*(E*E)*T*E := by noncomm_ring
        _ = _ := by rw [hE]
    _ = E*T*Q*T*E := by rw [hET]
    _ = E*T*(Q*T*E) := by noncomm_ring
    _ = E*T^2*E := by rw [hTE]; noncomm_ring
    _ = 0 := heT2

/-- Projection of the eigenvalue equation onto a layer removes every
component in the preceding invariant subspace. -/
theorem werner_even_layer_eigen_compression {R : Type*} [Ring R]
    (M P Q v : R) (hP : P*P = P) (hQP : Q*P = P)
    (hv : Q*v = v) (hMP : P*M*P = M*P) :
    (Q-P)*M*((Q-P)*v) = (Q-P)*M*v := by
  have hvanish : (Q-P)*M*P = 0 := by
    calc
      _ = (Q-P)*(P*M*P) := by rw [hMP, mul_assoc]
      _ = ((Q-P)*P)*M*P := by noncomm_ring
      _ = _ := by rw [sub_mul,hQP,hP,sub_self,zero_mul,zero_mul]
  calc
    _ = (Q-P)*M*(Q*v)-((Q-P)*M*P)*v := by noncomm_ring
    _ = _ := by rw [hv,hvanish,zero_mul,sub_zero]

/-- A dimension-independent cap from two-step invariant layers
fits under the four-branch reserve through nilpotency order 2^253. -/
theorem fixed_werner_even_layer_budget (k : ℕ)
    (hk : 0 < k) (hk' : k ≤ 2^253) :
    let t := fixedWernerParameter
    t^2*(1+t)^2 < (1-t)^4*Real.exp (2*t/(k : ℝ)) := by
  let t := fixedWernerParameter
  let κ := 1-t
  let γ : ℝ := (1/2 : ℝ)^256
  change t^2*(1+t)^2 < κ^4*Real.exp (2*t/(k : ℝ))
  obtain ⟨hid, hcap⟩ := fixed_werner_square_zero_budget
  change κ^2 = t*(1+t)-γ at hid
  change (1/7 : ℝ) ≤ κ^2*t at hcap
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hκ : 0 < κ := by norm_num [κ,t,fixedWernerParameter]
  have hγ : 0 ≤ γ := by positivity
  have hm : (k : ℝ)*γ ≤ 1/8 := by
    have h' : (k : ℝ) ≤ (2 : ℝ)^253 := by exact_mod_cast hk'
    calc
      _ ≤ (2 : ℝ)^253*γ := mul_le_mul_of_nonneg_right h' hγ
      _ = _ := by norm_num [γ]
  have hwt : (k : ℝ)*γ < t*κ^2 :=
    hm.trans_lt ((by norm_num : (1/8 : ℝ) < 1/7).trans_le (by rw [mul_comm]; exact hcap))
  have hrate : 2*(γ/κ^2) < 2*t/(k : ℝ) := by
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ (sq_pos_of_pos hκ) hk0).2
    nlinarith only [hwt]
  have hexp : (1+γ/κ^2)^2 ≤ Real.exp (2*(γ/κ^2)) := by
    calc
      _ ≤ (Real.exp (γ/κ^2))^2 := pow_le_pow_left₀ (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp (γ/κ^2)) 2
      _ = _ := by rw [pow_two, ← Real.exp_add, ← two_mul]
  have hr : t^2*(1+t)^2 = κ^4*(1+γ/κ^2)^2 := by
    calc
      _ = (κ^2+γ)^2 := by rw [show κ^2+γ=t*(1+t) by linarith only [hid]]; ring
      _ = _ := by field_simp [hκ.ne']
  rw [hr]
  exact mul_lt_mul_of_pos_left (hexp.trans_lt (Real.exp_lt_exp.mpr hrate))
    (pow_pos hκ 4)


/-- Compress the Bell inverse using an idempotent which contains the range
of the identity term. The last term retains the full leakage of the two-step
Bell move across the projection. -/
theorem werner_feedback_parity_factor {R : Type*} [Ring R]
    (U X P Y : R) (hP : P * P = P) (hU : P * U = U)
    (hY : Y * (1 - X) = 1) :
    (1 - U * Y * (1 - P)) *
      (1 - (P * X^2 * P + U * P + U * X * P + U * Y * ((1 - P) * X^2 * P))) =
      (1 - U * Y) * (1 - P * X^2 * P) := by
  have hres : Y * (1 - X^2) = 1 + X := by
    calc
      _ = (Y * (1 - X)) * (1 + X) := by noncomm_ring
      _ = _ := by rw [hY, one_mul]
  have hcomp : P * (1 - P * X^2 * P) = P - P * X^2 * P := by
    rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, hP]
  have hfeedback :
      Y * (P - P * X^2 * P) = (1 + X) * P + Y * ((1 - P) * X^2 * P) := by
    calc
      _ = (Y * (1 - X^2)) * P + Y * ((1 - P) * X^2 * P) := by noncomm_ring
      _ = _ := by rw [hres]
  have hinner : (1 - U * Y * P) * (1 - P * X^2 * P) =
      1 - (P * X^2 * P + U * P + U * X * P + U * Y * ((1 - P) * X^2 * P)) := by
    rw [sub_mul, one_mul, mul_assoc (U * Y), hcomp, mul_assoc U, hfeedback]
    noncomm_ring
  have hoff : (1 - P) * U = 0 := by rw [sub_mul, one_mul, hU, sub_self]
  have hcross : (U * Y * (1 - P)) * (U * Y * P) = 0 := by
    calc
      _ = (U * Y) * ((1 - P) * U) * Y * P := by noncomm_ring
      _ = _ := by simp [hoff]
  have hsplit : (1 - U * Y * (1 - P)) * (1 - U * Y * P) = 1 - U * Y := by
    calc
      _ = (1 - U * Y) + (U * Y * (1 - P)) * (U * Y * P) := by noncomm_ring
      _ = _ := by rw [hcross, add_zero]
  rw [← hinner, ← mul_assoc, hsplit]

/-- A compressed signed two-step bound with a leakage allowance excludes
a spectral point. The one-step identity return is also allowed on the
projection, so the criterion does not require a square-zero term. -/
theorem werner_feedback_parity_isUnit {R : Type*} [NormedRing R] [NormOneClass R]
    [HasSummableGeomSeries R] (U X P : R) (hP : P * P = P) (hU : P * U = U)
    (hX : ‖X‖ < 1) (hcompress : ‖P * X^2 * P‖ < 1)
    (hbound : ‖P * X^2 * P + U * P + U * X * P‖ +
      ‖U‖ * (1 - ‖X‖)⁻¹ * ‖(1 - P) * X^2 * P‖ < 1) :
    IsUnit (1 - X - U) := by
  let Y : R := ∑' n : ℕ, X^n
  let Z : R := U * Y * (1 - P)
  let B : R := (1 - P) * X^2 * P
  have hY : Y * (1 - X) = 1 := geom_series_mul_neg X hX
  have hYn : ‖Y‖ ≤ (1 - ‖X‖)⁻¹ := by
    simpa only [Y, norm_one, sub_self, zero_add] using
      tsum_geometric_le_of_norm_lt_one X hX
  have hB : ‖U * Y * B‖ ≤ ‖U‖ * (1 - ‖X‖)⁻¹ * ‖B‖ :=
    (norm_mul_le (U * Y) B).trans
      (mul_le_mul_of_nonneg_right
        ((norm_mul_le U Y).trans (mul_le_mul_of_nonneg_left hYn (norm_nonneg U)))
        (norm_nonneg B))
  have hbound' : ‖P * X^2 * P + U * P + U * X * P + U * Y * B‖ < 1 :=
    calc
      _ ≤ ‖P * X^2 * P + U * P + U * X * P‖ + ‖U * Y * B‖ :=
        norm_add_le (P * X^2 * P + U * P + U * X * P) (U * Y * B)
      _ ≤ _ := add_le_add (le_refl _) hB
      _ < 1 := hbound
  have hoff : (1 - P) * U = 0 := by rw [sub_mul, one_mul, hU, sub_self]
  have hZ : Z * Z = 0 := by
    calc
      _ = (U * Y) * ((1 - P) * U) * Y * (1 - P) := by dsimp [Z]; noncomm_ring
      _ = _ := by simp [hoff]
  have hZunit : IsUnit (1 - Z) := by
    refine ⟨⟨1 - Z, 1 + Z, ?_, ?_⟩, rfl⟩
    · calc
        _ = 1 - Z * Z := by noncomm_ring
        _ = 1 := by rw [hZ, sub_zero]
    · calc
        _ = 1 - Z * Z := by noncomm_ring
        _ = 1 := by rw [hZ, sub_zero]
  have ha := hZunit.mul (IsUnit.one_sub_of_norm_lt_one hbound')
  have hpencil : IsUnit ((1 - U * Y) * (1 - P * X^2 * P)) :=
    werner_feedback_parity_factor U X P Y hP hU hY ▸ ha
  obtain ⟨V, hV⟩ := IsUnit.one_sub_of_norm_lt_one hcompress
  have hmul : ((1 - U * Y) * (1 - P * X^2 * P)) * (↑V⁻¹ : R) = 1 - U * Y := by
    rw [← hV, mul_assoc]
    simp
  have hleft := hmul ▸ hpencil.mul V⁻¹.isUnit
  have heq : (1 - U * Y) * (1 - X) = 1 - X - U := by
    rw [sub_mul, one_mul, mul_assoc, hY, mul_one]
  exact heq ▸ hleft.mul (IsUnit.one_sub_of_norm_lt_one hX)

/-- A norm margin for an approximate parity projection at the fixed
Werner parameter. Here `m` bounds the tested spectral modulus from below,
`d` bounds the signed compressed numerator and `e` bounds leakage. -/
theorem werner_feedback_parity_leakage_budget (t m d e : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 67/200) (hm : 1 - t ≤ m)
    (hd : d ≤ t * (1 - t) + 1/40) (he : 0 ≤ e) (he' : e ≤ 1/2) :
    d + t^2 / (m - t) * e < m^2 := by
  have hm' : (133/200 : ℝ) ≤ m := by linarith only [ht', hm]
  have hgap : (33/100 : ℝ) ≤ m - t := by linarith only [ht', hm']
  have hcoeff := werner_feedback_div_le (t^2) ((67/200 : ℝ)^2)
    (33/100) (m - t) (pow_le_pow_left₀ ht ht' 2) (by positivity) (by norm_num) hgap
  have hterm := mul_le_mul hcoeff he' he
    (by norm_num : (0 : ℝ) ≤ ((67/200 : ℝ)^2)/(33/100))
  have hprod := mul_nonneg
    (show 0 ≤ 67/200 - t by linarith only [ht'])
    (show 0 ≤ (133/200 : ℝ) - t by linarith only [ht'])
  have hd' : d ≤ (67/200 : ℝ)*(133/200) + 1/40 := by
    nlinarith only [hd, hprod]
  calc
    _ ≤ (67/200)*(133/200) + 1/40 + ((67/200 : ℝ)^2)/(33/100)*(1/2) :=
      add_le_add hd' hterm
    _ < (133/200 : ℝ)^2 := by norm_num
    _ ≤ m^2 := pow_le_pow_left₀ (by norm_num) hm' 2


/-- A first-return norm of at most 3/10 leaves a strict spectral
margin throughout the stated interval containing the fixed parameter. -/
theorem werner_feedback_first_return_budget (t r d : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 67/200) (hr : 1-t ≤ r)
    (hd : 0 ≤ d) (hd' : d ≤ 3/10) :
    t*d + t^2/(r-t) < r^2 := by
  have hr' : (133/200 : ℝ) ≤ r := by linarith only [ht',hr]
  have hgap : (33/100 : ℝ) ≤ r-t := by linarith only [ht',hr']
  have ht2 := pow_le_pow_left₀ ht ht' 2
  have hd1 := mul_le_mul ht' hd' hd (by norm_num : (0 : ℝ) ≤ 67/200)
  have hd2 := werner_feedback_div_le (t^2) ((67/200 : ℝ)^2)
    (33/100) (r-t) ht2 (by positivity) (by norm_num) hgap
  calc
    _ ≤ (67/200)*(3/10)+((67/200 : ℝ)^2)/(33/100) := add_le_add hd1 hd2
    _ < (133/200 : ℝ)^2 := by norm_num
    _ ≤ r^2 := pow_le_pow_left₀ (by norm_num) hr' 2

/-- A cubic-nilpotent first return can be inverted with two extra
terms, leaving room for the tail when the second return vanishes. -/
theorem werner_feedback_cubic_return_budget (t r : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 67/200) (hr : 1-t ≤ r) :
    (1+t/r^2+(t/r^2)^2)*(t^3/(r^3*(r-t))) < 1 := by
  have hr' : (133/200 : ℝ) ≤ r := by linarith only [ht',hr]
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr'
  have hgap : (33/100 : ℝ) ≤ r-t := by linarith only [ht',hr']
  have hden2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 133/200) hr' 2
  have hden3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 133/200) hr' 3
  have hden := mul_le_mul hden3 hgap (by norm_num : (0 : ℝ) ≤ 33/100)
    (pow_nonneg hr0.le 3)
  let a : ℝ := (67/200)/(133/200)^2
  let b : ℝ := (67/200)^3/((133/200)^3*(33/100))
  have ha : t/r^2 ≤ a :=
    werner_feedback_div_le t (67/200) _ _ ht' (by norm_num) (by norm_num) hden2
  have hb : t^3/(r^3*(r-t)) ≤ b :=
    werner_feedback_div_le _ _ _ _ (pow_le_pow_left₀ ht ht' 3)
      (by positivity) (by norm_num) hden
  have htPos : 0 ≤ t/r^2 := by positivity
  have hsum : 1+t/r^2+(t/r^2)^2 ≤ 1+a+a^2 :=
    add_le_add (add_le_add (le_refl (1 : ℝ)) ha) (pow_le_pow_left₀ htPos ha 2)
  have hb0 : 0 ≤ t^3/(r^3*(r-t)) :=
    div_nonneg (pow_nonneg ht _) (mul_nonneg (pow_nonneg hr0.le _) (by linarith))
  calc
    _ ≤ (1+a+a^2)*b := mul_le_mul hsum hb hb0 (by dsimp [a]; positivity)
    _ < 1 := by norm_num [a,b]

theorem fixed_werner_feedback_parameter :
    0 ≤ fixedWernerParameter ∧ fixedWernerParameter ≤ 67/200 := by
  norm_num [fixedWernerParameter]


/-- A corrected last coefficient replaces the geometric tail
by a single disk automorphism. -/
theorem werner_feedback_corrected_resolvent {R : Type*} [Ring R]
    (a X : R) (n : ℕ) :
    (1-a)-((1-a)*(∑ j ∈ Finset.range n, X^j)+X^n)*(1-X) =
      (X-a)*X^n := by
  have hg (k : ℕ) : (∑ j ∈ Finset.range k, X^j)*(1-X) = 1-X^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  calc
    _ = (1-a)-(1-a)*((∑ j ∈ Finset.range n, X^j)*(1-X))-X^n*(1-X) := by
      noncomm_ring
    _ = X^n*X-a*X^n := by rw [hg]; noncomm_ring
    _ = _ := by rw [← pow_succ, pow_succ']; noncomm_ring

/-- The disk automorphism defect is positive after specializing
a to the squared norm cap of a matrix contraction. -/
theorem werner_feedback_mobius_defect {R : Type*} [Ring R] [StarRing R]
    (a X : R) (ha : star a = a) (hcomm : star X*a = a*star X) :
    a*star (1-X)*(1-X)-star (X-a)*(X-a) = (1-a)*(a-star X*X) := by
  simp only [star_sub, star_one, ha]
  calc
    _ = (1-a)*(a-star X*X)+(star X*a-a*star X) := by noncomm_ring
    _ = _ := by rw [hcomm, sub_self, add_zero]

/-- The corrected tail permits a first return of norm at most 49/100
in an interval containing the fixed candidate. -/
theorem werner_corrected_first_return_budget (t r d : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1001/3000) (hr : 1-t ≤ r)
    (hd : 0 ≤ d) (hd' : d ≤ 49/100) :
    t*d+t^2/r < r^2-t^2 := by
  have hr' : (1999/3000 : ℝ) ≤ r := by linarith only [ht',hr]
  have ht2 := pow_le_pow_left₀ ht ht' 2
  have hmul := mul_le_mul ht' hd' hd (by norm_num : (0 : ℝ) ≤ 1001/3000)
  have hfd := werner_feedback_div_le (t^2) ((1001/3000 : ℝ)^2)
    (1999/3000) r ht2 (by positivity) (by norm_num) hr'
  have hcap := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1999/3000) hr' 2
  have hs : (1001/3000 : ℝ)*(49/100)+(1001/3000)^2/(1999/3000)
      < (1999/3000)^2-(1001/3000)^2 := by norm_num
  linarith only [add_le_add hmul hfd, hcap, ht2, hs]

/-- At the fixed parameter the corrected remainder pays for the
finite inverse of a first return of nilpotency order up to 576. -/
theorem fixed_werner_long_first_return_budget (m : ℕ) (hm : m ≤ 576) :
    let t := fixedWernerParameter
    let κ := 1-t
    t^3*(1-(t/κ^2)^m) < (κ^2-t^2)*(κ^2-t) := by
  let t := fixedWernerParameter
  let κ := 1-t
  let γ := 3*t-1
  change t^3*(1-(t/κ^2)^m) < (κ^2-t^2)*(κ^2-t)
  have ht₀ : (1/3 : ℝ) ≤ t := by norm_num [t, fixedWernerParameter]
  have ht₁ : t ≤ 1/2 := by norm_num [t, fixedWernerParameter]
  have hk₀ : 0 < κ := by dsimp [κ]; linarith only [ht₁]
  have hk₁ : κ ≤ 2/3 := by dsimp [κ]; linarith only [ht₀]
  have hk2 := pow_le_pow_left₀ hk₀.le hk₁ 2
  have ht3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3) ht₀ 3
  have hγ : γ = (1/2 : ℝ)^256 := by dsimp [γ,t,fixedWernerParameter]; ring
  have hγ₀ : 0 ≤ γ := by rw [hγ]; positivity
  have ha : (3/4 : ℝ) ≤ t/κ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hk₀)).2
    linarith only [hk2,ht₀]
  have hbase : (1/2 : ℝ)^7 ≤ (3/4)^16 := by norm_num
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1/2)^7) hbase 36
  have hlarge : 12*γ < (t/κ^2)^m := by
    calc
      _ < (1/2 : ℝ)^252 := by rw [hγ]; norm_num
      _ ≤ (3/4 : ℝ)^576 := by
        simpa only [← pow_mul, show 7*36=252 by decide, show 16*36=576 by decide]
          using hpow
      _ ≤ (3/4 : ℝ)^m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ha m
  have hgamma : γ*κ^2 < t^3*(t/κ^2)^m := by
    have hk12 : κ^2 ≤ 12*t^3 := by linarith only [hk2,ht3]
    calc
      _ ≤ γ*(12*t^3) := mul_le_mul_of_nonneg_left hk12 hγ₀
      _ = (12*γ)*t^3 := by ring
      _ < (t/κ^2)^m*t^3 :=
        mul_lt_mul_of_pos_right hlarge (pow_pos (lt_of_lt_of_le (by norm_num) ht₀) 3)
      _ = _ := mul_comm _ _
  have hid : t^3-(κ^2-t^2)*(κ^2-t) = γ*κ^2 := by dsimp only [κ,γ]; ring
  calc
    _ = t^3-t^3*(t/κ^2)^m := by ring
    _ < t^3-γ*κ^2 := by linarith only [hgamma]
    _ = _ := by linarith only [hid]

/-- The normalized local partial transpose used by the rank-two transfer. -/
noncomputable def wernerMpsFixedSignedLocal : Matrix FixedWernerPair FixedWernerPair ℝ :=
  Matrix.of fun p q =>
    oneCopyCoefficient fixedWernerParameter p.1 p.2 q.1 q.2 /
      (9-3*fixedWernerParameter)

private theorem werner_mps_fixed_signed_tensor (n : ℕ) :
    wernerMpsPhysicalTensor wernerMpsFixedSignedLocal n =
      tensorWernerPartialTranspose (tensorQutritWerner (ι := Fin n) fixedWernerParameter) := by
  ext p q
  rw [tensor_pt_entry]
  simp [wernerMpsPhysicalTensor, wernerMpsFixedSignedLocal, Finset.prod_div_distrib]

/-- The signed expectation of two product terms, evaluated on a single
stationary quartet transfer with independent product boundaries. -/
noncomputable def wernerMpsTwoTermTransfer {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Fin 3 → Matrix κ κ ℂ) (L R : Fin 2 → Matrix κ κ ℂ) (n : ℕ) : ℝ :=
  let Ac := fun a => (A a).map (starRingEnd ℂ)
  let T := wernerMpsQuarticTransfer wernerMpsFixedSignedLocal Ac Ac A A
  ∑ k : Fin 2 × Fin 2,
    (((((L k.1).map (starRingEnd ℂ) ⊗ₖ (R k.1).map (starRingEnd ℂ)) ⊗ₖ
      (L k.2 ⊗ₖ R k.2)) * T^n).trace).re

theorem werner_mps_two_term_transfer_expectation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Fin 3 → Matrix κ κ ℂ) (L R : Fin 2 → Matrix κ κ ℂ) (n : ℕ) :
    wernerMpsTwoTermTransfer A L R n =
      wernerPhysicalExpectation
        (tensorWernerPartialTranspose (tensorQutritWerner fixedWernerParameter))
        (fun p : QutritBipartiteIndex (Fin n) => ∑ k,
          (L k * wernerMpsWordProduct A n p.1).trace *
          (R k * wernerMpsWordProduct A n p.2).trace) := by
  let u := fun (k : Fin 2) (x : NPT.Idx (Fin n) 3) =>
    (L k * wernerMpsWordProduct A n x).trace
  let v := fun (k : Fin 2) (x : NPT.Idx (Fin n) 3) =>
    (R k * wernerMpsWordProduct A n x).trace
  unfold wernerMpsTwoTermTransfer wernerPhysicalExpectation
  dsimp only
  simp only [werner_mps_quartic_transfer_boundary, werner_mps_conj_boundary,
    werner_mps_fixed_signed_tensor, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  let K := tensorWernerPartialTranspose (tensorQutritWerner (ι := Fin n) fixedWernerParameter)
  change (∑ k : Fin 2 × Fin 2,
    ((K p q : ℂ) * (star (u k.1 p.1) * star (v k.1 p.2) *
      u k.2 q.1 * v k.2 q.2)).re) =
    K p q * ((starRingEnd ℂ (∑ k, u k p.1 * v k p.2)) *
      (∑ k, u k q.1 * v k q.2)).re
  simp only [Fintype.sum_prod_type, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    Complex.re_sum, Complex.mul_re (K p q : ℂ), Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  exact congrArg Complex.re (by
    simp only [starRingEnd_apply]
    ring)

/-- Comparing all stationary boundary powers is equivalent to the full
fixed-state goal. The word readout makes the converse exhaustive over
arbitrary complex two-column factorizations. -/
theorem all_copy_fixed_iff_mps_two_term_transfer :
    AllCopyFixedCandidate ↔
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (A : Fin 3 → Matrix κ κ ℂ)
        (L R : Fin 2 → Matrix κ κ ℂ) (n : ℕ), 0 ≤ wernerMpsTwoTermTransfer A L R n := by
  rw [all_copy_fixed_candidate_iff_physical]
  constructor
  · intro h κ _ _ A L R n
    rw [werner_mps_two_term_transfer_expectation]
    apply h n
    exact ⟨fun x k => (L k * wernerMpsWordProduct A n x).trace,
      fun x k => (R k * wernerMpsWordProduct A n x).trace, fun _ _ => rfl⟩
  · intro h n ψ hψ
    obtain ⟨u, v, huv⟩ := hψ
    let A : Fin 3 → Matrix (WernerWordReadout (Fin 3) n) (WernerWordReadout (Fin 3) n) ℂ :=
      wernerWordReadoutLetter n
    let L : Fin 2 → Matrix (WernerWordReadout (Fin 3) n) (WernerWordReadout (Fin 3) n) ℂ :=
      fun k => wernerWordReadoutBoundary n (fun x => u x k)
    let R : Fin 2 → Matrix (WernerWordReadout (Fin 3) n) (WernerWordReadout (Fin 3) n) ℂ :=
      fun k => wernerWordReadoutBoundary n (fun x => v x k)
    have htransfer := h (WernerWordReadout (Fin 3) n) A L R n
    rw [werner_mps_two_term_transfer_expectation] at htransfer
    have hreadout : (fun p : QutritBipartiteIndex (Fin n) => ∑ k,
        (L k * wernerMpsWordProduct A n p.1).trace *
        (R k * wernerMpsWordProduct A n p.2).trace) = ψ := by
      funext p
      simp only [A, L, R, werner_word_readout_exact]
      exact (huv p.1 p.2).symm
    exact hreadout ▸ htransfer

/-- Stationary boundary transfer for the physical conjugate energy. -/
theorem werner_mps_phase_energy_transfer {σ κ : Type*} [Fintype σ]
    [Fintype κ] [DecidableEq κ]
    (B : Matrix (σ × σ) (σ × σ) ℝ) (A : σ → Matrix κ κ ℂ)
    (L : Matrix κ κ ℂ) (n : ℕ) :
    let Ā := fun a => (A a).map (starRingEnd ℂ)
    let Lc := L.map (starRingEnd ℂ)
    ((((Lc ⊗ₖ L) ⊗ₖ (L ⊗ₖ Lc)) * (wernerMpsQuarticTransfer B Ā A A Ā)^n).trace).re =
      wernerPhysicalConjugateEnergy (wernerMpsPhysicalTensor B n)
        (fun x => (L * wernerMpsWordProduct A n x).trace) := by
  dsimp only
  rw [werner_mps_quartic_transfer_boundary]
  unfold wernerPhysicalConjugateEnergy
  simp only [Complex.re_sum, werner_mps_conj_boundary]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show ∀ (a b c d : ℂ), a*b*c*d = (a*b)*(c*d) by intros; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Tensor product of bipartite physical matrices, grouped again by party. -/
noncomputable def wernerPhysicalProductMatrix {α β : Type*}
    (B : Matrix (α × α) (α × α) ℝ) (C : Matrix (β × β) (β × β) ℝ) :
    Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℝ :=
  Matrix.of fun p q => B (p.1.1,p.2.1) (q.1.1,q.2.1) * C (p.1.2,p.2.2) (q.1.2,q.2.2)

private theorem werner_phase_summation_tensor {α β R : Type*} [Fintype α] [Fintype β]
    [CommSemiring R] (f : (α × α) → (α × α) → R) (g : (β × β) → (β × β) → R) :
    (∑ p : (α × β) × (α × β), ∑ q : (α × β) × (α × β),
      f (p.1.1,p.2.1) (q.1.1,q.2.1) * g (p.1.2,p.2.2) (q.1.2,q.2.2)) =
      (∑ a : α × α, ∑ c : α × α, f a c) * (∑ b : β × β, ∑ d : β × β, g b d) := by
  let e : ((α × β) × (α × β)) ≃ ((α × α) × (β × β)) :=
    { toFun := fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
      invFun := fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (s : (α × α) → (β × β) → R) :
      (∑ p : (α × β) × (α × β), s (p.1.1,p.2.1) (p.1.2,p.2.2)) =
        ∑ a : α × α, ∑ b : β × β, s a b :=
    (Fintype.sum_equiv e _ (fun p => s p.1 p.2) (by intro p; rfl)).trans
      (Fintype.sum_prod_type (fun p : (α × α) × (β × β) => s p.1 p.2))
  calc
    _ = ∑ a : α × α, ∑ b : β × β, ∑ q : (α × β) × (α × β),
          f a (q.1.1,q.2.1) * g b (q.1.2,q.2.2) :=
      he (fun a b => ∑ q : (α × β) × (α × β), f a (q.1.1,q.2.1) * g b (q.1.2,q.2.2))
    _ = ∑ a : α × α, ∑ b : β × β, ∑ c : α × α, ∑ d : β × β, f a c * g b d := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        he (fun c d => f a c * g b d)
    _ = ∑ a : α × α, ∑ c : α × α, ∑ b : β × β, ∑ d : β × β, f a c * g b d := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : α × α, ∑ c : α × α, f a c * (∑ b : β × β, ∑ d : β × β, g b d) := by
      simp only [Finset.mul_sum]
    _ = _ := by simp only [Finset.sum_mul]

/-- The bilinear physical phase test factors exactly on tensor-product inputs. -/
theorem werner_phase_quartic_tensor {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix (α × α) (α × α) ℝ) (C : Matrix (β × β) (β × β) ℝ)
    (z : α → ℂ) (w : β → ℂ) :
    wernerPhysicalPhaseQuartic (wernerPhysicalProductMatrix B C) (fun p => z p.1 * w p.2) =
      wernerPhysicalPhaseQuartic B z * wernerPhysicalPhaseQuartic C w := by
  unfold wernerPhysicalPhaseQuartic
  rw [← werner_phase_summation_tensor
      (fun p q => (z p.1*z p.2)*(B p q : ℂ)*(z q.1*z q.2))
      (fun p q => (w p.1*w p.2)*(C p q : ℂ)*(w q.1*w q.2))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [wernerPhysicalProductMatrix, Matrix.of_apply, Complex.ofReal_mul]
  ring

private noncomputable def wernerPhysicalConjugateComplex {α : Type*} [Fintype α]
    (B : Matrix (α × α) (α × α) ℝ) (z : α → ℂ) : ℂ :=
  ∑ p : α × α, ∑ q : α × α,
    (B p q : ℂ)*((star (z p.1)*z p.2)*(z q.1*star (z q.2)))

private theorem werner_conjugate_complex_real_part {α : Type*} [Fintype α]
    (B : Matrix (α × α) (α × α) ℝ) (z : α → ℂ) :
    (wernerPhysicalConjugateComplex B z).re = wernerPhysicalConjugateEnergy B z := by
  simp only [wernerPhysicalConjugateComplex, wernerPhysicalConjugateEnergy, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem werner_conjugate_complex_im_zero {α : Type*} [Fintype α]
    (B : Matrix (α × α) (α × α) ℝ) (hB : ∀ p q, B p q = B q p) (z : α → ℂ) :
    (wernerPhysicalConjugateComplex B z).im = 0 := by
  have hs : star (wernerPhysicalConjugateComplex B z) = wernerPhysicalConjugateComplex B z := by
    unfold wernerPhysicalConjugateComplex
    have hcast (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp [Complex.star_def]
    simp only [star_sum, star_mul, star_star, hcast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hB q p]
    ring
  have him := congrArg Complex.im hs
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith only [him]

/-- The Hermitian conjugate energy factors on tensor-product inputs to real
symmetric physical kernels. -/
theorem werner_phase_energy_tensor {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix (α × α) (α × α) ℝ) (C : Matrix (β × β) (β × β) ℝ)
    (hB : ∀ p q, B p q = B q p) (z : α → ℂ) (w : β → ℂ) :
    wernerPhysicalConjugateEnergy (wernerPhysicalProductMatrix B C) (fun p => z p.1 * w p.2) =
      wernerPhysicalConjugateEnergy B z * wernerPhysicalConjugateEnergy C w := by
  have h : wernerPhysicalConjugateComplex (wernerPhysicalProductMatrix B C) (fun p => z p.1*w p.2) =
      wernerPhysicalConjugateComplex B z * wernerPhysicalConjugateComplex C w := by
    unfold wernerPhysicalConjugateComplex
    rw [← werner_phase_summation_tensor
      (fun p q => (B p q : ℂ)*((star (z p.1)*z p.2)*(z q.1*star (z q.2))))
      (fun p q => (C p q : ℂ)*((star (w p.1)*w p.2)*(w q.1*star (w q.2))))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [wernerPhysicalProductMatrix, Matrix.of_apply, Complex.ofReal_mul, star_mul]
    ring
  have he := congrArg Complex.re h
  simpa only [Complex.mul_re, werner_conjugate_complex_im_zero B hB z, zero_mul, sub_zero,
    werner_conjugate_complex_real_part] using he

private theorem fixed_werner_star_rotate (r : ι → Fin 3 × Fin 4) :
    let U := fun i => wernerReadoutUnitary (r i).1 (r i).2
    let V := wernerStarPartyLift U ⊗ₖ wernerStarPartyLift (fun i => ((U i)ᴴ)ᵀ)
    fixedWernerStarTensor r = V * fixedWernerComputationalStarTensor * Vᴴ := by
  dsimp only
  rw [← werner_star_lift_basis, werner_star_lift_adjoint,
    fixedWernerComputationalStarTensor, wernerComputationalStarTensor,
    werner_star_lift_mul, werner_star_lift_mul]
  ext a b
  simp only [fixedWernerStarTensor, wernerStarLift, Matrix.of_apply, wernerComputationalStarKernel]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← werner_star_covariance _ _ _ _ (werner_readout_unitary_mul_conjTranspose _ _),
    werner_star_from_readout]

private theorem werner_star_product_rank
    (A B : Matrix (NPT.Idx ι 3) (NPT.Idx ι 3) ℂ)
    {z : QutritBipartiteIndex ι → ℂ} (hz : HasTwoProductTerms z) :
    HasTwoProductTerms ((A ⊗ₖ B) *ᵥ z) := by
  have h : (A ⊗ₖ B) *ᵥ z =
      fun a => ∑ x, ∑ y, A a.1 x * B a.2 y * z (x,y) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [h]
  exact two_product_terms_local_linear hz A B

/-- All-copy positivity for one fixed auxiliary kernel under the genuine
global Schmidt-rank-two constraint suffices for the fixed Werner claim. -/
theorem all_copy_fixed_of_single_weighted_star
    (h : ∀ (n : ℕ) (C : NPT.Op (Fin n) 3), NPT.RankLE2 C →
      let z := fun a : QutritBipartiteIndex (Fin n) => C a.1 a.2
      0 ≤ (star z ⬝ᵥ (fixedWernerComputationalStarTensor *ᵥ z)).re) :
    AllCopyFixedCandidate := by
  apply all_copy_fixed_of_weighted_star_family
  intro n r C hC z
  let U := fun i : Fin n => wernerReadoutUnitary (r i).1 (r i).2
  let V := wernerStarPartyLift U ⊗ₖ wernerStarPartyLift (fun i => ((U i)ᴴ)ᵀ)
  let y := Vᴴ *ᵥ z
  let D : NPT.Op (Fin n) 3 := Matrix.of fun a b => y (a,b)
  have hy : HasTwoProductTerms y := by
    have hz : HasTwoProductTerms z := (vectorized_two_product_terms_iff C).2 hC
    dsimp only [y,V]
    rw [Matrix.conjTranspose_kronecker]
    exact werner_star_product_rank _ _ hz
  have hD : NPT.RankLE2 D := (vectorized_two_product_terms_iff D).1 hy
  have hform : star y ⬝ᵥ (fixedWernerComputationalStarTensor *ᵥ y) =
      star z ⬝ᵥ (fixedWernerStarTensor r *ᵥ z) := by
    rw [fixed_werner_star_rotate r]
    change star (Vᴴ *ᵥ z) ⬝ᵥ (fixedWernerComputationalStarTensor *ᵥ (Vᴴ *ᵥ z)) =
      star z ⬝ᵥ ((V * fixedWernerComputationalStarTensor * Vᴴ) *ᵥ z)
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [← hform]
  exact h n D hD

end WernerNPT
