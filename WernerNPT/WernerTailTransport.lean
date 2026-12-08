import WernerNPT.WernerRelativeErasure
import WernerNPT.WernerTemporalSplit

open Matrix
open scoped BigOperators

namespace WernerNPT

private abbrev WernerAbsoluteFrameLabel := WernerQutritFrameLabel ⊕ FixedWernerPair

private noncomputable def wernerAbsoluteFrameWeight (γ : ℝ) : WernerAbsoluteFrameLabel → ℝ
  | .inl k => ((1-γ)/3) * wernerQutritFrameWeight k
  | .inr _ => γ

private def wernerAbsoluteFrameLeft : WernerAbsoluteFrameLabel → Fin 3 → ℂ
  | .inl k => wernerQutritFrameLeft k
  | .inr p => fun i => if i = p.1 then 1 else 0

private def wernerAbsoluteFrameRight : WernerAbsoluteFrameLabel → Fin 3 → ℂ
  | .inl k => wernerQutritFrameRight k
  | .inr p => fun i => if i = p.2 then 1 else 0

private theorem werner_absolute_frame_weight_nonneg
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (k : WernerAbsoluteFrameLabel) :
    0 ≤ wernerAbsoluteFrameWeight γ k := by
  cases k with
  | inl j =>
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hγ') (by norm_num))
      (werner_qutrit_frame_weight_nonneg j)
  | inr j => exact hγ

private theorem werner_absolute_frame_entry (γ : ℝ) (p q : FixedWernerPair) :
    Complex.ofReal (oneCopyCoefficient ((1-γ)/3) p.1 p.2 q.1 q.2) =
      ∑ k : WernerAbsoluteFrameLabel, Complex.ofReal (wernerAbsoluteFrameWeight γ k) *
        (star (wernerAbsoluteFrameLeft k p.1 * wernerAbsoluteFrameRight k p.2) *
            (wernerAbsoluteFrameLeft k q.1 * wernerAbsoluteFrameRight k q.2)) := by
  have hi (u : FixedWernerPair) (k : FixedWernerPair) :
      wernerAbsoluteFrameLeft (.inr k) u.1 * wernerAbsoluteFrameRight (.inr k) u.2 =
        if k = u then 1 else 0 := by
    by_cases h : k = u
    · subst k
      simp [wernerAbsoluteFrameLeft, wernerAbsoluteFrameRight]
    · by_cases h1 : u.1 = k.1
      · have h2 : u.2 ≠ k.2 := fun h2 => h (Prod.ext h1.symm h2.symm)
        simp [wernerAbsoluteFrameLeft, wernerAbsoluteFrameRight, h, h1, h2]
      · simp [wernerAbsoluteFrameLeft, wernerAbsoluteFrameRight, h, h1]
  have hId :
      (∑ k : FixedWernerPair,
        star (wernerAbsoluteFrameLeft (.inr k) p.1 * wernerAbsoluteFrameRight (.inr k) p.2) *
          (wernerAbsoluteFrameLeft (.inr k) q.1 * wernerAbsoluteFrameRight (.inr k) q.2)) =
        (if p = q then 1 else 0) := by
    simp [hi, apply_ite star, eq_comm]
  have hEq : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
  have hcast (b : Prop) [Decidable b] :
      Complex.ofReal (if b then 1 else 0) = (if b then 1 else 0) := by
    by_cases hb : b <;> simp [hb]
  have hLocal :
      Complex.ofReal (oneCopyCoefficient ((1-γ)/3) p.1 p.2 q.1 q.2) =
        Complex.ofReal ((1-γ)/3) * ((3 : ℂ) *
          Complex.ofReal (oneCopyCoefficient (1/3) p.1 p.2 q.1 q.2)) +
        Complex.ofReal γ * (if p = q then 1 else 0) := by
    by_cases hb : p.1 = p.2 ∧ q.1 = q.2 <;>
      simp only [oneCopyCoefficient, hEq, hb, true_and, ite_true, ite_false,
        Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat, hcast] <;> ring
  conv_rhs => rw [Fintype.sum_sum_type]
  rw [hLocal, werner_qutrit_frame_entry, ← hId]
  simp only [wernerAbsoluteFrameLeft, wernerAbsoluteFrameRight, wernerAbsoluteFrameWeight,
    Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def wernerTailObserve (f g : ι → Fin 3 → ℂ) (D : NPT.Op ι 3) : ℂ :=
  ∑ p : QutritBipartiteIndex ι, (∏ i, f i (p.1 i) * g i (p.2 i)) * D p.1 p.2

private noncomputable def wernerTailSlice (C : NPT.Op (Unit ⊕ ι) 3)
    (f g : ι → Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => wernerTailObserve f g (wernerSiteSlice C (i,j))

private theorem werner_tail_slice_rank_two (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (f g : ι → Fin 3 → ℂ) :
    ∃ A B : Matrix (Fin 3) (Fin 2) ℂ, wernerTailSlice C f g = A*Bᴴ := by
  let uWeight (a : NPT.Idx ι 3) := ∏ i, f i (a i)
  let vWeight (b : NPT.Idx ι 3) := ∏ i, g i (b i)
  obtain ⟨u,v,h⟩ := (vectorized_two_product_terms_iff C).mpr hC
  refine ⟨Matrix.of fun i k => ∑ a, uWeight a * u (wernerSiteInsert i a) k,
    Matrix.of fun j k => star (∑ b, vWeight b * v (wernerSiteInsert j b) k), ?_⟩
  ext i j
  have hSlice (a b : NPT.Idx ι 3) :
      wernerSiteSlice C (i,j) a b = C (wernerSiteInsert i a) (wernerSiteInsert j b) := rfl
  simp only [wernerTailSlice, Matrix.of_apply, wernerTailObserve, Fintype.sum_prod_type,
    Finset.prod_mul_distrib, hSlice, h, Fin.sum_univ_two, mul_add, Finset.sum_add_distrib,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_star, uWeight,vWeight]
  congr 1
  all_goals
    conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem werner_tail_trace (C : NPT.Op (Unit ⊕ ι) 3) (f g : ι → Fin 3 → ℂ) :
    wernerTailObserve f g (wernerSiteWeightedTrace (fun _ => 1) C) =
      (wernerTailSlice C f g).trace := by
  have hSlice (i : Fin 3) (a b : NPT.Idx ι 3) :
      wernerSiteSlice C (i,i) a b = C (wernerSiteInsert i a) (wernerSiteInsert i b) := rfl
  simp only [wernerTailObserve, wernerTailSlice, Matrix.trace, Matrix.diag_apply,
    Matrix.of_apply, werner_site_weighted_trace_apply, mul_one, Finset.mul_sum, hSlice]
  exact Finset.sum_comm


/-- At strict NPT strength the absolute tensor has positive value on
every nonzero matrix. A product-basis term in its frame suffices. -/
theorem werner_absolute_q_pos (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (C : NPT.Op ι 3) (hC : C ≠ 0) :
    0 < NPT.q ((1-γ)/3) C := by
  classical
  have hden : 0 < 9-3*((1-γ)/3) := by linarith
  obtain ⟨a,b,hab⟩ : ∃ a b, C a b ≠ 0 := by
    by_contra! h
    exact hC (by ext a b; simp [h a b])
  let k : ι → WernerAbsoluteFrameLabel := fun i => .inr (a i,b i)
  have hVal :
      (∑ p : QutritBipartiteIndex ι,
        (∏ i, wernerAbsoluteFrameLeft (k i) (p.1 i) * wernerAbsoluteFrameRight (k i) (p.2 i)) *
          C p.1 p.2) = C a b := by
    have hSel (p : QutritBipartiteIndex ι) :
        (∏ i, wernerAbsoluteFrameLeft (k i) (p.1 i) * wernerAbsoluteFrameRight (k i) (p.2 i)) =
          if p = (a,b) then 1 else 0 := by
      by_cases hp : p = (a,b)
      · subst p
        simp [k,wernerAbsoluteFrameLeft,wernerAbsoluteFrameRight]
      · rw [ite_eq_right hp]
        have hDiff : ∃ i, p.1 i ≠ a i ∨ p.2 i ≠ b i := by
          by_contra! h
          exact hp (Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2))
        obtain ⟨i,hi⟩ := hDiff
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rcases hi with h | h <;> simp [k,wernerAbsoluteFrameLeft,wernerAbsoluteFrameRight,h]
    simp [hSel, ite_mul]
  rw [werner_q_product_frame _ hden _ _ _ (werner_absolute_frame_entry γ) C]
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => werner_absolute_frame_weight_nonneg γ hγ.le hγ' (j i))
      (Complex.normSq_nonneg _)
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [hVal]
    exact mul_pos (Finset.prod_pos fun _ _ => hγ) (Complex.normSq_pos.mpr hab)

/-- The absolute tail kernel is a product frame, so the single-site
rank-two trace cap applies to its weighted expectations. -/
theorem werner_absolute_tail_trace_cap (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    NPT.q ((1-γ)/3) (wernerSiteWeightedTrace (fun _ => 1) C) ≤
      2 * wernerSiteSliceSum ((1-γ)/3) C := by
  let t := (1-γ)/3
  have hden : 0 < 9-3*t := by dsimp [t]; linarith
  let w := wernerAbsoluteFrameWeight γ
  let f := wernerAbsoluteFrameLeft
  let g := wernerAbsoluteFrameRight
  let W (k : ι → WernerAbsoluteFrameLabel) := ∏ i, w (k i)
  let obs (k : ι → WernerAbsoluteFrameLabel) := wernerTailObserve (f ∘ k) (g ∘ k)
  let X (k : ι → WernerAbsoluteFrameLabel) := wernerTailSlice C (f ∘ k) (g ∘ k)
  have hEval (D : NPT.Op ι 3) :
      NPT.q t D = ∑ k, W k * Complex.normSq (obs k D) :=
    werner_q_product_frame t hden w f g (werner_absolute_frame_entry γ) D
  have hCap (k : ι → WernerAbsoluteFrameLabel) :
      Complex.normSq (obs k (wernerSiteWeightedTrace (fun _ => 1) C)) ≤
        2 * ∑ p : FixedWernerPair, Complex.normSq (obs k (wernerSiteSlice C p)) := by
    have ht : obs k (wernerSiteWeightedTrace (fun _ => 1) C) = (X k).trace := werner_tail_trace C _ _
    rw [ht, Fintype.sum_prod_type]
    exact werner_rank_two_trace_bound (X k) (werner_tail_slice_rank_two C hC _ _)
  rw [hEval]
  calc
    _ ≤ ∑ k, W k * (2 * ∑ p : FixedWernerPair, Complex.normSq (obs k (wernerSiteSlice C p))) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (hCap k)
        (Finset.prod_nonneg fun i _ => werner_absolute_frame_weight_nonneg γ hγ hγ' (k i))
    _ = 2 * ∑ k, ∑ p : FixedWernerPair, W k * Complex.normSq (obs k (wernerSiteSlice C p)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring
    _ = 2 * wernerSiteSliceSum t C := by
      unfold wernerSiteSliceSum
      simp_rw [hEval]
      rw [Finset.sum_comm]

/-- One PPT product contraction of the original rank-two input achieves
a controlled ratio between the signed and absolute Werner forms. -/
theorem werner_relative_site_erasure
    (γ a : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (ha : -1 ≤ a)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (hPos : 0 < NPT.q ((1-γ)/3) C)
    (hInput : NPT.q ((1+γ)/3) C ≤ a * NPT.q ((1-γ)/3) C) :
    ∃ k : WernerQutritFrameLabel,
      let D := wernerSiteProductContraction C (wernerQutritFrameLeft k) (wernerQutritFrameRight k)
      NPT.RankLE2 D ∧ 0 < NPT.q ((1-γ)/3) D ∧
        NPT.q ((1+γ)/3) D ≤ ((1+2*γ)*(1+a)-1) * NPT.q ((1-γ)/3) D := by
  let D k := wernerSiteProductContraction C (wernerQutritFrameLeft k) (wernerQutritFrameRight k)
  let w (k : WernerQutritFrameLabel) := wernerQutritFrameWeight k/3
  let E := wernerSiteWeightedTrace (fun _ => 1) C
  let u := (1-γ)/3
  let s := (1+γ)/3
  have hu : 0 < 9-3*u := by dsimp [u]; linarith
  have hs : 0 < 9-3*s := by dsimp [s]; linarith
  have hcontraction (t : ℝ) (ht : 0 < 9-3*t) :
      (∑ k, w k * NPT.q t (D k)) = wernerSiteSliceSum t C - (1/3)*NPT.q t E := by
    have h := werner_qutrit_frame_contraction_sum t ht C
    change (∑ k, (wernerQutritFrameWeight k/3) * NPT.q t (D k)) = _
    conv_lhs => enter [2,k]; rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, h]
    dsimp only [E]
    ring
  refine werner_relative_erasure_branch γ a hγ hγ' ha D
    (fun k => werner_site_product_contraction_rank_two C hC _ _)
    w (fun k => div_nonneg (werner_qutrit_frame_weight_nonneg k) (by norm_num)) E ?_ ?_ ?_
  · change NPT.q u E ≤ 6 * ∑ k, w k * NPT.q u (D k)
    rw [hcontraction u hu]
    exact (by linarith only [werner_absolute_tail_trace_cap γ hγ hγ' C hC])
  · change 0 < (∑ k, w k * NPT.q u (D k)) + (γ/3)*NPT.q u E
    rw [hcontraction u hu, werner_site_quadratic_split u hu C] at *
    dsimp only [u,E] at *
    linarith only [hPos]
  · change (∑ k, w k * NPT.q s (D k)) - (γ/3)*NPT.q s E ≤
      a*((∑ k, w k * NPT.q u (D k)) + (γ/3)*NPT.q u E)
    rw [hcontraction s hs, hcontraction u hu]
    change NPT.q s C ≤ a * NPT.q u C at hInput
    rw [werner_site_quadratic_split s hs C, werner_site_quadratic_split u hu C] at hInput
    dsimp only [s,u,E] at *
    linarith only [hInput]


/-- The first possible violating copy count has a small negative
margin even relative to the actual positive absolute tensor. -/
theorem werner_relative_first_margin
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hTail : NPT.EP ι 3 ((1+γ)/3))
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    -(2*γ/(1+2*γ)) * NPT.q ((1-γ)/3) C ≤ NPT.q ((1+γ)/3) C := by
  let U := NPT.q ((1-γ)/3) C
  let S := NPT.q ((1+γ)/3) C
  have hAbs : |S| ≤ U := werner_signed_abs_bound γ hγ hγ' C
  have hden : 0 < 1+2*γ := by linarith only [hγ]
  change -(2*γ/(1+2*γ))*U ≤ S
  by_cases hS : 0 ≤ S
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (by positivity) hden.le))
      ((abs_nonneg _).trans hAbs)).trans hS
  · have hU : 0 < U := lt_of_lt_of_le (abs_pos.mpr (ne_of_lt (lt_of_not_ge hS))) hAbs
    let a := S/U
    have ha : -1 ≤ a := (le_div_iff₀ hU).mpr (by
      simpa using (abs_le.mp hAbs).1)
    have hin : S ≤ a*U := by dsimp only [a]; rw [div_mul_cancel₀ _ hU.ne']
    obtain ⟨k, hD, hD0, hStep⟩ := werner_relative_site_erasure γ a hγ hγ' ha C hC hU hin
    have hq := hTail _ hD
    have hc : 0 ≤ (1+2*γ)*(1+a)-1 := by
      by_contra! hn
      exact (not_lt_of_ge (hq.trans hStep)) (mul_neg_of_neg_of_pos hn hD0)
    have hah : -(2*γ/(1+2*γ)) ≤ a := by
      rw [← neg_div]
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hc]
    exact (le_div_iff₀ hU).mp hah




private theorem slice_product_sum_sq {α : Type*} [Fintype α] (x y : α → ℂ) :
    Complex.normSq (∑ i, x i * y i) ≤
      (∑ i, Complex.normSq (x i)) * ∑ i, Complex.normSq (y i) := by
  have h := norm_sum_le Finset.univ (fun i => x i * y i)
  simp only [norm_mul] at h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  simpa only [Complex.normSq_eq_norm_sq] using
    (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hcs

private theorem slice_normSq_add (z w : ℂ) :
    Complex.normSq (z+w) = Complex.normSq z + Complex.normSq w + 2*(star z*w).re := by
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

/-- The trace of a product with two columns is bounded in every
dimension. This applies even when one of the columns vanishes. -/
theorem werner_two_column_matched_trace {α : Type*} [Fintype α]
    (x z y w : α → ℂ) :
    Complex.normSq (∑ i, (x i * y i + z i * w i)) ≤
      2 * ∑ i, ∑ j, Complex.normSq (x i * y j + z i * w j) := by
  let d := ∑ i, Complex.normSq (x i)
  let c := (∑ i, star (x i) * z i) / (d : ℂ)
  let z' (i : α) := z i - c*x i
  let y' (j : α) := y j + c*w j
  have hd : (∑ i, star (x i)*x i) = (d : ℂ) := by
    rw [show (d : ℂ) = ∑ i, (Complex.normSq (x i) : ℂ) by simp [d]]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, mul_comm]
  have hOrth : (∑ i, star (x i)*z' i) = 0 := by
    by_cases hZero : d = 0
    · have hx (i : α) : x i = 0 := by
        apply Complex.normSq_eq_zero.mp
        have hh : Complex.normSq (x i) ≤ d :=
          Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)
        rw [hZero] at hh
        exact le_antisymm hh (Complex.normSq_nonneg _)
      simp [hx]
    · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hZero
      simp only [z', mul_sub, Finset.sum_sub_distrib]
      have hc : (∑ i, star (x i)*(c*x i)) = c*(d : ℂ) := by
        rw [← hd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hc]
      simp only [c, div_mul_cancel₀ _ hd', sub_self]
  have hEntry (i j : α) : x i*y j+z i*w j = x i*y' j+z' i*w j := by
    dsimp [y', z']
    ring
  simp_rw [hEntry]
  have hCross :
      (∑ i, ∑ j, star (x i*y' j)*(z' i*w j)) = 0 := by
    calc
      _ = ∑ i, ∑ j, (star (x i)*z' i)*(star (y' j)*w j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul]
        ring
      _ = (∑ i, star (x i)*z' i) * ∑ j, star (y' j)*w j := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by rw [hOrth, zero_mul]
  have hCrossRe : (∑ i, ∑ j, (star (x i*y' j)*(z' i*w j)).re) = 0 := by
    simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hCross
  have hNorm : (∑ i, ∑ j, Complex.normSq (x i*y' j+z' i*w j)) =
      (∑ i, Complex.normSq (x i)) * (∑ j, Complex.normSq (y' j)) +
        (∑ i, Complex.normSq (z' i)) * (∑ j, Complex.normSq (w j)) := by
    simp only [slice_normSq_add, Complex.normSq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hCrossRe, mul_zero, add_zero]
  rw [hNorm, Finset.sum_add_distrib]
  have h := slice_normSq_add (∑ i, x i*y' i) (∑ i, z' i*w i)
  have hDiag : Complex.normSq ((∑ i, x i*y' i)+(∑ i, z' i*w i)) ≤
      2*(Complex.normSq (∑ i, x i*y' i)+Complex.normSq (∑ i, z' i*w i)) := by
    have hNeg : 0 ≤ Complex.normSq ((∑ i, x i*y' i)-(∑ i, z' i*w i)) :=
      Complex.normSq_nonneg _
    rw [sub_eq_add_neg, slice_normSq_add] at hNeg
    simp only [Complex.normSq_neg, mul_neg, Complex.neg_re] at hNeg
    linarith only [h,hNeg]
  exact hDiag.trans (mul_le_mul_of_nonneg_left
    (add_le_add (slice_product_sum_sq x y') (slice_product_sum_sq z' w)) (by norm_num))

/-- Summing matched products through the separable absolute tail
costs at most twice the sum over all cross pairs. The coefficient
is independent of the number of slices and of the tail length. -/
theorem werner_absolute_matched_slice_bound {α : Type*} [Fintype α]
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (A : α → Matrix (NPT.Idx ι 3) (Fin 2) ℂ)
    (B : α → Matrix (Fin 2) (NPT.Idx ι 3) ℂ) :
    NPT.q ((1-γ)/3) (∑ j, A j * B j) ≤
      2 * ∑ i, ∑ j, NPT.q ((1-γ)/3) (A i * B j) := by
  classical
  let t := (1-γ)/3
  have ht : 0 < 9-3*t := by dsimp [t]; linarith
  let f := wernerAbsoluteFrameLeft
  let g := wernerAbsoluteFrameRight
  let W (k : ι → WernerAbsoluteFrameLabel) := ∏ i, wernerAbsoluteFrameWeight γ (k i)
  let obs (k : ι → WernerAbsoluteFrameLabel) := wernerTailObserve (f ∘ k) (g ∘ k)
  have hEval (D : NPT.Op ι 3) :
      NPT.q t D = ∑ k, W k * Complex.normSq (obs k D) :=
    werner_q_product_frame t ht _ f g (werner_absolute_frame_entry γ) D
  have hPoint (k : ι → WernerAbsoluteFrameLabel) :
      Complex.normSq (obs k (∑ j, A j * B j)) ≤
        2 * ∑ i, ∑ j, Complex.normSq (obs k (A i * B j)) := by
    let a (i : α) (l : Fin 2) :=
      ∑ p : NPT.Idx ι 3, (∏ s, f (k s) (p s))*A i p l
    let b (j : α) (l : Fin 2) :=
      ∑ p : NPT.Idx ι 3, (∏ s, g (k s) (p s))*B j l p
    have hProduct (i j : α) : obs k (A i*B j) = a i 0*b j 0+a i 1*b j 1 := by
      simp only [obs, wernerTailObserve, Fintype.sum_prod_type,
        Finset.prod_mul_distrib, Function.comp_apply, Matrix.mul_apply,
        Fin.sum_univ_two, mul_add, Finset.sum_add_distrib, a, b]
      congr 1
      all_goals
        conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hSum : obs k (∑ j, A j*B j) = ∑ j, obs k (A j*B j) := by
      simp only [obs, wernerTailObserve, Matrix.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hSum]
    simp_rw [hProduct]
    exact werner_two_column_matched_trace (fun i => a i 0) (fun i => a i 1)
      (fun j => b j 0) (fun j => b j 1)
  change NPT.q t (∑ j, A j*B j) ≤ 2 * ∑ i, ∑ j, NPT.q t (A i*B j)
  simp_rw [hEval]
  calc
    _ ≤ ∑ k, W k * (2 * ∑ i, ∑ j, Complex.normSq (obs k (A i*B j))) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hPoint k)
        (Finset.prod_nonneg fun i _ => werner_absolute_frame_weight_nonneg γ hγ hγ' (k i))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring

end WernerNPT
