import WernerNPT.WernerTwoCopyPhysicalSectors

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT

local notation "P" => wernerQutritBellProjector
local notation "Q" => wernerQutritBellComplement
local notation "Local" => Matrix FixedWernerPair FixedWernerPair ℂ

private def pairFrontIndex (ι : Type*) :
    (FixedWernerPair × NPT.Idx ι 3) ≃ NPT.Idx (Bool ⊕ ι) 3 where
  toFun x := Sum.elim (fun b => if b then x.1.2 else x.1.1) x.2
  invFun x := ((x (.inl false),x (.inl true)),fun i => x (.inr i))
  left_inv x := by obtain ⟨⟨i,j⟩,w⟩ := x; rfl
  right_inv x := by
    funext i
    rcases i with b | i
    · cases b <;> rfl
    · rfl

private def oneFrontIndex (ι : Type*) (b : Bool) :
    (Fin 3 × NPT.Idx (Unit ⊕ ι) 3) ≃ NPT.Idx (Bool ⊕ ι) 3 where
  toFun x := Sum.elim (fun c => if c=b then x.1 else x.2 (.inl ())) (fun i => x.2 (.inr i))
  invFun x := (x (.inl b),Sum.elim (fun _ => x (.inl (!b))) (fun i => x (.inr i)))
  left_inv x := by
    obtain ⟨i,a⟩ := x
    apply Prod.ext
    · simp
    · funext j
      rcases j with ⟨⟩ | j
      · cases b <;> rfl
      · rfl
  right_inv x := by
    funext i
    rcases i with c | i
    · cases b <;> cases c <;> rfl
    · rfl

private theorem grouped_value_reindex {α β γ δ η θ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype η] [Fintype θ]
    (e : (α × γ) ≃ η) (f : (β × δ) ≃ θ)
    (K : Matrix (α × β) (α × β) ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix η θ ℂ) (M : Matrix (η × θ) (η × θ) ℂ)
    (hM : ∀ p q : (α × β) × (γ × δ),
      M (e (p.1.1,p.2.1), f (p.1.2,p.2.2)) (e (q.1.1,q.2.1), f (q.1.2,q.2.2)) =
        K p.1 q.1 * L p.2 q.2) :
    wernerGroupedTensorValue K L (C.submatrix e f) =
      wernerKernelValue M (fun p => C p.1 p.2) := by
  let a : ((α × β) × (γ × δ)) ≃ ((α × γ) × (β × δ)) :=
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let u := a.trans (Equiv.prodCongr e f)
  let v (p q : η × θ) := star (C p.1 p.2)*(M p q*C q.1 q.2)
  change (star (fun p => C (u p).1 (u p).2) ⬝ᵥ
    ((K⊗ₖL)*ᵥ fun p => C (u p).1 (u p).2)).re =
      wernerKernelValue M (fun p => C p.1 p.2)
  unfold wernerKernelValue
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,Matrix.kroneckerMap_apply, ← hM]
  change (∑ p, ∑ q, v (u p) (u q)).re = (∑ p, ∑ q, v p q).re
  congr 1
  exact Fintype.sum_equiv u _ _ fun p => Equiv.sum_comp u (v (u p))

private theorem qutrit_bell_pair_entry (p q : FixedWernerPair) :
    P p q = (wernerPairBellEntry p q : ℂ) := by
  by_cases h₁ : p.1=p.2 <;> by_cases h₂ : q.1=q.2 <;>
    simp [wernerQutritBellProjector,wernerBellRaw,wernerBellVector,Matrix.vecMulVec_apply,
      Complex.real_smul,wernerPairBellEntry,h₁,h₂]

private theorem qutrit_complement_pair_entry (p q : FixedWernerPair) :
    Q p q = (wernerPairComplementEntry p q : ℂ) := by
  simp only [wernerQutritBellComplement,Matrix.sub_apply,qutrit_bell_pair_entry,
    wernerPairComplementEntry,Rat.cast_sub]
  congr 1
  by_cases h : p=q <;> simp [Matrix.one_apply,h]

private theorem local_q_entry (p q : FixedWernerPair) :
    Q p q = ∑ k : WernerQutritFrameLabel, ((wernerQutritFrameWeight k/3 : ℝ) : ℂ) *
      ((star (wernerQutritFrameLeft k p.1)*star (wernerQutritFrameRight k p.2)) *
       star (star (wernerQutritFrameLeft k q.1)*star (wernerQutritFrameRight k q.2))) := by
  have he : p=q ↔ p.1=q.1 ∧ p.2=q.2 := Prod.ext_iff
  have hQ : Q p q = Complex.ofReal (oneCopyCoefficient (1/3) p.1 p.2 q.1 q.2) := by
    rw [qutrit_complement_pair_entry]
    simp only [wernerPairComplementEntry,wernerPairBellEntry,oneCopyCoefficient,← he,
      Rat.cast_sub,Complex.ofReal_sub]
    by_cases h : p=q <;> by_cases h₁ : p.1=p.2 <;> by_cases h₂ : q.1=q.2 <;>
      norm_num [h,h₁,h₂]
  calc
    _ = (1/3 : ℂ)*(3*Complex.ofReal (oneCopyCoefficient (1/3) p.1 p.2 q.1 q.2)) := by rw [hQ]; ring
    _ = _ := by
      rw [werner_qutrit_frame_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat, star_mul, star_star]
      ring

private theorem pair_tensor_entry (L M : Local) (p q : FixedWernerPair × FixedWernerPair) :
    wernerQutritPairTensorKernel L M p q =
      L (p.1.1,p.2.1) (q.1.1,q.2.1) * M (p.1.2,p.2.2) (q.1.2,q.2.2) :=
  rfl

section SignedPair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation on two retained spectral factors with the genuine
signed Werner kernel on the complement. -/
noncomputable def wernerSignedPairValue (t : ℝ) (C : NPT.Op (Bool ⊕ ι) 3) (L M : Local) : ℝ :=
  wernerGroupedTensorValue (wernerQutritPairTensorKernel L M) (wernerBellTensor Finset.univ t)
    (C.submatrix (pairFrontIndex ι) (pairFrontIndex ι))

private noncomputable def signedPairKernel (t : ℝ) (L M : Local) :
    Matrix (QutritBipartiteIndex (Bool ⊕ ι)) (QutritBipartiteIndex (Bool ⊕ ι)) ℂ :=
  Matrix.of fun p q =>
    L (wernerSitePairAt (.inl false) p) (wernerSitePairAt (.inl false) q) *
    M (wernerSitePairAt (.inl true) p) (wernerSitePairAt (.inl true) q) *
      ∏ i : ι, wernerLocalBellKernel t (wernerSitePairAt (.inr i) p) (wernerSitePairAt (.inr i) q)

private theorem signed_pair_value_entries (t : ℝ) (C : NPT.Op (Bool ⊕ ι) 3) (L M : Local) :
    wernerSignedPairValue t C L M =
      wernerKernelValue (signedPairKernel t L M) (fun p => C p.1 p.2) := by
  unfold wernerSignedPairValue
  apply grouped_value_reindex
  intro p q
  rfl

private theorem signed_pair_value_branches {α ζ : Type*} [Fintype α] [Fintype ζ] (t : ℝ)
    (hden : 0 < 9-3*t) (hrest : NPT.EP ι 3 t)
    (K : Matrix (α × α) (α × α) ℂ)
    (w : ζ → ℝ) (f g : ζ → α → ℂ) (hw : ∀ k, 0 ≤ w k)
    (hK : K = ∑ k, w k • vecMulVec (fun p => f k p.1*g k p.2)
        (star (fun p => f k p.1*g k p.2)))
    (C : Matrix (α × NPT.Idx ι 3) (α × NPT.Idx ι 3) ℂ)
    (hC : ∃ A B : Matrix (α × NPT.Idx ι 3) (Fin 2) ℂ, C = A*Bᴴ) :
    0 ≤ wernerGroupedTensorValue K (wernerBellTensor Finset.univ t) C := by
  rw [werner_grouped_tensor_product_frame _ _ w f g hK]
  apply Finset.sum_nonneg
  intro k _
  let D := wernerGroupedProductContraction (f k) (g k) C
  have hD : NPT.RankLE2 D := by
    obtain ⟨A,B,h⟩ := hC
    dsimp [D]
    rw [h]
    exact werner_grouped_product_contraction_rank_two _ _ A B
  change 0 ≤ w k * wernerKernelValue (wernerBellTensor Finset.univ t) (fun p => D p.1 p.2)
  rw [show wernerKernelValue (wernerBellTensor Finset.univ t) (fun p => D p.1 p.2) = NPT.q t D from
    werner_bell_tensor_value t hden D]
  exact mul_nonneg (hw k) (hrest D hD)

private theorem signed_pair_even_tests (t : ℝ) (hden : 0 < 9-3*t)
    (C : NPT.Op (Bool ⊕ ι) 3) (hC : NPT.RankLE2 C) (hrest : NPT.EP ι 3 t) :
    0 ≤ wernerSignedPairValue t C Q Q ∧
    0 ≤ wernerSignedPairValue t C Q Q+8*wernerSignedPairValue t C P P := by
  let e := pairFrontIndex ι
  let D := C.submatrix e e
  have hD : ∃ A B : Matrix (FixedWernerPair × NPT.Idx ι 3) (Fin 2) ℂ, D = A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix e id,B.submatrix e id,rfl⟩
  refine ⟨?_, ?_⟩
  · let w := wernerPairGammaWeight 0
    let f (k : WernerPairGammaFrameLabel) (i : FixedWernerPair) := wernerPairGammaLeft k i.1 i.2
    let g (k : WernerPairGammaFrameLabel) (i : FixedWernerPair) := wernerPairGammaRight k i.1 i.2
    have hK : wernerQutritPairTensorKernel Q Q =
        ∑ k, w k • vecMulVec (fun p => f k p.1*g k p.2) (star (fun p => f k p.1*g k p.2)) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simpa [pair_tensor_entry,qutrit_complement_pair_entry,w,f,g,Matrix.sum_apply,
        Matrix.smul_apply,Complex.real_smul,Matrix.vecMulVec_apply,Pi.star_apply] using
        werner_pair_gamma_product_resolution 0 ((a.1,b.1),(a.2,b.2)) ((c.1,d.1),(c.2,d.2))
    exact signed_pair_value_branches t hden hrest _ w f g
      (fun k => werner_pair_gamma_weight_nonneg 0 (by norm_num) (by norm_num) k) hK D hD
  · let w (k : WernerPairEvenFrameLabel) := (wernerPairEvenWeight k : ℝ)
    let f (k : WernerPairEvenFrameLabel) (i : FixedWernerPair) := wernerPairEvenLeft k i.1 i.2
    let g (k : WernerPairEvenFrameLabel) (i : FixedWernerPair) := wernerPairEvenRight k i.1 i.2
    let K := wernerQutritPairTensorKernel Q Q+(8 : ℝ) • wernerQutritPairTensorKernel P P
    have hK : K = ∑ k, w k • vecMulVec (fun p => f k p.1*g k p.2) (star (fun p => f k p.1*g k p.2)) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simpa [K,pair_tensor_entry,qutrit_complement_pair_entry,qutrit_bell_pair_entry,
        wernerPairEvenKernel, Rat.cast_add,Rat.cast_mul,w,f,g,Matrix.sum_apply,Matrix.smul_apply,
        Complex.real_smul,Matrix.vecMulVec_apply,Pi.star_apply,mul_assoc] using
        werner_pair_even_product_resolution ((a.1,b.1),(a.2,b.2)) ((c.1,d.1),(c.2,d.2))
    have h := signed_pair_value_branches t hden hrest K w f g
      (fun k => by
        change 0 ≤ (wernerPairEvenWeight k : ℝ)
        exact_mod_cast werner_pair_even_weight_nonneg k) hK D hD
    let L := wernerBellTensor (Finset.univ : Finset ι) t
    have hTensor : K⊗ₖL = (wernerQutritPairTensorKernel Q Q⊗ₖL) +
        (8 : ℝ) • (wernerQutritPairTensorKernel P P⊗ₖL) := by
      ext p q
      simp only [K,Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
      ring
    unfold wernerSignedPairValue wernerGroupedTensorValue
    change 0 ≤ wernerGroupedTensorValue K L D at h
    unfold wernerGroupedTensorValue at h
    rw [hTensor] at h
    simpa only [wernerKernelValue,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
      Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

private theorem signed_single_test (t : ℝ) (hden : 0 < 9-3*t)
    (C : NPT.Op (Bool ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (hrest : NPT.EP (Unit ⊕ ι) 3 t) (b : Bool) :
    0 ≤ wernerSignedPairValue t C
      (if b then wernerLocalBellKernel t else Q) (if b then Q else wernerLocalBellKernel t) := by
  let e := oneFrontIndex ι b
  let D := C.submatrix e e
  have hD : ∃ A B : Matrix (Fin 3 × NPT.Idx (Unit ⊕ ι) 3) (Fin 2) ℂ, D = A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix e id,B.submatrix e id,rfl⟩
  have heval :
      wernerGroupedTensorValue Q (wernerBellTensor Finset.univ t) D =
        wernerSignedPairValue t C
          (if b then wernerLocalBellKernel t else Q) (if b then Q else wernerLocalBellKernel t) := by
    rw [signed_pair_value_entries]
    apply grouped_value_reindex
    intro p q
    cases b <;>
      simp [e,oneFrontIndex,signedPairKernel,wernerBellTensor,Fintype.prod_sum_type,wernerSitePairAt,
        mul_left_comm, mul_assoc]
  rw [← heval]
  let f (k : WernerQutritFrameLabel) (i : Fin 3) := star (wernerQutritFrameLeft k i)
  let g (k : WernerQutritFrameLabel) (i : Fin 3) := star (wernerQutritFrameRight k i)
  let w (k : WernerQutritFrameLabel) := wernerQutritFrameWeight k/3
  have hK : Q = ∑ k, w k • vecMulVec (fun p => f k p.1*g k p.2)
      (star (fun p => f k p.1*g k p.2)) := by
    ext p q
    simpa only [w,f,g,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Complex.real_smul] using local_q_entry p q
  exact signed_pair_value_branches t hden hrest Q w f g
    (fun k => div_nonneg (werner_qutrit_frame_weight_nonneg k) (by norm_num)) hK D hD

private theorem left_sub_scaled (t g : ℝ) (C : NPT.Op (Bool ⊕ ι) 3) (L M R : Local) :
    wernerSignedPairValue t C (L-g • M) R =
      wernerSignedPairValue t C L R-g*wernerSignedPairValue t C M R := by
  have h : signedPairKernel (ι := ι) t (L-g • M) R =
      signedPairKernel t L R-g • signedPairKernel t M R := by
    ext p q
    simp only [signedPairKernel,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  simp only [signed_pair_value_entries,h,wernerKernelValue,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_smul,Complex.sub_re,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem right_sub_scaled (t g : ℝ) (C : NPT.Op (Bool ⊕ ι) 3) (L M R : Local) :
    wernerSignedPairValue t C L (M-g • R) =
      wernerSignedPairValue t C L M-g*wernerSignedPairValue t C L R := by
  have h : signedPairKernel (ι := ι) t L (M-g • R) =
      signedPairKernel t L M-g • signedPairKernel t L R := by
    ext p q
    simp only [signedPairKernel,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  simp only [signed_pair_value_entries,h,wernerKernelValue,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_smul,Complex.sub_re,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem signed_local_entry (g : ℝ) :
    wernerLocalBellKernel ((1+g)/3) = Q-g • P := by
  ext p q
  simp only [wernerLocalBellKernel,wernerQutritBellComplement,wernerQutritBellProjector,
    Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

private theorem signed_pair_full (t : ℝ) (hden : 0 < 9-3*t) (C : NPT.Op (Bool ⊕ ι) 3) :
    wernerSignedPairValue t C (wernerLocalBellKernel t) (wernerLocalBellKernel t) = NPT.q t C := by
  rw [signed_pair_value_entries]
  have h : signedPairKernel (ι := ι) t (wernerLocalBellKernel t) (wernerLocalBellKernel t) =
      wernerBellTensor Finset.univ t := by
    ext p q
    simp only [signedPairKernel,wernerBellTensor,Matrix.of_apply,Fintype.prod_sum_type,Fintype.prod_bool]
    ring
  rw [h]
  exact werner_bell_tensor_value t hden C

/-- With a shorter-copy signed tail, the correlated product frame
bounds the second difference of turning the two chosen sites into Q.
The loss in this comparison is quadratic in the physical tilt. -/
theorem werner_signed_pair_curvature (g : ℝ) (hg : g < 8)
    (C : NPT.Op (Bool ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (hrest : NPT.EP ι 3 ((1+g)/3)) :
    let t := (1+g)/3
    let L := wernerLocalBellKernel t
    let v := wernerSignedPairValue t C
    v Q L+v L Q ≤ NPT.q t C+(1+g^2/8)*v Q Q := by
  dsimp only
  let t := (1+g)/3
  have hden : 0 < 9-3*t := by dsimp [t]; linarith
  have hEven := (signed_pair_even_tests t hden C hC hrest).2
  have hCorr := mul_nonneg (sq_nonneg g) hEven
  change wernerSignedPairValue t C Q (wernerLocalBellKernel t)+
    wernerSignedPairValue t C (wernerLocalBellKernel t) Q ≤
      NPT.q t C+(1+g^2/8)*wernerSignedPairValue t C Q Q
  rw [← signed_pair_full t hden C]
  simp only [t, signed_local_entry, left_sub_scaled, right_sub_scaled]
  nlinarith only [hCorr]

/-- Necessary signed weights on every selected pair at a first
negative copy count, using two shorter-copy positivity assumptions. -/
theorem werner_signed_pair_first_failure_bounds (g : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (C : NPT.Op (Bool ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (hrest : NPT.EP ι 3 ((1+g)/3)) (hone : NPT.EP (Unit ⊕ ι) 3 ((1+g)/3))
    (hneg : NPT.q ((1+g)/3) C < 0) :
    let v := wernerSignedPairValue ((1+g)/3) C
    let x := v Q Q
    let y := v P Q
    let z := v Q P
    let w := v P P
    0 < x ∧ -x/8 ≤ w ∧ g*w < y ∧ g*w < z ∧
      (1-g^2/8)*x < g*(y+z) ∧
      0 ≤ min (x-g*y) (x-g*z) ∧ min (x-g*y) (x-g*z) < (1/2+g^2/16)*x := by
  dsimp only
  let t := (1+g)/3
  let x := wernerSignedPairValue t C Q Q
  let y := wernerSignedPairValue t C P Q
  let z := wernerSignedPairValue t C Q P
  let w := wernerSignedPairValue t C P P
  change 0 < x ∧ -x/8 ≤ w ∧ g*w < y ∧ g*w < z ∧
    (1-g^2/8)*x < g*(y+z) ∧
      0 ≤ min (x-g*y) (x-g*z) ∧ min (x-g*y) (x-g*z) < (1/2+g^2/16)*x
  have hden : 0 < 9-3*t := by dsimp [t]; linarith
  have hEven := signed_pair_even_tests t hden C hC hrest
  have hx : 0 ≤ x := hEven.1
  have hw8 : 0 ≤ x+8*w := hEven.2
  have hW : -x/8 ≤ w := by linarith only [hw8]
  have h₁ := signed_single_test t hden C hC hone true
  have h₂ := signed_single_test t hden C hC hone false
  simp only [Bool.false_eq_true,ite_true,ite_false] at h₁ h₂
  rw [signed_local_entry,left_sub_scaled] at h₁
  rw [signed_local_entry,right_sub_scaled] at h₂
  change 0 ≤ x-g*y at h₁
  change 0 ≤ x-g*z at h₂
  have hN : x-g*(y+z)+g^2*w < 0 := by
    rw [← signed_pair_full t hden C] at hneg
    simp only [t, signed_local_entry, left_sub_scaled, right_sub_scaled] at hneg
    nlinarith only [hneg]
  have hPos : 0 < x := by
    by_contra! hzero
    have he : x = 0 := le_antisymm hzero hx
    rw [he] at h₁ h₂ hw8 hN
    have hwy : 0 ≤ g^2*w := mul_nonneg (sq_nonneg g) (by linarith only [hw8])
    nlinarith only [h₁,h₂,hwy,hN]
  have hy : g*w < y := by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith only [hN,h₂]
  have hz : g*w < z := by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith only [hN,h₁]
  have hq := mul_le_mul_of_nonneg_left hW (sq_nonneg g)
  have hsum : x-g*y+(x-g*z) < (1+g^2/8)*x := by
    linarith only [hN,hq]
  refine ⟨hPos,hW,hy,hz,by linarith only [hN,hq],le_min h₁ h₂,?_⟩
  by_contra! hboth
  linarith only [hsum,(le_min_iff.mp hboth).1,(le_min_iff.mp hboth).2]

end SignedPair

section Clamped

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private noncomputable def clampedQKernel (t : ℝ) (S : Finset ι) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  Matrix.of fun p q =>
    ∏ i, (if i ∈ S then Q else wernerLocalBellKernel t) (wernerSitePairAt i p) (wernerSitePairAt i q)

/-- The original physical expectation after replacing the signed
factor by Q at precisely the clamped sites. -/
noncomputable def wernerClampedQValue (t : ℝ) (C : NPT.Op ι 3) (S : Finset ι) : ℝ :=
  wernerKernelValue (clampedQKernel t S) (fun p => C p.1 p.2)

private def frontPairMask (e : ι ≃ Bool ⊕ κ) (a b : Bool) : Finset ι :=
    (if a then {e.symm (.inl false)} else ∅) ∪ (if b then {e.symm (.inl true)} else ∅)

private def wordReindex (e : ι ≃ κ) : NPT.Idx κ 3 ≃ NPT.Idx ι 3 :=
  ⟨fun x i => x (e i), fun x i => x (e.symm i), fun x => by funext i; simp,
    fun x => by funext i; simp⟩

private theorem clamped_pair_value_reindex (t : ℝ) (C : NPT.Op ι 3) (e : ι ≃ Bool ⊕ κ)
    (a b : Bool) :
    wernerClampedQValue t C (frontPairMask e a b) =
      wernerSignedPairValue t (C.submatrix (wordReindex e) (wordReindex e))
        (if a then Q else wernerLocalBellKernel t) (if b then Q else wernerLocalBellKernel t) := by
  rw [signed_pair_value_entries, wernerClampedQValue]
  let u := Equiv.prodCongr (wordReindex e) (wordReindex e)
  let L := if a then Q else wernerLocalBellKernel t
  let R := if b then Q else wernerLocalBellKernel t
  let K := clampedQKernel t (frontPairMask e a b)
  have hm : signedPairKernel (ι := κ) t L R = K.submatrix u u := by
    ext p q
    let f (i : ι) : ℂ := (if i ∈ frontPairMask e a b then Q else wernerLocalBellKernel t)
      (wernerSitePairAt i (u p)) (wernerSitePairAt i (u q))
    change _ = ∏ i, f i
    rw [← Equiv.prod_comp e.symm f,Fintype.prod_sum_type,Fintype.prod_bool]
    cases a <;> cases b <;>
      simp [signedPairKernel, f, u, wordReindex, wernerSitePairAt, frontPairMask, L, R, mul_comm]
  rw [show signedPairKernel t (if a then Q else wernerLocalBellKernel t)
      (if b then Q else wernerLocalBellKernel t) = K.submatrix u u from hm]
  simp only [wernerKernelValue, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    Matrix.submatrix_apply]
  let f (p q : QutritBipartiteIndex ι) := star (C p.1 p.2)*(K p q*C q.1 q.2)
  change (∑ p, ∑ q, f p q).re = (∑ p, ∑ q, f (u p) (u q)).re
  congr 1
  exact (Fintype.sum_equiv u _ _ fun p => Equiv.sum_comp u (f (u p))).symm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem rank_two_word_reindex (e : ι ≃ κ) (C : NPT.Op ι 3)
    (hC : NPT.RankLE2 C) :
    NPT.RankLE2 (C.submatrix (wordReindex e) (wordReindex e)) := by
  obtain ⟨A,B,rfl⟩ := hC
  exact ⟨A.submatrix (wordReindex e) id,B.submatrix (wordReindex e) id,rfl⟩

private theorem copy_ep_reindex (t : ℝ) (hden : 0 < 9-3*t)
    (e : ι ≃ κ) (h : NPT.EP ι 3 t) : NPT.EP κ 3 t := by
  intro C hC
  have hq : NPT.q t (C.submatrix (wordReindex e.symm) (wordReindex e.symm)) = NPT.q t C :=
    werner_q_copy_reindex e.symm t hden C
  rw [← hq]
  exact h _ (rank_two_word_reindex e.symm C hC)

private def chooseFrontPair (i j : ι) (hij : i ≠ j) :
    ι ≃ Bool ⊕ {k : ι // k ≠ i ∧ k ≠ j} where
  toFun k := if hi : k = i then .inl false else if hj : k = j then .inl true else .inr ⟨k,hi,hj⟩
  invFun := Sum.elim (fun b => if b then j else i) Subtype.val
  left_inv k := by
    by_cases hi : k = i
    · simp [hi]
    · by_cases hj : k = j <;> simp [hi,hj,hij.symm]
  right_inv k := by
    rcases k with b | k
    · cases b <;> simp [hij.symm]
    · simp [k.property.1,k.property.2]

/-- Every two distinct sites of a first possible fixed-parameter
counterexample obey the same quadratic signed difference bound. -/
theorem werner_fixed_first_failure_clamped_pair (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0) (i j : ι) (hij : i ≠ j) :
    let g : ℝ := (1/2)^256
    let A := wernerClampedQValue fixedWernerParameter C
    0 ≤ A {i} ∧ 0 ≤ A {j} ∧ 0 < A {i,j} ∧
      A {i}+A {j} ≤ NPT.q fixedWernerParameter C+(1+g^2/8)*A {i,j} ∧
      min (A {i}) (A {j}) < (1/2+g^2/16)*A {i,j} := by
  classical
  dsimp only
  let μ := {k : ι // k ≠ i ∧ k ≠ j}
  let e : ι ≃ Bool ⊕ μ := chooseFrontPair i j hij
  let D := C.submatrix (wordReindex e) (wordReindex e)
  let g : ℝ := (1/2)^256
  let t := fixedWernerParameter
  let K := wernerLocalBellKernel t
  let A := wernerClampedQValue t C
  have hg : 0 < g := by positivity
  have hg' : g ≤ 1 := by norm_num [g]
  have hden : 0 < 9-3*t := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  have hCount : Fintype.card ι = 2+Fintype.card μ := by
    simpa only [Fintype.card_sum,Fintype.card_bool] using Fintype.card_congr e
  have hshort₂ : NPT.EP μ 3 t :=
    copy_ep_reindex t hden (Fintype.equivOfCardEq (by simp)) (hshort (Fintype.card μ) (by omega))
  have hshort₁ : NPT.EP (Unit ⊕ μ) 3 t :=
    copy_ep_reindex t hden (Fintype.equivOfCardEq (by simp))
      (hshort (Fintype.card (Unit ⊕ μ)) (by simp only [Fintype.card_sum,Fintype.card_unit]; omega))
  have hD : NPT.RankLE2 D := rank_two_word_reindex e C hC
  have hq : NPT.q t D = NPT.q t C := werner_q_copy_reindex e t hden C
  have hnD : NPT.q t D < 0 := hq ▸ hneg
  have hI : A {i} = wernerSignedPairValue t D Q K := by
    have h := clamped_pair_value_reindex t C e true false
    simpa [A,D,K,e,chooseFrontPair,frontPairMask] using h
  have hJ : A {j} = wernerSignedPairValue t D K Q := by
    have h := clamped_pair_value_reindex t C e false true
    simpa [A,D,K,e,chooseFrontPair,frontPairMask] using h
  have hIJ : A {i,j} = wernerSignedPairValue t D Q Q := by
    have h := clamped_pair_value_reindex t C e true true
    simpa [A,D,K,e,chooseFrontPair,frontPairMask,Finset.singleton_union] using h
  have h₁ := signed_single_test t hden D hD hshort₁ false
  have h₂ := signed_single_test t hden D hD hshort₁ true
  have ha : 0 ≤ A {i} := by
    rw [hI]
    exact h₁
  have hb : 0 ≤ A {j} := by
    rw [hJ]
    exact h₂
  have hab : 0 < A {i,j} := by
    rw [hIJ]
    exact (werner_signed_pair_first_failure_bounds g hg hg' D hD hshort₂ hshort₁ hnD).1
  have hc : A {i}+A {j} ≤ NPT.q t C+(1+g^2/8)*A {i,j} := by
    rw [hI,hJ,hIJ,← hq]
    exact werner_signed_pair_curvature g (by linarith) D hD hshort₂
  refine ⟨ha,hb,hab,hc,?_⟩
  by_contra! hboth
  linarith only [hc,hneg,(le_min_iff.mp hboth).1,(le_min_iff.mp hboth).2]

end Clamped

/-- Failure of the all-copy claim would produce a genuine minimal
negative witness beyond the verified finite window. -/
theorem werner_first_failure_minimal_paired (h : ¬ AllCopyFixedCandidate) :
    ∃ n : ℕ, 7*2^253 < n ∧ (∀ m < n, NPT.EP (Fin m) 3 fixedWernerParameter) ∧
      ∃ C : NPT.Op (Fin n) 3, NPT.RankLE2 C ∧ NPT.q fixedWernerParameter C < 0 := by
  classical
  have hb : ∃ n : ℕ, ¬ NPT.EP (Fin n) 3 fixedWernerParameter := not_forall.mp h
  let n := Nat.find hb
  have hn : ¬ NPT.EP (Fin n) 3 fixedWernerParameter := Nat.find_spec hb
  refine ⟨n, ?_, ?_, ?_⟩
  · by_contra! hs
    exact hn (fixed_werner_paired_finite_undistillable n hs)
  · intro m hm
    by_contra hc
    exact (not_le_of_gt hm) (Nat.find_min' hb hc)
  · unfold NPT.EP at hn
    push Not at hn
    exact hn

section FullClamping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def clampedWord (S : Finset ι) :
    (NPT.Idx ↥S 3 × NPT.Idx {i : ι // i ∉ S} 3) ≃ NPT.Idx ι 3 where
  toFun x i := if hi : i ∈ S then x.1 ⟨i,hi⟩ else x.2 ⟨i,hi⟩
  invFun x := (fun i => x i.1,fun i => x i.1)
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp [i.property]
  right_inv x := by funext i; by_cases h : i ∈ S <;> simp [h]

private def clampedCopies (S : Finset ι) : ι ≃ ↥S ⊕ {i : ι // i ∉ S} where
  toFun i := if h : i ∈ S then .inl ⟨i,h⟩ else .inr ⟨i,h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by by_cases h : i ∈ S <;> simp [h]
  right_inv i := by rcases i with i | i <;> simp [i.property]

private theorem all_q_frame_entry (a b : QutritBipartiteIndex ι) :
    wernerBellTensor Finset.univ (1/3) a b =
      ∑ k : ι → WernerQutritFrameLabel,
        ((∏ i, wernerQutritFrameWeight (k i)/3 : ℝ) : ℂ) *
          (((∏ i, star (wernerQutritFrameLeft (k i) (a.1 i))) *
            (∏ i, star (wernerQutritFrameRight (k i) (a.2 i)))) *
          star ((∏ i, star (wernerQutritFrameLeft (k i) (b.1 i))) *
            (∏ i, star (wernerQutritFrameRight (k i) (b.2 i))))) := by
  have hQ : wernerLocalBellKernel (1/3) = Q := rfl
  simp only [wernerBellTensor,Matrix.of_apply,hQ,wernerSitePairAt]
  simp_rw [local_q_entry]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [star_mul,Finset.prod_mul_distrib,Complex.star_def,← map_prod,Complex.ofReal_prod]

private theorem clamped_empty_eq_q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (hden : 0 < 9-3*t) (C : NPT.Op ι 3) :
    wernerClampedQValue t C ∅ = NPT.q t C := by
  have h : clampedQKernel t (∅ : Finset ι) = wernerBellTensor (Finset.univ : Finset ι) t := by
    ext a b
    simp [clampedQKernel,wernerBellTensor]
  rw [wernerClampedQValue,h]
  exact werner_bell_tensor_value t hden C

private def clampRestEmbedding (S : Finset ι) : {i : ι // i ∉ S} ↪ ι :=
  ⟨Subtype.val, Subtype.val_injective⟩

private noncomputable def clampWeight {α : Type*} [Fintype α]
    (k : α → WernerQutritFrameLabel) : ℝ :=
  ∏ i, wernerQutritFrameWeight (k i)/3

private def clampLeft {α : Type*} [Fintype α]
    (k : α → WernerQutritFrameLabel) (a : NPT.Idx α 3) : ℂ :=
  ∏ i, star (wernerQutritFrameLeft (k i) (a i))

private def clampRight {α : Type*} [Fintype α]
    (k : α → WernerQutritFrameLabel) (a : NPT.Idx α 3) : ℂ :=
  ∏ i, star (wernerQutritFrameRight (k i) (a i))

private theorem clampWeight_nonneg {α : Type*} [Fintype α] (k : α → WernerQutritFrameLabel) :
    0 ≤ clampWeight k :=
  Finset.prod_nonneg fun i _ => div_nonneg (werner_qutrit_frame_weight_nonneg _) (by norm_num)

private noncomputable def clampedConditional (C : NPT.Op ι 3) (S : Finset ι)
    (k : ↥S → WernerQutritFrameLabel) : NPT.Op {i : ι // i ∉ S} 3 :=
  wernerGroupedProductContraction (clampLeft k) (clampRight k)
    (C.submatrix (clampedWord S) (clampedWord S))

private theorem clampedConditional_rank (C : NPT.Op ι 3) (S : Finset ι)
    (hC : NPT.RankLE2 C) (k : ↥S → WernerQutritFrameLabel) :
    NPT.RankLE2 (clampedConditional C S k) := by
  obtain ⟨A,B,rfl⟩ := hC
  let e := clampedWord S
  change NPT.RankLE2 (wernerGroupedProductContraction _ _
    (A.submatrix e id * (B.submatrix e id)ᴴ))
  exact werner_grouped_product_contraction_rank_two _ _ _ _

private theorem clamped_background_sum (t : ℝ) (C : NPT.Op ι 3) (S : Finset ι)
    (T : Finset {i : ι // i ∉ S}) :
    wernerClampedQValue t C (S ∪ T.map (clampRestEmbedding S)) =
      ∑ k : ↥S → WernerQutritFrameLabel,
        clampWeight k * wernerClampedQValue t (clampedConditional C S k) T := by
  let α := ↥S
  let β := {i : ι // i ∉ S}
  let e := clampedWord S
  let D := C.submatrix e e
  let K : Matrix (QutritBipartiteIndex α) (QutritBipartiteIndex α) ℂ :=
    wernerBellTensor Finset.univ (1/3)
  let L := clampedQKernel t T
  have hinside (i : α) : i.1 ∈ S ∪ T.map (clampRestEmbedding S) :=
    Finset.mem_union_left _ i.2
  have houtside (i : β) : i.1 ∈ S ∪ T.map (clampRestEmbedding S) ↔ i ∈ T := by
    simp [i.property,clampRestEmbedding]
  have hvalue : wernerGroupedTensorValue K L D =
      wernerClampedQValue t C (S ∪ T.map (clampRestEmbedding S)) := by
    unfold wernerClampedQValue
    apply grouped_value_reindex
    intro p q
    let j := clampedCopies S
    let A := (e (p.1.1,p.2.1),e (p.1.2,p.2.2))
    let B := (e (q.1.1,q.2.1),e (q.1.2,q.2.2))
    let f (i : ι) := (if i ∈ S ∪ T.map (clampRestEmbedding S) then Q else wernerLocalBellKernel t)
      (wernerSitePairAt i A) (wernerSitePairAt i B)
    change (∏ i, f i) = _
    rw [← Equiv.prod_comp j.symm f,Fintype.prod_sum_type]
    simp only [K,L,wernerBellTensor,clampedQKernel,Matrix.of_apply]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [f,j,clampedCopies,Equiv.coe_fn_symm_mk,Sum.elim_inl,hinside,ite_true,A,B,e,
        clampedWord,Equiv.coe_fn_mk,wernerSitePairAt,dite_eq_left i.property]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [f,j,clampedCopies,Equiv.coe_fn_symm_mk,Sum.elim_inr,houtside,A,B,e,
        clampedWord,Equiv.coe_fn_mk,wernerSitePairAt,dite_eq_right i.property]
  have hK : K = ∑ k, clampWeight k •
      vecMulVec (fun p => clampLeft k p.1*clampRight k p.2)
        (star (fun p => clampLeft k p.1*clampRight k p.2)) := by
    ext a b
    simpa only [K,clampWeight,clampLeft,clampRight,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.vecMulVec_apply,Pi.star_apply,Complex.real_smul] using all_q_frame_entry a b
  rw [← hvalue,werner_grouped_tensor_product_frame _ _ clampWeight clampLeft clampRight hK]
  rfl

/-- Clamping the selected sites transfers positivity from the
physical signed remainder. -/
theorem werner_clamped_q_value_nonneg (t : ℝ) (hden : 0 < 9-3*t)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (S : Finset ι) (hrest : NPT.EP {i : ι // i ∉ S} 3 t) :
    0 ≤ wernerClampedQValue t C S := by
  have h := clamped_background_sum t C S ∅
  simp only [Finset.map_empty,Finset.union_empty,clamped_empty_eq_q t hden] at h
  rw [h]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (clampWeight_nonneg k) (hrest _ (clampedConditional_rank C S hC k))

private theorem clamp_kernel_value_weighted_sum {α ζ : Type*} [Fintype α] [Fintype ζ]
    (K : ζ → Matrix α α ℂ) (w : ζ → ℝ) (z : α → ℂ) :
    wernerKernelValue (∑ j, w j • K j) z =
      ∑ j, w j*wernerKernelValue (K j) z := by
  have h : (∑ j, w j • K j) *ᵥ z = ∑ j, w j • (K j *ᵥ z) := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply,
      Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, mul_assoc, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [wernerKernelValue,h,dotProduct_sum,Complex.re_sum,dotProduct_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem scaled_weakening_local (g x : ℝ) (hx : 0 ≤ x) :
    (1+x) • wernerLocalBellKernel ((1+g/(1+x))/3) =
      wernerLocalBellKernel ((1+g)/3) + x • Q := by
  rw [signed_local_entry,signed_local_entry,smul_sub,smul_smul, mul_div_cancel₀ _ (by linarith : 1+x ≠ 0)]
  rw [add_smul,one_smul]
  abel

private theorem clamped_prod_partition (S : Finset ι) (f g : ι → ℂ) :
    (∏ i, if i ∈ S then f i else g i) = (∏ i ∈ S, f i)*∏ i ∈ Finset.univ \ S, g i := by
  calc
    _ = (∏ i, if i ∈ S then f i else 1)*(∏ i, if i ∉ S then g i else 1) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
    _ = _ := by
      rw [← Finset.prod_filter, ← Finset.prod_filter]
      congr 1 <;> congr 1 <;> ext i <;> simp

/-- Exact positive-axis reparameterization of the same physical
test, with coefficients equal to its signed Q-clamped values. -/
theorem werner_clamped_weakening_expansion (g x : ℝ) (hg : g < 8) (hx : 0 ≤ x)
    (C : NPT.Op ι 3) :
    (1+x)^Fintype.card ι*NPT.q ((1+g/(1+x))/3) C =
      ∑ S : Finset ι, x^S.card * wernerClampedQValue ((1+g)/3) C S := by
  let t := (1+g)/3
  let u := (1+g/(1+x))/3
  have hu : 0 < 9-3*u := by
    dsimp [u]
    have ht : g/(1+x) < 8 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hK : ((1+x)^Fintype.card ι : ℝ) • wernerBellTensor Finset.univ u =
      ∑ S : Finset ι, x^S.card • clampedQKernel t S := by
    ext a b
    simp only [Matrix.smul_apply,Complex.real_smul,wernerBellTensor,Matrix.of_apply,Matrix.sum_apply,
      Complex.ofReal_pow]
    have hconst : (((1+x : ℝ) : ℂ)^Fintype.card ι) = ∏ _ : ι, ((1+x : ℝ) : ℂ) := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    have e (i : ι) :
        ((1+x : ℝ) : ℂ) * wernerLocalBellKernel u (wernerSitePairAt i a) (wernerSitePairAt i b) =
          (x : ℂ)*Q (wernerSitePairAt i a) (wernerSitePairAt i b) +
          wernerLocalBellKernel t (wernerSitePairAt i a) (wernerSitePairAt i b) := by
      have h := congrArg (fun M : Local => M (wernerSitePairAt i a) (wernerSitePairAt i b))
        (scaled_weakening_local g x hx)
      simpa [t,u,Matrix.smul_apply,Complex.real_smul,Matrix.add_apply,add_comm] using h
    simp_rw [e]
    rw [Finset.prod_add]
    have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext S; simp
    rw [hp]
    apply Finset.sum_congr rfl
    intro S _
    let f (i : ι) := Q (wernerSitePairAt i a) (wernerSitePairAt i b)
    let g' (i : ι) := wernerLocalBellKernel t (wernerSitePairAt i a) (wernerSitePairAt i b)
    have hS : clampedQKernel t S a b = ∏ i, if i ∈ S then f i else g' i := by
      simp only [clampedQKernel,Matrix.of_apply]
      exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [f,g',hi]
    rw [hS, clamped_prod_partition, Finset.prod_mul_distrib, Finset.prod_const]
    simp [f,g',mul_assoc]
  have h := congrArg (fun K => wernerKernelValue K (fun p : QutritBipartiteIndex ι => C p.1 p.2)) hK
  rw [clamp_kernel_value_weighted_sum] at h
  change _ = ∑ S, x^S.card * wernerClampedQValue t C S at h
  simp only [wernerKernelValue,Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h ⊢
  rw [← werner_bell_tensor_value u hu C]
  exact h

end FullClamping

/-- Every positive-degree clamping coefficient at a first possible
negative copy count is nonnegative on the same physical input. -/
theorem werner_fixed_first_failure_clamps_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (S : Finset ι) (hS : S ≠ ∅) :
    0 ≤ wernerClampedQValue fixedWernerParameter C S := by
  classical
  let β := {i : ι // i ∉ S}
  have hcard : Fintype.card ι = S.card+Fintype.card β := by
    simpa only [Fintype.card_sum,Fintype.card_coe] using Fintype.card_congr (clampedCopies S)
  have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  have hden : 0 < 9-3*fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  have hTail : NPT.EP β 3 fixedWernerParameter :=
    copy_ep_reindex fixedWernerParameter hden (Fintype.equivOfCardEq (by simp))
      (hshort (Fintype.card β) (by omega))
  exact werner_clamped_q_value_nonneg fixedWernerParameter hden C hC S hTail

private theorem clamped_univ_eq_boundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (C : NPT.Op ι 3) : wernerClampedQValue t C Finset.univ = NPT.q (1/3) C := by
  have h : clampedQKernel t (Finset.univ : Finset ι) =
      wernerBellTensor (Finset.univ : Finset ι) (1/3) := by
    ext p q
    simp only [clampedQKernel,wernerBellTensor,Matrix.of_apply,Finset.mem_univ,ite_true]
    rfl
  rw [wernerClampedQValue,h]
  exact werner_bell_tensor_value _ (by norm_num) C

private theorem first_failure_boundary_pos (n : ℕ)
    (C : NPT.Op (Fin (n+2)) 3) (hC : NPT.RankLE2 C)
    (hneg : NPT.q fixedWernerParameter C < 0) : 0 < NPT.q (1/3) C := by
  have h0 : C ≠ 0 := by
    intro he
    simp [he,NPT.q,NPT.frobSq,NPT.ptrace] at hneg
  have hfrob : 0 < NPT.frobSq C := by
    have hs : ∃ a b, C a b ≠ 0 := by
      by_contra! h
      apply h0
      ext a b
      exact h a b
    obtain ⟨a,b,hab⟩ := hs
    unfold NPT.frobSq
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    exact ⟨a,Finset.mem_univ _, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨b,Finset.mem_univ _,Complex.normSq_pos.mpr hab⟩⟩
  exact (mul_pos (by positivity) hfrob).trans_le (werner_qutrit_boundary_floor_fin n C hC)

/-- For a first possible counterexample, the expectation scaled by
((1+x)^n) is strictly increasing under the PPT weakening (xge0).
All positive-degree coefficients are actual clamped measurements. -/
theorem werner_fixed_boundary_positive_weakening_strict_mono (n : ℕ)
    (C : NPT.Op (Fin (n+2)) 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < n+2, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hPPT : 0 < NPT.q (1/3) C) :
    let g : ℝ := (1/2)^256
    StrictMonoOn (fun x : ℝ => (1+x)^(n+2)*NPT.q ((1+g/(1+x))/3) C) (Set.Ici 0) := by
  dsimp only
  let g : ℝ := (1/2)^256
  let A := wernerClampedQValue fixedWernerParameter C
  have hg : g < 8 := by norm_num [g]
  have hBoundary : 0 < A Finset.univ := by
    rw [show A Finset.univ = NPT.q (1/3) C from clamped_univ_eq_boundary _ C]
    exact hPPT
  have hCoeff (S : Finset (Fin (n+2))) (hS : S ≠ ∅) : 0 ≤ A S :=
    werner_fixed_first_failure_clamps_nonneg C hC (by simpa only [Fintype.card_fin] using hshort) S hS
  have hEval (x : ℝ) (hx : 0 ≤ x) :
      (1+x)^(n+2)*NPT.q ((1+g/(1+x))/3) C = ∑ S, x^S.card*A S := by
    simpa only [Fintype.card_fin,A,g,fixedWernerParameter] using werner_clamped_weakening_expansion g x hg hx C
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change (1+x)^(n+2)*NPT.q ((1+g/(1+x))/3) C <
    (1+y)^(n+2)*NPT.q ((1+g/(1+y))/3) C
  rw [hEval x hx,hEval y hy]
  apply Finset.sum_lt_sum
  · intro S _
    by_cases h : S = ∅
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy.le _) (hCoeff S h)
  · refine ⟨(Finset.univ : Finset (Fin (n+2))), Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_right _ hBoundary
    exact pow_lt_pow_left₀ hxy hx (by simp)

theorem werner_fixed_first_failure_weakening_strict_mono (n : ℕ)
    (C : NPT.Op (Fin (n+2)) 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < n+2, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0) :
    let g : ℝ := (1/2)^256
    StrictMonoOn (fun x : ℝ => (1+x)^(n+2)*NPT.q ((1+g/(1+x))/3) C) (Set.Ici 0) :=
  werner_fixed_boundary_positive_weakening_strict_mono n C hC hshort
    (first_failure_boundary_pos n C hC hneg)


/-- If a nonzero physical width-two test has reached zero between the PPT
boundary and the fixed parameter at a first possible failing copy count,
it is negative throughout the remaining interval. -/
theorem werner_fixed_first_failure_negative_after_zero (n : ℕ)
    (C : NPT.Op (Fin (n+2)) 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < n+2, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hPPT : 0 < NPT.q (1/3) C) (t : ℝ) (ht : 1/3 < t) (hZ : NPT.q t C = 0)
    (v : ℝ) (htv : t < v) (hv : v ≤ fixedWernerParameter) :
    NPT.q v C < 0 := by
  let g : ℝ := (1/2)^256
  let Z (u : ℝ) := g/(3*u-1)-1
  let H (x : ℝ) := (1+x)^(n+2)*NPT.q ((1+g/(1+x))/3) C
  have hg : 0 < g := by positivity
  have hMono : StrictMonoOn H (Set.Ici 0) :=
    werner_fixed_boundary_positive_weakening_strict_mono n C hC hshort hPPT
  have hden (u : ℝ) (hu : 1/3 < u) : 0 < 3*u-1 := by linarith
  have hZpos (u : ℝ) (hu : 1/3 < u) (hu' : u ≤ fixedWernerParameter) :
      Z u ∈ Set.Ici 0 := by
    change 0 ≤ g/(3*u-1)-1
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (hden u hu)).mpr
    change u ≤ (1+g)/3 at hu'
    have hm := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hu'
    linarith only [hm]
  have hInv (u : ℝ) (hu : 1/3 < u) : (1+g/(1+Z u))/3 = u := by
    rw [show 1+Z u = g/(3*u-1) by dsimp [Z]; ring]
    field_simp [hg.ne', (hden u hu).ne']
    ring
  have hVlo := ht.trans htv
  have hx := hZpos v hVlo hv
  have hy := hZpos t ht (htv.le.trans hv)
  have hxy : Z v < Z t := by
    dsimp only [Z]
    have h : 3*t-1 < 3*v-1 := by linarith
    exact sub_lt_sub_right (div_lt_div_of_pos_left hg (hden t ht) h) 1
  have hN := hMono hx hy hxy
  dsimp only [H] at hN
  rw [hInv v hVlo,hInv t ht,hZ,mul_zero] at hN
  have hQ : (0 : ℝ) < (1+Z v)^(n+2) := pow_pos (by linarith [show 0 ≤ Z v from hx]) _
  by_contra! hCnonneg
  exact hN.not_ge (mul_nonneg hQ.le hCnonneg)

/-- A first possible negative witness has a unique zero between the
PPT boundary and the fixed target for the very same coefficient matrix. -/
theorem werner_fixed_first_failure_unique_boundary_zero (n : ℕ)
    (C : NPT.Op (Fin (n+2)) 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < n+2, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0) :
    ∃! t : ℝ, t ∈ Set.Ioo (1/3) fixedWernerParameter ∧ NPT.q t C = 0 := by
  let F (t : ℝ) := NPT.q t C
  have hcont : Continuous F := by
    dsimp only [F,NPT.q]
    fun_prop
  have hpos : 0 < F (1/3) := first_failure_boundary_pos n C hC hneg
  have ht₀ : (1/3 : ℝ) < fixedWernerParameter := fixed_werner_candidate_parameter_range.1
  obtain ⟨t,ht,htz⟩ := intermediate_value_Icc' ht₀.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F fixedWernerParameter) (F (1/3)) from ⟨hneg.le,hpos.le⟩)
  have htlo : 1/3 < t := lt_of_le_of_ne ht.1 (by
    intro h
    rw [← h] at htz
    exact hpos.ne' htz)
  have hthi : t < fixedWernerParameter := lt_of_le_of_ne ht.2 (by
    intro h
    rw [h] at htz
    exact hneg.ne htz)
  let g : ℝ := (1/2)^256
  let Z (u : ℝ) := g/(3*u-1)-1
  let H (x : ℝ) := (1+x)^(n+2)*NPT.q ((1+g/(1+x))/3) C
  have hg : 0 < g := by positivity
  have hMono : StrictMonoOn H (Set.Ici 0) :=
    werner_fixed_first_failure_weakening_strict_mono n C hC hshort hneg
  have hden (u : ℝ) (hu : 1/3 < u) : 0 < 3*u-1 := by linarith
  have hZ (u : ℝ) (hU : u ∈ Set.Ioo (1/3) fixedWernerParameter) : Z u ∈ Set.Ici 0 := by
    change 0 ≤ g/(3*u-1)-1
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (hden u hU.1)).mpr
    have h := hU.2
    change u < (1+g)/3 at h
    have hm := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp h
    linarith only [hm]
  have hInv (u : ℝ) (hu : 1/3 < u) : (1+g/(1+Z u))/3 = u := by
    rw [show 1+Z u = g/(3*u-1) by dsimp [Z]; ring]
    field_simp [hg.ne', (hden u hu).ne']
    ring
  have hLift (u : ℝ) (hu : 1/3 < u) (hz : NPT.q u C = 0) : H (Z u) = 0 := by
    dsimp only [H]
    rw [hInv u hu,hz,mul_zero]
  refine ⟨t,⟨⟨htlo,hthi⟩,htz⟩,?_⟩
  rintro u ⟨hu,huz⟩
  have h := hMono.injOn (hZ u hu) (hZ t ⟨htlo,hthi⟩)
    ((hLift u hu.1 huz).trans (hLift t htlo htz).symm)
  change g/(3*u-1)-1 = g/(3*t-1)-1 at h
  have hdiv : g/(3*u-1) = g/(3*t-1) := by linarith
  have hcross := (div_eq_div_iff (hden u hu.1).ne' (hden t htlo).ne').mp hdiv
  have hsub := mul_left_cancel₀ hg.ne' hcross
  linarith

/-- The forced double-clamp mass alone makes any first negative
witness strictly positive after a weakening of order one over its
copy count. The sufficient threshold is exact in terms of the
number of pairs and the fixed tilt. -/
theorem werner_fixed_first_failure_forced_weakening {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0)
    (x : ℝ) (hx : 0 ≤ x)
    (hpair : 1+((1/2 : ℝ)^256)^2/8 < ((Fintype.card ι).choose 2 : ℝ)*x^2) :
    0 < NPT.q ((1+((1/2 : ℝ)^256)/(1+x))/3) C := by
  classical
  let g : ℝ := (1/2)^256
  let d := 1+g^2/8
  let q := NPT.q fixedWernerParameter C
  let A := wernerClampedQValue fixedWernerParameter C
  let m : ℝ := -q/d
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : 0 < m := div_pos (neg_pos.mpr hneg) hd
  have hden : 0 < 9-3*fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  have hA0 : A ∅ = q := clamped_empty_eq_q _ hden C
  have hA2 (S : Finset ι) (hS : S.card = 2) : m ≤ A S := by
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hS
    obtain ⟨hi,hj,_,hcurv,_⟩ := werner_fixed_first_failure_clamped_pair C hC hshort hneg i j hij
    apply (div_le_iff₀ hd).mpr
    change A {i}+A {j} ≤ q+d*A {i,j} at hcurv
    change 0 ≤ A {i} at hi
    change 0 ≤ A {j} at hj
    linarith only [hi,hj,hcurv]
  let b (S : Finset ι) := (if S = ∅ then q else 0) + (if S.card = 2 then x^2*m else 0)
  have hsum : (∑ S : Finset ι, b S) ≤ ∑ S, x^S.card*A S := by
    apply Finset.sum_le_sum
    intro S _
    by_cases hs : S = ∅
    · simp [hs,b,hA0]
    · by_cases h₂ : S.card = 2
      · simpa [b,hs,h₂] using mul_le_mul_of_nonneg_left (hA2 S h₂) (sq_nonneg x)
      · simpa [b,hs,h₂] using
          mul_nonneg (pow_nonneg hx S.card) (werner_fixed_first_failure_clamps_nonneg C hC hshort S hs)
  have hcount : (∑ S : Finset ι, b S) = q+((Fintype.card ι).choose 2 : ℝ)*(x^2*m) := by
    simp only [b,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_filter]
    have hflt : ((Finset.univ : Finset (Finset ι)).filter fun S => S.card = 2) =
        (Finset.univ : Finset ι).powersetCard 2 := by ext S; simp
    rw [hflt,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,nsmul_eq_mul]
  rw [hcount] at hsum
  have hd_m : d*m = -q := by dsimp [m]; field_simp
  have hpos : 0 < q+((Fintype.card ι).choose 2 : ℝ)*(x^2*m) := by
    have hp : d < ((Fintype.card ι).choose 2 : ℝ)*x^2 := hpair
    nlinarith only [mul_lt_mul_of_pos_right hp hm,hd_m]
  have hg : g < 8 := by norm_num [g]
  have he : (1+x)^Fintype.card ι * NPT.q ((1+g/(1+x))/3) C = ∑ S, x^S.card*A S := by
    simpa only [A,g,fixedWernerParameter] using werner_clamped_weakening_expansion g x hg hx C
  have hp : 0 < (1+x)^Fintype.card ι*NPT.q ((1+g/(1+x))/3) C := by
    rw [he]
    exact hpos.trans_le hsum
  exact pos_of_mul_pos_left (by simpa only [g,mul_comm] using hp)
    (pow_nonneg (by linarith : 0 ≤ 1+x) (Fintype.card ι))

/-- Exact radius bound for the zero of the scaled weakening
polynomial of a first possible physical counterexample. -/
theorem werner_fixed_first_failure_weakening_zero_radius {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0)
    (x : ℝ) (hx : 0 ≤ x) (hz : NPT.q ((1+((1/2 : ℝ)^256)/(1+x))/3) C = 0) :
    ((Fintype.card ι).choose 2 : ℝ)*x^2 ≤ 1+((1/2 : ℝ)^256)^2/8 := by
  by_contra! hbig
  exact (werner_fixed_first_failure_forced_weakening C hC hshort hneg x hx hbig).ne' hz

section BackgroundClamp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem clamped_pair_curvature_of_shorter (g : ℝ) (hg : g < 8)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 ((1+g)/3))
    (i j : ι) (hij : i ≠ j) :
    let A := wernerClampedQValue ((1+g)/3) C
    A {i}+A {j} ≤ A ∅+(1+g^2/8)*A {i,j} := by
  classical
  dsimp only
  let μ := {k : ι // k ≠ i ∧ k ≠ j}
  let e : ι ≃ Bool ⊕ μ := chooseFrontPair i j hij
  let D := C.submatrix (wordReindex e) (wordReindex e)
  let t := (1+g)/3
  let K := wernerLocalBellKernel t
  let A := wernerClampedQValue t C
  have hden : 0 < 9-3*t := by dsimp [t]; linarith
  have hCount : Fintype.card ι = 2+Fintype.card μ := by
    simpa only [Fintype.card_sum,Fintype.card_bool] using Fintype.card_congr e
  have hshort₂ : NPT.EP μ 3 t :=
    copy_ep_reindex t hden (Fintype.equivOfCardEq (by simp)) (hshort (Fintype.card μ) (by omega))
  have hD : NPT.RankLE2 D := rank_two_word_reindex e C hC
  have hq : NPT.q t D = NPT.q t C := werner_q_copy_reindex e t hden C
  have hI : A {i} = wernerSignedPairValue t D Q K := by
    simpa [A,D,K,e,chooseFrontPair,frontPairMask] using clamped_pair_value_reindex t C e true false
  have hJ : A {j} = wernerSignedPairValue t D K Q := by
    simpa [A,D,K,e,chooseFrontPair,frontPairMask] using clamped_pair_value_reindex t C e false true
  have hIJ : A {i,j} = wernerSignedPairValue t D Q Q := by
    simpa [A,D,K,e,chooseFrontPair,frontPairMask,Finset.singleton_union] using
      clamped_pair_value_reindex t C e true true
  change A {i}+A {j} ≤ A ∅+(1+g^2/8)*A {i,j}
  rw [hI,hJ,hIJ,show A ∅ = NPT.q t C from clamped_empty_eq_q t hden C,← hq]
  exact werner_signed_pair_curvature g hg D hD hshort₂

/-- The signed two-site comparison survives any set of common Q
measurements. Every branch uses the original two physical columns. -/
theorem werner_clamped_background_curvature (g : ℝ) (hg : g < 8)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 ((1+g)/3))
    (S : Finset ι) (i j : ι) (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    let A := wernerClampedQValue ((1+g)/3) C
    A (insert i S)+A (insert j S) ≤ A S+(1+g^2/8)*A (insert i (insert j S)) := by
  classical
  dsimp only
  let β := {i : ι // i ∉ S}
  let ii : β := ⟨i,hi⟩
  let jj : β := ⟨j,hj⟩
  let t := (1+g)/3
  let d := 1+g^2/8
  let A := wernerClampedQValue t C
  let D := clampedConditional C S
  let B (k : ↥S → WernerQutritFrameLabel) := wernerClampedQValue t (D k)
  have hcard : Fintype.card β ≤ Fintype.card ι := by
    have h := Fintype.card_congr (clampedCopies S)
    simp only [Fintype.card_sum] at h
    change Fintype.card {i : ι // i ∉ S} ≤ Fintype.card ι
    omega
  have hlocal (k : ↥S → WernerQutritFrameLabel) :
      B k {ii}+B k {jj} ≤ B k ∅+d*B k {ii,jj} :=
    clamped_pair_curvature_of_shorter g hg (D k) (clampedConditional_rank C S hC k)
      (fun m hm => hshort m (hm.trans_le hcard)) ii jj (fun h => hij (congrArg Subtype.val h))
  have hA (T : Finset β) : A (S ∪ T.map (clampRestEmbedding S)) =
      ∑ k, clampWeight k*B k T := clamped_background_sum t C S T
  have h0 : A S = ∑ k, clampWeight k*B k ∅ := by simpa using hA ∅
  have hI : A (insert i S) = ∑ k, clampWeight k*B k {ii} := by
    simpa [ii,clampRestEmbedding,Finset.union_comm] using hA {ii}
  have hJ : A (insert j S) = ∑ k, clampWeight k*B k {jj} := by
    simpa [jj,clampRestEmbedding,Finset.union_comm] using hA {jj}
  have hIJ : A (insert i (insert j S)) = ∑ k, clampWeight k*B k {ii,jj} := by
    simpa [ii,jj,clampRestEmbedding,Finset.union_comm] using hA {ii,jj}
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (↥S → WernerQutritFrameLabel)))
    fun k _ => mul_le_mul_of_nonneg_left (hlocal k) (clampWeight_nonneg k)
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hterm :
      (∑ k, clampWeight k*(d*B k {ii,jj})) = d*∑ k, clampWeight k*B k {ii,jj} := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hterm] at hsum
  change A (insert i S)+A (insert j S) ≤ A S+d*A (insert i (insert j S))
  rw [hI,hJ,h0,hIJ]
  exact hsum

end BackgroundClamp

/-- At a first possible failure, the two-, three-, and four-site
clamps are all bounded below by the original negative magnitude.
The bounds come from the same signed tail on the physical input. -/
theorem werner_first_failure_clamped_small_masks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0) :
    let g : ℝ := (1/2)^256
    let d := 1+g^2/8
    let L := -NPT.q fixedWernerParameter C
    let A := wernerClampedQValue fixedWernerParameter C
    (∀ S : Finset ι, S.card = 2 → L ≤ d*A S) ∧
      (∀ S : Finset ι, S.card = 3 → 2*L ≤ d^2*A S) ∧
      (∀ S : Finset ι, S.card = 4 → (4-d)*L ≤ d^3*A S) := by
  classical
  dsimp only
  let g : ℝ := (1/2)^256
  let d := 1+g^2/8
  let L := -NPT.q fixedWernerParameter C
  let A := wernerClampedQValue fixedWernerParameter C
  have hg : 0 ≤ g := by positivity
  have hgle : g ≤ 1 := by norm_num [g]
  have hgg : g^2 ≤ 1 := by simpa using pow_le_pow_left₀ hg hgle 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd2 : 0 ≤ 2-d := by dsimp [d]; linarith only [hgg]
  have hd43 : 0 ≤ 4-3*d := by dsimp [d]; linarith only [hgg]
  have hsingle (i : ι) : 0 ≤ A {i} :=
    werner_fixed_first_failure_clamps_nonneg C hC hshort {i} (by simp)
  have hpair (i j : ι) (hij : i ≠ j) : A {i}+A {j}+L ≤ d*A {i,j} := by
    have h := werner_fixed_first_failure_clamped_pair C hC hshort hneg i j hij
    have h' : A {i}+A {j} ≤ -L+d*A {i,j} := by
      simpa only [L,neg_neg] using h.2.2.2.1
    linarith only [h']
  have hcurv (S : Finset ι) (i j : ι) (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
      A (insert i S)+A (insert j S) ≤ A S+d*A (insert i (insert j S)) :=
    werner_clamped_background_curvature g (by linarith only [hgle]) C hC hshort S i j hi hj hij
  have htriple (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      A {i,j}+A {i,k} ≤ A {i}+d*A {i,j,k} := by
    have h := hcurv {i} j k (by simp [hij.symm]) (by simp [hik.symm]) hjk
    rw [show (insert j (insert k ({i} : Finset ι))) = {i,j,k} by ext x; simp [or_comm,or_left_comm],
      show (insert j ({i} : Finset ι)) = {i,j} by ext x; simp [or_comm],
      show (insert k ({i} : Finset ι)) = {i,k} by ext x; simp [or_comm]] at h
    exact h
  change (∀ S : Finset ι, S.card = 2 → L ≤ d*A S) ∧
      (∀ S : Finset ι, S.card = 3 → 2*L ≤ d^2*A S) ∧
      (∀ S : Finset ι, S.card = 4 → (4-d)*L ≤ d^3*A S)
  refine ⟨?_,?_,?_⟩
  · intro S hs
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
    linarith only [hpair i j hij,hsingle i,hsingle j]
  · intro S hs
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hs
    have hcap := mul_le_mul_of_nonneg_left (htriple i j k hij hik hjk) hd
    nlinarith only [hcap,hpair i j hij,hpair i k hik,hsingle j,hsingle k,
      mul_nonneg hd2 (hsingle i)]
  · intro S hs
    obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := Finset.card_eq_four.mp hs
    have h4 := hcurv {i,j} k l (by simp [hik.symm,hjk.symm]) (by simp [hil.symm,hjl.symm]) hkl
    rw [show (insert k (insert l ({i,j} : Finset ι))) = {i,j,k,l} by ext x; simp [or_comm,or_left_comm],
      show (insert k ({i,j} : Finset ι)) = {i,j,k} by ext x; simp [or_comm,or_left_comm],
      show (insert l ({i,j} : Finset ι)) = {i,j,l} by ext x; simp [or_comm,or_left_comm]] at h4
    have hmid : (2-d)*A {i,j}+A {i,k}+A {i,l}-2*A {i} ≤ d^2*A {i,j,k,l} := by
      nlinarith only [mul_le_mul_of_nonneg_left h4 hd,htriple i j k hij hik hjk,htriple i j l hij hil hjl]
    have hTop := mul_le_mul_of_nonneg_left hmid hd
    have hPay := mul_le_mul_of_nonneg_left (hpair i j hij) hd2
    nlinarith only [hTop,hPay,hpair i k hik,hpair i l hil,hsingle k,hsingle l,
      mul_nonneg hd43 (hsingle i),mul_nonneg hd2 (hsingle j)]

private theorem sum_clamp_degree_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ℕ) (v : ℕ → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card ∈ D), v S.card) =
      ∑ k ∈ D, ((Fintype.card ι).choose k : ℝ)*v k := by
  let s := (Finset.univ : Finset (Finset ι)).filter (fun S => S.card ∈ D)
  have hs : ∀ S ∈ s, S.card ∈ D := fun S h => (Finset.mem_filter.mp h).2
  change (∑ S ∈ s, v S.card) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hs v]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hflt : (s.filter fun S => S.card = k) = (Finset.univ : Finset ι).powersetCard k := by
    ext S
    simp [s]
    intro he
    rwa [he]
  rw [hflt,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,nsmul_eq_mul]

private noncomputable def clampWeakeningQuartic (n : ℕ) (d x : ℝ) : ℝ :=
  (n.choose 2 : ℝ)*x^2/d + 2*(n.choose 3 : ℝ)*x^3/d^2 +
    (4-d)*(n.choose 4 : ℝ)*x^4/d^3

/-- Simultaneous two-, three-, and four-site tests give a fourth
degree lower bound on the scaled PPT weakening of a first failure. -/
theorem werner_first_failure_weakening_quartic_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0)
    (x : ℝ) (hx : 0 ≤ x) :
    let g : ℝ := (1/2)^256
    let d := 1+g^2/8
    let n := Fintype.card ι
    (-NPT.q fixedWernerParameter C) *
        ((n.choose 2 : ℝ)*x^2/d + 2*(n.choose 3 : ℝ)*x^3/d^2 +
          (4-d)*(n.choose 4 : ℝ)*x^4/d^3 - 1) ≤
      (1+x)^n * NPT.q ((1+g/(1+x))/3) C := by
  classical
  dsimp only
  let g : ℝ := (1/2)^256
  let d := 1+g^2/8
  let L := -NPT.q fixedWernerParameter C
  let A := wernerClampedQValue fixedWernerParameter C
  let D : Finset ℕ := {2,3,4}
  let b (k : ℕ) : ℝ := if k=2 then L/d else if k=3 then 2*L/d^2 else (4-d)*L/d^3
  let U := (Finset.univ : Finset (Finset ι)).erase ∅
  let K := (Finset.univ : Finset (Finset ι)).filter (fun S => S.card ∈ D)
  have hd : 0 < d := by dsimp [d]; positivity
  have hden : 0 < 9-3*fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  have h0 : A ∅ = -L := by
    rw [show A ∅ = NPT.q fixedWernerParameter C from clamped_empty_eq_q _ hden C]
    simp [L]
  have h := werner_first_failure_clamped_small_masks C hC hshort hneg
  change (∀ S : Finset ι, S.card = 2 → L ≤ d*A S) ∧
      (∀ S : Finset ι, S.card = 3 → 2*L ≤ d^2*A S) ∧
      (∀ S : Finset ι, S.card = 4 → (4-d)*L ≤ d^3*A S) at h
  have hsub : K ⊆ U := by
    intro S hS
    have hk := (Finset.mem_filter.mp hS).2
    have hne : S ≠ ∅ := by
      intro he
      simp [he,D] at hk
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hBounds (S : Finset ι) (hS : S ∈ K) : b S.card ≤ A S := by
    have hcount : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by
      simpa [D] using (Finset.mem_filter.mp hS).2
    rcases hcount with h2 | h3 | h4
    · simp only [b,h2,ite_true]
      exact (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using h.1 _ h2)
    · simp only [b,h3,show (3 : ℕ) ≠ 2 by decide,ite_false,ite_true]
      exact (div_le_iff₀ (pow_pos hd 2)).mpr (by simpa only [mul_comm] using h.2.1 _ h3)
    · simp only [b,h4,show (4 : ℕ) ≠ 2 by decide,show (4 : ℕ) ≠ 3 by decide,ite_false]
      exact (div_le_iff₀ (pow_pos hd 3)).mpr (by simpa only [mul_comm] using h.2.2 _ h4)
  have hcomp : (∑ S ∈ K, x^S.card*b S.card) ≤ ∑ S ∈ U, x^S.card*A S := by
    calc
      _ ≤ ∑ S ∈ K, x^S.card*A S := Finset.sum_le_sum fun S hS =>
        mul_le_mul_of_nonneg_left (hBounds S hS) (pow_nonneg hx _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ =>
        mul_nonneg (pow_nonneg hx _) (werner_fixed_first_failure_clamps_nonneg C hC hshort S
          (Finset.mem_erase.mp hS).1)
  have hsum : (∑ S ∈ K, x^S.card*b S.card) =
      L*clampWeakeningQuartic (Fintype.card ι) d x := by
    rw [show (∑ S ∈ K, x^S.card*b S.card) =
        ∑ k ∈ D, ((Fintype.card ι).choose k : ℝ)*(x^k*b k) from
      sum_clamp_degree_weights D (fun k => x^k*b k)]
    simp [D,b,clampWeakeningQuartic]
    ring
  have hfull : (∑ S : Finset ι, x^S.card*A S) = (∑ S ∈ U, x^S.card*A S)-L := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset (Finset ι)) (fun S => x^S.card*A S)
      (Finset.mem_univ (∅ : Finset ι))]
    simp [U,h0,sub_eq_add_neg]
  have hg : g < 8 := by norm_num [g]
  have hEval := werner_clamped_weakening_expansion g x hg hx C
  change _ = ∑ S, x^S.card*A S at hEval
  change L*(clampWeakeningQuartic (Fintype.card ι) d x-1) ≤
    (1+x)^Fintype.card ι*NPT.q ((1+g/(1+x))/3) C
  rw [hEval,hfull]
  rw [hsum] at hcomp
  linarith only [hcomp]

/-- The zero of a first possible signed physical witness satisfies
the combined quadratic, cubic, and quartic radius inequality. -/
theorem werner_first_failure_weakening_zero_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C < 0)
    (x : ℝ) (hx : 0 ≤ x) (hz : NPT.q ((1+((1/2 : ℝ)^256)/(1+x))/3) C = 0) :
    let d := 1+((1/2 : ℝ)^256)^2/8
    let n := Fintype.card ι
    (n.choose 2 : ℝ)*x^2/d + 2*(n.choose 3 : ℝ)*x^3/d^2 +
      (4-d)*(n.choose 4 : ℝ)*x^4/d^3 ≤ 1 := by
  have h := werner_first_failure_weakening_quartic_bound C hC hshort hneg x hx
  dsimp only at h ⊢
  rw [hz,mul_zero] at h
  have h' := nonpos_of_mul_nonpos_right h (neg_pos.mpr hneg)
  linarith only [h']

section PrefixAverages

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

private def finClampPrefix (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.val < k

private def orderedClampPrefix (e : Fin m ↪ ι) (p : Equiv.Perm (Fin m)) (k : ℕ) : Finset ι :=
  (finClampPrefix m k).map (p.toEmbedding.trans e)

omit [Fintype ι] in
private theorem ordered_clamp_prefix_succ (e : Fin m ↪ ι) (p : Equiv.Perm (Fin m))
    (k : ℕ) (hk : k < m) :
    orderedClampPrefix e p (k+1) = insert (e (p ⟨k,hk⟩)) (orderedClampPrefix e p k) := by
  have h : finClampPrefix m (k+1) = insert ⟨k,hk⟩ (finClampPrefix m k) := by
    ext i
    simp only [finClampPrefix,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [orderedClampPrefix,h,Finset.map_insert,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem fresh_clamp_prefix (e : Fin m ↪ ι) (p : Equiv.Perm (Fin m))
    (k : ℕ) (j : Fin m) (hj : k ≤ j.val) :
    e (p j) ∉ orderedClampPrefix e p k := by
  intro h
  obtain ⟨i,hi,heq⟩ := Finset.mem_map.mp h
  have he : i = j := p.injective (e.injective heq)
  have hi' : i.val < k := (Finset.mem_filter.mp hi).2
  omega

private def clampFlipPermutation (i j : Fin m) : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) where
  toFun p := (Equiv.swap i j).trans p
  invFun p := (Equiv.swap i j).trans p
  left_inv p := by ext k; simp
  right_inv p := by ext k; simp

omit [Fintype ι] [DecidableEq ι] in
private theorem ordered_clamp_prefix_flip (e : Fin m ↪ ι) (p : Equiv.Perm (Fin m))
    (k : ℕ) (i j : Fin m) (hi : k ≤ i.val) (hj : k ≤ j.val) :
    orderedClampPrefix e (clampFlipPermutation i j p) k = orderedClampPrefix e p k := by
  ext w
  simp only [orderedClampPrefix,finClampPrefix,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
    Function.Embedding.trans_apply,Equiv.toEmbedding_apply,clampFlipPermutation,Equiv.coe_fn_mk,
    Equiv.trans_apply]
  apply exists_congr
  intro b
  by_cases hb : b.val < k
  · have bi : b ≠ i := fun h => by rw [h] at hb; omega
    have bj : b ≠ j := fun h => by rw [h] at hb; omega
    rw [Equiv.swap_apply_of_ne_of_ne bi bj]
  · simp only [hb,false_and]

/-- Average signed value after using Q on the first k positions of a
uniform random ordering of the selected physical register. -/
noncomputable def wernerClampedPrefixAverage (t : ℝ) (C : NPT.Op ι 3)
    (e : Fin m ↪ ι) (k : ℕ) : ℝ := by
  classical
  exact (∑ p : Equiv.Perm (Fin m), wernerClampedQValue t C (orderedClampPrefix e p k)) /
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)

/-- Averaging over the order of any selected physical register gives
the second-order recurrence at every degree. -/
theorem werner_clamped_prefix_average_curvature (g : ℝ) (hg : g < 8)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 ((1+g)/3))
    (e : Fin m ↪ ι) (k : ℕ) (hk : k+2 ≤ m) :
    let B := wernerClampedPrefixAverage ((1+g)/3) C e
    2*B (k+1) ≤ B k+(1+g^2/8)*B (k+2) := by
  classical
  dsimp only
  let i : Fin m := ⟨k,by omega⟩
  let j : Fin m := ⟨k+1,by omega⟩
  let T := clampFlipPermutation i j
  let t := (1+g)/3
  let d := 1+g^2/8
  let A := wernerClampedQValue t C
  let S := orderedClampPrefix e
  let B (k : ℕ) := ∑ p : Equiv.Perm (Fin m), A (S p k)
  have hij : i ≠ j := fun h => by have he := congrArg Fin.val h; dsimp [i,j] at he; omega
  have hLocal (p : Equiv.Perm (Fin m)) :
      A (S p (k+1))+A (S (T p) (k+1)) ≤ A (S p k)+d*A (S p (k+2)) := by
    have hi : e (p i) ∉ S p k := fresh_clamp_prefix e p k i (by simp [i])
    have hj : e (p j) ∉ S p k := fresh_clamp_prefix e p k j (by simp [j])
    have hn : e (p i) ≠ e (p j) := fun h => hij (p.injective (e.injective h))
    have h := werner_clamped_background_curvature g hg C hC hshort (S p k)
      (e (p i)) (e (p j)) hi hj hn
    have hp : S p (k+1) = insert (e (p i)) (S p k) :=
      ordered_clamp_prefix_succ e p k (by omega)
    have hp2 : S p (k+2) = insert (e (p j)) (insert (e (p i)) (S p k)) := by
      rw [show S p (k+2) = insert (e (p j)) (S p (k+1)) from
        ordered_clamp_prefix_succ e p (k+1) (by omega),hp]
    have hTp : S (T p) (k+1) = insert (e (p j)) (S p k) := by
      have hT0 : S (T p) k = S p k := ordered_clamp_prefix_flip e p k i j (by simp [i]) (by simp [j])
      rw [show S (T p) (k+1) = insert (e (T p i)) (S (T p) k) from
        ordered_clamp_prefix_succ e (T p) k (by omega),hT0]
      simp [T,clampFlipPermutation]
    change A (insert (e (p i)) (S p k))+A (insert (e (p j)) (S p k)) ≤
      A (S p k)+d*A (insert (e (p i)) (insert (e (p j)) (S p k))) at h
    rw [hp,hTp,hp2]
    simpa only [Finset.insert_comm (e (p i)) (e (p j))] using h
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) fun p _ => hLocal p
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, Equiv.sum_comp T (fun p => A (S p (k+1)))] at hsum
  change B (k+1)+B (k+1) ≤ B k+d*B (k+2) at hsum
  let N := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hh := div_le_div_of_nonneg_right hsum (show 0 ≤ N by positivity)
  change 2*(B (k+1)/N) ≤ B k/N+d*(B (k+2)/N)
  simp only [add_div,mul_div_assoc] at hh
  linarith only [hh]

end PrefixAverages

/-- Response coefficients for the exact second-order clamping
recurrence. -/
noncomputable def wernerClampResponse (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | k+2 => 2*wernerClampResponse d (k+1)-d*wernerClampResponse d k

private theorem clamp_response_identity (d : ℝ) (s : ℕ → ℝ) (m : ℕ) :
    let U := wernerClampResponse d
    s (m+2)-U (m+1)*s 1+d*U m*s 0 =
      ∑ k ∈ Finset.range (m+1), U (m-k)*(s (k+2)-2*s (k+1)+d*s k) := by
  dsimp only
  let U := wernerClampResponse d
  let r (k : ℕ) := s (k+2)-2*s (k+1)+d*s k
  let T (k : ℕ) := ∑ j ∈ Finset.range (k+1), U (k-j)*r j
  have hU (k : ℕ) : U (k+2) = 2*U (k+1)-d*U k := rfl
  have hT0 : T 0 = r 0 := by simp [T,U,wernerClampResponse]
  have hT1 : T 1 = 2*r 0+r 1 := by simp [T,U,Finset.sum_range_succ,wernerClampResponse]
  have hstep (k : ℕ) : T (k+2) = 2*T (k+1)-d*T k+r (k+2) := by
    let a := ∑ j ∈ Finset.range (k+1), U (k+2-j)*r j
    let b := ∑ j ∈ Finset.range (k+1), U (k+1-j)*r j
    have hab : a = 2*b-d*T k := by
      simp only [a,b,T,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      rw [show k+2-j = (k-j)+2 by omega, hU, show k-j+1 = k+1-j by omega]
      ring
    have h1 : T (k+1) = b+r (k+1) := by
      dsimp only [T,b]
      rw [Finset.sum_range_succ]
      simp [U,wernerClampResponse]
    have h2 : T (k+2) = a+2*r (k+1)+r (k+2) := by
      dsimp only [T,a]
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have h : k+2-(k+1) = 1 := by omega
      simp [h,U,wernerClampResponse]
    rw [h1,h2,hab]
    ring
  let good (k : ℕ) := s (k+2)-U (k+1)*s 1+d*U k*s 0 = T k
  have h0 : good 0 := by simp [good,hT0,U,wernerClampResponse,r]
  have h1 : good 1 := by
    simp [good,hT1,U,wernerClampResponse,r]
    ring
  have hInd (k : ℕ) : good k → good (k+1) → good (k+2) := by
    intro ha hb
    dsimp only [good] at ha hb ⊢
    rw [hstep,← ha,← hb,show U (k+2+1) = 2*U (k+2)-d*U (k+1) from hU (k+1), hU k]
    dsimp only [r]
    ring
  have hGood (k : ℕ) : good k ∧ good (k+1) := by
    induction k with
    | zero => exact ⟨h0,h1⟩
    | succ k ih => exact ⟨ih.2,hInd k ih.1 ih.2⟩
  exact (hGood m).1

private theorem clamp_response_lower (d : ℝ) (s : ℕ → ℝ) (m : ℕ)
    (hU : ∀ k ≤ m, 0 ≤ wernerClampResponse d k)
    (hstep : ∀ k ≤ m, 2*s (k+1) ≤ s (k+2)+d*s k) :
    wernerClampResponse d (m+1)*s 1-d*wernerClampResponse d m*s 0 ≤ s (m+2) := by
  have h := clamp_response_identity d s m
  dsimp only at h
  have hsum : 0 ≤ ∑ k ∈ Finset.range (m+1),
      wernerClampResponse d (m-k)*(s (k+2)-2*s (k+1)+d*s k) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hU _ (by omega))
      (by have h₀ := hstep k (by have := Finset.mem_range.mp hk; omega); linarith only [h₀])
  linarith only [h,hsum]

private theorem clamp_response_control (η : ℝ) (hη : 0 ≤ η) (M : ℕ)
    (hM : η*(M : ℝ)*((M : ℝ)+1) ≤ 1) (k : ℕ) (hk : k ≤ M) :
    let U := wernerClampResponse (1+η)
    0 ≤ U k ∧ U k ≤ (k : ℝ)+1 ∧
      1-η*(k : ℝ)*((M : ℝ)+1) ≤ U (k+1)-U k ∧ U (k+1)-U k ≤ 1 := by
  let U := wernerClampResponse (1+η)
  have h (j : ℕ) (hj : j ≤ M) : 0 ≤ U j ∧ U j ≤ (j : ℝ)+1 ∧
      1-η*(j : ℝ)*((M : ℝ)+1) ≤ U (j+1)-U j ∧ U (j+1)-U j ≤ 1 := by
    induction j with
    | zero => norm_num [U,wernerClampResponse]
    | succ j ih =>
      obtain ⟨hlo,hhi,hslope,hup⟩ := ih (by omega)
      have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j ≤ M by omega)
      have hprod : η*(j : ℝ)*((M : ℝ)+1) ≤ η*(M : ℝ)*((M : ℝ)+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjM hη) (by positivity)
      have haux : 0 ≤ U (j+1) := by linarith only [hprod,hM,hlo,hslope]
      have hηU : η*U j ≤ η*((M : ℝ)+1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hhi,hjM]) hη
      have hdiff : U (j+2)-U (j+1) = (U (j+1)-U j)-η*U j := by
        rw [show U (j+2) = 2*U (j+1)-(1+η)*U j from rfl]
        ring
      refine ⟨haux,by push_cast; linarith only [hhi,hup],?_,?_⟩
      · push_cast
        change _ ≤ U (j+2)-U (j+1)
        rw [hdiff]
        linarith only [hslope,hηU]
      · change U (j+2)-U (j+1) ≤ 1
        rw [hdiff]
        linarith only [hup,mul_nonneg hη hlo]
  exact h k hk

/-- The response is nonnegative before the elementary quadratic
limit on the accumulated pair coefficient. -/
theorem werner_clamp_response_nonneg (η : ℝ) (hη : 0 ≤ η) (M : ℕ)
    (hM : η*(M : ℝ)*((M : ℝ)+1) ≤ 1) (k : ℕ) (hk : k ≤ M) :
    0 ≤ wernerClampResponse (1+η) k :=
  (clamp_response_control η hη M hM k hk).1

private theorem clamp_response_linear_bounds (η : ℝ) (hη : 0 ≤ η) (M : ℕ)
    (hM : η*(M : ℝ)*((M : ℝ)+1) ≤ 1/16) (k : ℕ) (hk : k ≤ M) :
    let U := wernerClampResponse (1+η)
    (15/16)*((k : ℝ)+1) ≤ U k ∧ U k ≤ (k : ℝ)+1 := by
  let U := wernerClampResponse (1+η)
  have hc (j : ℕ) (hj : j ≤ M) := clamp_response_control η hη M
    (hM.trans (by norm_num)) j hj
  refine ⟨?_,(hc k hk).2.1⟩
  change (15/16)*((k : ℝ)+1) ≤ U k
  induction k with
  | zero => norm_num [U,wernerClampResponse]
  | succ k ih =>
    have hk' : k ≤ M := by omega
    have hcast : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk'
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hη)
      (show 0 ≤ (M : ℝ)+1 by positivity)
    have hdiff := (hc k hk').2.2.1
    change 1-η*(k : ℝ)*((M : ℝ)+1) ≤ U (k+1)-U k at hdiff
    push_cast
    linarith only [hM,hle,hdiff,ih hk']

section ClampResponseMasks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def clampMaskEmbedding (S : Finset ι) (m : ℕ) (hS : S.card=m) : Fin m ↪ ι :=
  let hFin : Fin m ≃ ↥S := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hS])
  hFin.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

private theorem clamp_prefix_constant (t : ℝ) (C : NPT.Op ι 3) {m : ℕ} (e : Fin m ↪ ι)
    (k : ℕ) (S : Finset ι) (hS : ∀ p : Equiv.Perm (Fin m), orderedClampPrefix e p k = S) :
    wernerClampedPrefixAverage t C e k = wernerClampedQValue t C S := by
  have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m))).ne'
  simp [wernerClampedPrefixAverage,hS,hcard]

private theorem clamp_mask_prefix_last (t : ℝ) (C : NPT.Op ι 3)
    (S : Finset ι) (m : ℕ) (hS : S.card=m) :
    wernerClampedPrefixAverage t C (clampMaskEmbedding S m hS) m = wernerClampedQValue t C S := by
  apply clamp_prefix_constant
  intro p
  let hFin : Fin m ≃ ↥S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hS])
  let e : Fin m ↪ ι := hFin.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  change orderedClampPrefix e p m=S
  ext i
  simp only [orderedClampPrefix,finClampPrefix,Finset.mem_map,Finset.mem_filter,
    Finset.mem_univ,true_and,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (hFin (p j)).property
  · intro hi
    refine ⟨p.symm (hFin.symm ⟨i,hi⟩),(p.symm _).isLt,?_⟩
    simp [e]

/-- Retains the signed one-site term in the exact recurrence for any
selected register of a physical rank-two matrix. -/
theorem werner_clamped_prefix_full_response
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (m : ℕ) (e : Fin (m+2) ↪ ι)
    (hM : ((1/2 : ℝ)^256)^2/8*((m : ℝ)+1)*((m : ℝ)+2) ≤ 1) :
    let d := 1+((1/2 : ℝ)^256)^2/8
    let t := fixedWernerParameter
    let B := wernerClampedPrefixAverage t C e
    wernerClampResponse d (m+1)*B 1-wernerClampResponse d m*NPT.q t C ≤
      d^(m+1)*B (m+2) := by
  classical
  dsimp only
  let g : ℝ := (1/2)^256
  let η := g^2/8
  let d := 1+η
  let t := fixedWernerParameter
  let B := wernerClampedPrefixAverage t C e
  let s (k : ℕ) := d^k*B k
  have hd : 0 < d := by dsimp [d,η]; positivity
  have hden : 0 < 9-3*t := by linarith only [fixed_werner_candidate_parameter_range.2]
  have hzero : B 0 = NPT.q t C := by
    change wernerClampedPrefixAverage t C e 0=NPT.q t C
    rw [clamp_prefix_constant t C e 0 ∅ (fun p => by simp [orderedClampPrefix,finClampPrefix])]
    exact clamped_empty_eq_q _ hden _
  have hrec (k : ℕ) (hk : k ≤ m) : 2*s (k+1) ≤ s (k+2)+d*s k := by
    have hb := werner_clamped_prefix_average_curvature g (by norm_num [g]) C hC hshort e k (by omega)
    dsimp only at hb
    change 2*B (k+1) ≤ B k+d*B (k+2) at hb
    have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg hd.le (k+1))
    simp only [s,pow_succ d (k+1),pow_succ d k] at hh ⊢
    linarith only [hh]
  have hU (k : ℕ) (hk : k ≤ m+1) : 0 ≤ wernerClampResponse d k :=
    werner_clamp_response_nonneg η (by dsimp [η]; positivity) (m+1) (by
      push_cast
      convert hM using 1
      ring) k hk
  have hbound := clamp_response_lower d s m (fun k hk => hU k (by omega)) hrec
  simp only [s,hzero,pow_zero,one_mul,pow_succ d (m+1)] at hbound
  change wernerClampResponse d (m+1)*B 1-wernerClampResponse d m*NPT.q t C ≤ d^(m+1)*B (m+2)
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hbound]

/-- The recurrence forces a lower bound on each selected mask,
throughout the range where its response coefficients are nonnegative. -/
theorem werner_first_failure_clamp_response_bound
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (S : Finset ι) (m : ℕ) (hS : S.card = m+2)
    (hM : ((1/2 : ℝ)^256)^2/8*((m : ℝ)+1)*((m : ℝ)+2) ≤ 1) :
    let d := 1+((1/2 : ℝ)^256)^2/8
    wernerClampResponse d m * (-NPT.q fixedWernerParameter C) ≤
      d^(m+1)*wernerClampedQValue fixedWernerParameter C S := by
  classical
  dsimp only
  let g : ℝ := (1/2)^256
  let η := g^2/8
  let d := 1+η
  let t := fixedWernerParameter
  let A := wernerClampedQValue t C
  let e := clampMaskEmbedding S (m+2) hS
  let B := wernerClampedPrefixAverage t C e
  have hone : 0 ≤ B 1 := by
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro p _
    apply werner_fixed_first_failure_clamps_nonneg C hC hshort
    rw [ordered_clamp_prefix_succ e p 0 (by omega)]
    exact Finset.insert_ne_empty _ _
  have hU (k : ℕ) (hk : k ≤ m+1) : 0 ≤ wernerClampResponse d k :=
    werner_clamp_response_nonneg η (by dsimp [η]; positivity) (m+1) (by
      push_cast
      convert hM using 1
      ring) k hk
  have h := werner_clamped_prefix_full_response C hC hshort m e hM
  change wernerClampResponse d (m+1)*B 1-wernerClampResponse d m*NPT.q t C ≤
    d^(m+1)*B (m+2) at h
  have hlast : B (m+2)=A S := clamp_mask_prefix_last t C S (m+2) hS
  rw [hlast] at h
  change wernerClampResponse d m*(-NPT.q t C) ≤ d^(m+1)*A S
  linarith only [h,mul_nonneg (hU _ le_rfl) hone]

end ClampResponseMasks

section MixedPairResiduals

variable {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

private def pairClampChoice (b : Bool × Bool) (j : Bool) : Bool :=
  if j then b.2 else b.1

/-- The four coefficients of one signed pair difference. -/
def wernerPairClampCoeff (d : ℝ) (b : Bool × Bool) : ℝ :=
  if b.1 then if b.2 then d else -1 else if b.2 then -1 else 1

/-- The sites clamped by choices on ordered pairs, together with a fixed mask on the remainder. -/
noncomputable def wernerPairClampMask (T : Finset ι) (c : ρ → Bool × Bool) :
    Finset ((ρ × Bool) ⊕ ι) := by
  classical
  exact Finset.univ.filter fun i =>
    match i with
    | .inl (j,b) => pairClampChoice (c j) b = true
    | .inr i => i ∈ T

omit [DecidableEq ρ] [DecidableEq ι] in
private theorem pair_clamp_mask_inl (T : Finset ι) (c : ρ → Bool × Bool) (j : ρ) (b : Bool) :
    Sum.inl (j,b) ∈ wernerPairClampMask T c ↔ pairClampChoice (c j) b = true := by
  classical
  simp [wernerPairClampMask]

omit [DecidableEq ρ] [DecidableEq ι] in
private theorem pair_clamp_mask_inr (T : Finset ι) (c : ρ → Bool × Bool) (i : ι) :
    Sum.inr i ∈ wernerPairClampMask T c ↔ i ∈ T := by
  classical
  simp [wernerPairClampMask]

private noncomputable def pairSlotEntry (K : Local) (b : Bool) (p q : FixedWernerPair) : ℂ :=
  (if b then Q else K) p q

private theorem pair_clamp_local_residual (g : ℝ) (p q : WernerPairFrameIndex) :
    let K := wernerLocalBellKernel ((1+g)/3)
    (∑ b : Bool × Bool, (wernerPairClampCoeff (1+g^2/8) b : ℂ) *
        (pairSlotEntry K b.1 p.1 q.1 * pairSlotEntry K b.2 p.2 q.2)) =
      ((g^2/8 : ℝ) : ℂ)*(wernerPairEvenKernel p q : ℂ) := by
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, wernerPairClampCoeff, pairSlotEntry, Bool.false_eq_true, ite_false,
    ite_true, signed_local_entry, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    wernerPairEvenKernel, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
    ← qutrit_bell_pair_entry, ← qutrit_complement_pair_entry,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_neg, neg_mul, one_mul]
  ring

private def pairBlockWord :
    (NPT.Idx (ρ × Bool) 3 × NPT.Idx ι 3) ≃ NPT.Idx ((ρ × Bool) ⊕ ι) 3 where
  toFun x := Sum.elim x.1 x.2
  invFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

omit [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
private theorem pair_block_word_inl (x : NPT.Idx (ρ × Bool) 3 × NPT.Idx ι 3)
    (j : ρ × Bool) : pairBlockWord x (.inl j) = x.1 j := rfl

omit [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
private theorem pair_block_word_inr (x : NPT.Idx (ρ × Bool) 3 × NPT.Idx ι 3)
    (i : ι) : pairBlockWord x (.inr i) = x.2 i := rfl

private def groupedPairReadout (j : ρ) (a : QutritBipartiteIndex (ρ × Bool)) :
    WernerPairFrameIndex :=
  ((a.1 (j,false),a.2 (j,false)),(a.1 (j,true),a.2 (j,true)))

private def groupedPairLeft (l : ρ → WernerPairEvenFrameLabel) (a : NPT.Idx (ρ × Bool) 3) : ℂ :=
  ∏ j, wernerPairEvenLeft (l j) (a (j,false)) (a (j,true))

private def groupedPairRight (l : ρ → WernerPairEvenFrameLabel) (a : NPT.Idx (ρ × Bool) 3) : ℂ :=
  ∏ j, wernerPairEvenRight (l j) (a (j,false)) (a (j,true))

private noncomputable def groupedPairWeight (g : ℝ) (l : ρ → WernerPairEvenFrameLabel) : ℝ :=
  ∏ j, (g^2/8)*(wernerPairEvenWeight (l j) : ℝ)

omit [DecidableEq ρ] in
private theorem groupedPairWeight_nonneg (g : ℝ) (l : ρ → WernerPairEvenFrameLabel) :
    0 ≤ groupedPairWeight g l :=
  Finset.prod_nonneg fun j _ =>
    mul_nonneg (by positivity) (by exact_mod_cast werner_pair_even_weight_nonneg (l j))

private noncomputable def groupedPairResidual (g : ℝ) :
    Matrix (QutritBipartiteIndex (ρ × Bool)) (QutritBipartiteIndex (ρ × Bool)) ℂ :=
  Matrix.of fun p q => ∏ j,
    ((g^2/8 : ℝ) : ℂ)*(wernerPairEvenKernel (groupedPairReadout j p) (groupedPairReadout j q) : ℂ)

set_option maxHeartbeats 2000000 in
private theorem grouped_pair_residual_frame (g : ℝ) :
    groupedPairResidual (ρ := ρ) g =
      ∑ l : ρ → WernerPairEvenFrameLabel, groupedPairWeight g l •
        vecMulVec (fun a => groupedPairLeft l a.1*groupedPairRight l a.2)
          (star (fun a => groupedPairLeft l a.1*groupedPairRight l a.2)) := by
  ext p q
  simp only [groupedPairResidual,Matrix.of_apply]
  simp_rw [werner_pair_even_product_resolution, Finset.mul_sum]
  rw [Fintype.prod_sum]
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Matrix.vecMulVec_apply,Pi.star_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [groupedPairReadout,groupedPairWeight,groupedPairLeft,groupedPairRight,
    Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_ratCast,star_mul,
    Finset.prod_mul_distrib,Complex.star_def,← map_prod,mul_assoc]

set_option maxHeartbeats 4000000 in
/-- Mixed signed pair differences, taken on disjoint pairs of the
same physical rank-two input, have a product-frame representation.
The sites in the remainder mask are clamped throughout. -/
theorem werner_clamped_disjoint_pair_residuals_nonneg (g : ℝ) (hg : g < 8)
    (C : NPT.Op ((ρ × Bool) ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (T : Finset ι) (hrest : NPT.EP {i : ι // i ∉ T} 3 ((1+g)/3)) :
    0 ≤ ∑ c : ρ → Bool × Bool, (∏ j, wernerPairClampCoeff (1+g^2/8) (c j)) *
      wernerClampedQValue ((1+g)/3) C (wernerPairClampMask T c) := by
  classical
  let t := (1+g)/3
  let e := pairBlockWord (ρ := ρ) (ι := ι)
  let D := C.submatrix e e
  let R := groupedPairResidual (ρ := ρ) g
  let L := clampedQKernel t T
  let w (c : ρ → Bool × Bool) := ∏ j, wernerPairClampCoeff (1+g^2/8) (c j)
  let M := ∑ c : ρ → Bool × Bool, w c • clampedQKernel t (wernerPairClampMask T c)
  have hD : ∃ A B : Matrix (NPT.Idx (ρ × Bool) 3 × NPT.Idx ι 3) (Fin 2) ℂ, D = A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix e id,B.submatrix e id,rfl⟩
  have hVal : wernerGroupedTensorValue R L D = wernerKernelValue M (fun p => C p.1 p.2) := by
    apply grouped_value_reindex
    intro p q
    let a := (e (p.1.1,p.2.1),e (p.1.2,p.2.2))
    let b := (e (q.1.1,q.2.1),e (q.1.2,q.2.2))
    change M a b = R p.1 q.1 * L p.2 q.2
    have hprod :
        (∏ j, ((g^2/8 : ℝ) : ℂ) * (wernerPairEvenKernel
          (groupedPairReadout j p.1) (groupedPairReadout j q.1) : ℂ)) =
        ∑ c : ρ → Bool × Bool, ∏ j,
          (wernerPairClampCoeff (1+g^2/8) (c j) : ℂ) *
            (pairSlotEntry (wernerLocalBellKernel t) (c j).1
              (groupedPairReadout j p.1).1 (groupedPairReadout j q.1).1 *
            pairSlotEntry (wernerLocalBellKernel t) (c j).2
              (groupedPairReadout j p.1).2 (groupedPairReadout j q.1).2) := by
      simp_rw [← pair_clamp_local_residual g]
      exact Fintype.prod_sum _
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,clampedQKernel,
      Matrix.of_apply,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool,
      pair_clamp_mask_inl,pair_clamp_mask_inr,a,b,e,pair_block_word_inl,pair_block_word_inr,
      wernerSitePairAt,R,groupedPairResidual,L]
    rw [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [pairClampChoice, Bool.false_eq_true, ite_false, ite_true,
      pairSlotEntry, groupedPairReadout, w, Complex.ofReal_prod, Finset.prod_mul_distrib,
      mul_comm, mul_left_comm]
  have hNonneg : 0 ≤ wernerGroupedTensorValue R L D := by
    rw [show R = _ from grouped_pair_residual_frame g,
      werner_grouped_tensor_product_frame _ _ (groupedPairWeight g) groupedPairLeft groupedPairRight rfl]
    apply Finset.sum_nonneg
    intro l _
    let E := wernerGroupedProductContraction (groupedPairLeft l) (groupedPairRight l) D
    have hE : NPT.RankLE2 E := by
      obtain ⟨A,B,h⟩ := hD
      dsimp only [E]
      rw [h]
      exact werner_grouped_product_contraction_rank_two _ _ _ _
    have hden : 0 < 9-3*t := by dsimp [t]; linarith
    exact mul_nonneg (groupedPairWeight_nonneg g l)
      (werner_clamped_q_value_nonneg t hden E hE T hrest)
  rw [hVal,show M = _ from rfl,clamp_kernel_value_weighted_sum] at hNonneg
  exact hNonneg

/-- At a first possible failure, every nonempty matching of physical
sites yields the mixed comparison on the reindexed original input. -/
theorem werner_fixed_disjoint_pair_residuals_of_shorter {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty ρ]
    (e : κ ≃ (ρ × Bool) ⊕ ι) (C : NPT.Op κ 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card κ, NPT.EP (Fin k) 3 fixedWernerParameter)
    (T : Finset ι) :
    let d := 1+((1/2 : ℝ)^256)^2/8
    let D := C.submatrix (fun x i => x (e i)) (fun x i => x (e i))
    0 ≤ ∑ c : ρ → Bool × Bool, (∏ j, wernerPairClampCoeff d (c j)) *
      wernerClampedQValue fixedWernerParameter D (wernerPairClampMask T c) := by
  classical
  let β := {i : ι // i ∉ T}
  let g : ℝ := (1/2)^256
  let D := C.submatrix (wordReindex e) (wordReindex e)
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at hc
  have hρ := Fintype.card_pos (α := ρ)
  have hβ : Fintype.card β ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hden : 0 < 9-3*fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  have hrest : NPT.EP β 3 fixedWernerParameter :=
    copy_ep_reindex fixedWernerParameter hden (Fintype.equivOfCardEq (by simp))
      (hshort (Fintype.card β) (by omega))
  exact werner_clamped_disjoint_pair_residuals_nonneg g (by norm_num [g]) D
    (rank_two_word_reindex e C hC) T hrest

end MixedPairResiduals

section ScalarPairDifferences

private def pairDifference (δ : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f k-2*f (k+1)+(1+δ)*f (k+2)

private theorem iterate_pair_difference_affine (δ a b : ℝ) (r k : ℕ) :
    (pairDifference δ)^[r] (fun j => a+b*(j : ℝ)) k =
      δ^r*(a+b*((k : ℝ)+2*(r : ℝ))) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', pairDifference, ih, ih, ih]
    push_cast
    rw [pow_succ]
    ring

/-- Even the full hierarchy of disjoint pair differences can admit a
negative unclamped value on affine scalar data. -/
theorem werner_affine_scalar_pair_obstruction (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ f : ℕ → ℝ, f 0 < 0 ∧ (∀ k, 0 < k → 0 ≤ f k) ∧
      ∀ r k, 0 < r → 0 ≤ (pairDifference δ)^[r] f k := by
  refine ⟨fun k => -1+(k : ℝ), by norm_num, ?_, ?_⟩
  · intro k hk
    have h : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith only [h]
  · intro r k hr
    have h : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hk : 0 ≤ (k : ℝ) := by positivity
    have he := iterate_pair_difference_affine δ (-1) 1 r k
    simp only [one_mul] at he
    rw [he]
    exact mul_nonneg (pow_nonneg hδ _) (by linarith only [h,hk])

end ScalarPairDifferences

section RetainedSectorEndpoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Bell-sector expansion when every site outside a chosen
register is fixed to the complement projector. -/
theorem werner_clamped_sector_expansion (g : ℝ) (C : NPT.Op ι 3) (S : Finset ι) :
    wernerClampedQValue ((1+g)/3) C S =
      ∑ U ∈ (Finset.univ \ S).powerset, (-g)^U.card*wernerQutritSectorMass C U := by
  let J : Finset ι := Finset.univ \ S
  let w (U : Finset ι) := if U ∈ J.powerset then (-g)^U.card else 0
  have hK : clampedQKernel ((1+g)/3) S =
      ∑ U : Finset ι, w U • wernerQutritSectorKernel U := by
    ext a b
    let f (i : ι) := P (wernerSitePairAt i a) (wernerSitePairAt i b)
    let h (i : ι) := Q (wernerSitePairAt i a) (wernerSitePairAt i b)
    let p (i : ι) := if i ∈ S then 0 else -(g : ℂ)*f i
    have he (i : ι) :
        ((if i ∈ S then Q else wernerLocalBellKernel ((1+g)/3))
          (wernerSitePairAt i a) (wernerSitePairAt i b)) = p i+h i := by
      by_cases hi : i ∈ S
      · simp [hi,p,h]
      · rw [ite_eq_right hi,signed_local_entry]
        simp only [p,hi,ite_false,f,h,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
        ring
    simp only [clampedQKernel,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
    simp_rw [he]
    rw [Finset.prod_add,show (Finset.univ : Finset ι).powerset = Finset.univ by ext U; simp]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : U ∈ J.powerset
    · have hsub := Finset.mem_powerset.mp hU
      have hp : (∏ i ∈ U, p i) = ∏ i ∈ U, -(g : ℂ)*f i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hn := (Finset.mem_sdiff.mp (hsub hi)).2
        simp [p,hn]
      have hv : wernerQutritSectorKernel U a b = ∏ i, if i ∈ U then f i else h i := by
        simp only [wernerQutritSectorKernel,Matrix.of_apply]
        exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ U <;> simp [f,h,hi]
      rw [hp, hv, clamped_prod_partition,Finset.prod_mul_distrib,Finset.prod_const]
      rw [show w U = (-g)^U.card from ite_eq_left hU]
      simp only [Complex.ofReal_pow,Complex.ofReal_neg,mul_assoc]
    · have hbad : ∃ i ∈ U, i ∈ S := by
        by_contra! hnone
        exact hU (Finset.mem_powerset.mpr fun i hi => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,hnone i hi⟩)
      obtain ⟨i,hi,hsi⟩ := hbad
      rw [Finset.prod_eq_zero hi (by simp [p,hsi])]
      simp only [w,ite_eq_right hU,Complex.ofReal_zero,zero_mul]
  rw [wernerClampedQValue,hK,clamp_kernel_value_weighted_sum]
  simp only [w,ite_mul,zero_mul,← Finset.sum_filter]
  rw [show Finset.univ.filter (fun U => U ∈ J.powerset) = J.powerset by ext U; simp]
  rfl

/-- A rank-two bound on a retained register transfers to the exact
signed Bell-sector sum on any larger physical input. -/
theorem werner_retained_sector_endpoint_nonneg (g : ℝ) (hg : g < 8) (m : ℕ)
    (hep : NPT.EP (Fin m) 3 ((1+g)/3)) (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (J : Finset ι) (hJ : J.card = m) :
    0 ≤ ∑ U ∈ J.powerset, (-g)^U.card*wernerQutritSectorMass C U := by
  classical
  let S := Finset.univ \ J
  let β := {i : ι // i ∉ S}
  let e : β ≃ ↥J := Equiv.subtypeEquivRight (fun i => by simp [S])
  have hcard : Fintype.card β = m := (Fintype.card_congr e).trans (by simpa using hJ)
  have hden : 0 < 9-3*((1+g)/3) := by linarith
  have htail : NPT.EP β 3 ((1+g)/3) :=
    copy_ep_reindex _ hden (Fintype.equivOfCardEq (by simp [hcard])) hep
  have h := werner_clamped_q_value_nonneg ((1+g)/3) hden C hC S htail
  rw [werner_clamped_sector_expansion,
    show Finset.univ \ S = J by ext i; simp [S]] at h
  exact h

end RetainedSectorEndpoint

section TransverseChild

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shortened physical matrix obtained by conditioning on one member
of the transverse product frame at one site. -/
noncomputable abbrev wernerSingletonTransverseChild (C : NPT.Op ι 3) (i : ι)
    (k : ↥({i} : Finset ι) → WernerQutritFrameLabel) :=
  clampedConditional C {i} k

theorem werner_singleton_transverse_child_rank_two (C : NPT.Op ι 3)
    (hC : NPT.RankLE2 C) (i : ι) (k : ↥({i} : Finset ι) → WernerQutritFrameLabel) :
    NPT.RankLE2 (wernerSingletonTransverseChild C i k) :=
  clampedConditional_rank C {i} hC k

private theorem werner_transverse_child_of_clamped_average (t β : ℝ) (hden : 0<9-3*t)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (i j : ι) (hij : i≠j)
    (hshort : NPT.EP {r : ι // r ∉ ({i} : Finset ι)} 3 t)
    (havg : wernerClampedQValue t C {i}<β*wernerClampedQValue t C {i,j}) :
    ∃ k : ↥({i} : Finset ι) → WernerQutritFrameLabel,
      let X := wernerSingletonTransverseChild C i k
      let j' : {r : ι // r ∉ ({i} : Finset ι)} := ⟨j,by simpa using hij.symm⟩
      NPT.RankLE2 X ∧ 0≤NPT.q t X ∧ NPT.q t X<β*wernerClampedQValue t X {j'} := by
  let j' : {r : ι // r ∉ ({i} : Finset ι)} := ⟨j,by simpa using hij.symm⟩
  have hA := clamped_background_sum t C {i} ∅
  rw [Finset.map_empty,Finset.union_empty] at hA
  simp_rw [clamped_empty_eq_q t hden] at hA
  have hT : ({i} : Finset ι) ∪ ({j'} : Finset _).map (clampRestEmbedding {i})={i,j} := by
    ext r
    simp [j',clampRestEmbedding]
  have hB := clamped_background_sum t C {i} {j'}
  rw [hT] at hB
  rw [hA,hB,Finset.mul_sum] at havg
  have hbranch : ∃ k : ↥({i} : Finset ι) → WernerQutritFrameLabel,
      NPT.q t (clampedConditional C {i} k)<β*wernerClampedQValue t (clampedConditional C {i} k) {j'} := by
    by_contra! h
    apply (not_lt_of_ge _) havg
    refine Finset.sum_le_sum fun k _ => ?_
    have hk := mul_le_mul_of_nonneg_left (h k) (clampWeight_nonneg k)
    linarith only [hk]
  obtain ⟨k,hk⟩ := hbranch
  have hX := clampedConditional_rank C {i} hC k
  exact ⟨k,hX,hshort _ hX,hk⟩

/-- At a first failure, each pair of sites admits an ordered contraction
such that the shorter physical rank-two child consumes less than half
(with the exact quadratic correction) of its remaining site's clamped
energy. The child remains nonnegative for the unmodified shorter test. -/
theorem werner_fixed_first_failure_two_site_transverse_child (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C<0) (i j : ι) (hij : i≠j) :
    let t := fixedWernerParameter
    let γ : ℝ := (1/2)^256
    let β := 1/2+γ^2/16
    ∃ (a b : ι) (hab : a≠b), ((a=i ∧ b=j) ∨ (a=j ∧ b=i)) ∧
      ∃ k : ↥({a} : Finset ι) → WernerQutritFrameLabel,
        let X := wernerSingletonTransverseChild C a k
        let b' : {r : ι // r ∉ ({a} : Finset ι)} := ⟨b,by simpa using hab.symm⟩
        NPT.RankLE2 X ∧ 0≤NPT.q t X ∧ 0<wernerClampedQValue t X {b'} ∧
          NPT.q t X<β*wernerClampedQValue t X {b'} := by
  let t := fixedWernerParameter
  let γ : ℝ := (1/2)^256
  let β : ℝ := 1/2+γ^2/16
  have hden : 0<9-3*t := by linarith only [fixed_werner_candidate_parameter_range.2]
  have hβ : 0<β := by dsimp only [β]; positivity
  have hOld (a : ι) : NPT.EP {r : ι // r ∉ ({a} : Finset ι)} 3 t := by
    classical
    let ρ := {r : ι // r ∉ ({a} : Finset ι)}
    have hcard : Fintype.card ρ<Fintype.card ι := by
      apply Fintype.card_lt_of_injective_not_surjective (fun r : ρ => r.1) Subtype.val_injective
      intro h
      obtain ⟨r,hr⟩ := h a
      exact r.property (Finset.mem_singleton.mpr hr)
    let e : Fin (Fintype.card ρ) ≃ ρ := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact copy_ep_reindex t hden e (hshort (Fintype.card ρ) hcard)
  have hA (a b : ι) (hab : a≠b)
      (havg : wernerClampedQValue t C {a}<β*wernerClampedQValue t C {a,b}) :
      ∃ k : ↥({a} : Finset ι) → WernerQutritFrameLabel,
        let X := wernerSingletonTransverseChild C a k
        let b' : {r : ι // r ∉ ({a} : Finset ι)} := ⟨b,by simpa using hab.symm⟩
        NPT.RankLE2 X ∧ 0≤NPT.q t X ∧ 0<wernerClampedQValue t X {b'} ∧
          NPT.q t X<β*wernerClampedQValue t X {b'} := by
    obtain ⟨k,hr,hq,hk⟩ := werner_transverse_child_of_clamped_average t β hden C hC a b hab (hOld a) havg
    refine ⟨k,hr,hq,?_,hk⟩
    apply lt_of_mul_lt_mul_left _ hβ.le
    simpa only [mul_zero] using hq.trans_lt hk
  have hmin := (werner_fixed_first_failure_clamped_pair C hC hshort hneg i j hij).2.2.2.2
  change min (wernerClampedQValue t C {i}) (wernerClampedQValue t C {j})<
    β*wernerClampedQValue t C {i,j} at hmin
  by_cases h : wernerClampedQValue t C {i}≤wernerClampedQValue t C {j}
  · exact ⟨i,j,hij,Or.inl ⟨rfl,rfl⟩,hA i j hij (by rwa [min_eq_left h] at hmin)⟩
  · refine ⟨j,i,hij.symm,Or.inr ⟨rfl,rfl⟩,hA j i hij.symm ?_⟩
    rw [min_eq_right (le_of_not_ge h)] at hmin
    simpa only [Finset.pair_comm] using hmin

end TransverseChild

/-- Reindexing a chosen clamped site to the head expresses its energy
through the signed head slices and the signed trace of the same matrix. -/
theorem werner_singleton_clamped_head_slices {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (t : ℝ) (ht : 0<9-3*t) (C : NPT.Op κ 3)
    (e : κ ≃ Unit ⊕ ι) :
    let v (a : NPT.Idx (Unit ⊕ ι) 3) : NPT.Idx κ 3 := fun i => a (e i)
    let D := C.submatrix v v
    wernerClampedQValue t C {e.symm (.inl ())} =
      wernerSiteSliceSum t D-NPT.q t (wernerSiteWeightedTrace (fun _ => 1) D)/3 := by
  let v := wordReindex e
  let D := C.submatrix v v
  let ins : (Fin 3 × NPT.Idx ι 3) ≃ NPT.Idx (Unit ⊕ ι) 3 :=
    ⟨fun p => wernerSiteInsert p.1 p.2,
      fun a => (a (.inl ()), fun i => a (.inr i)),
      fun _ => rfl, fun a => by funext i; cases i <;> rfl⟩
  let j := ins.trans v
  let K := wernerBellTensor (Finset.univ : Finset ι) t
  have hgroup : wernerGroupedTensorValue Q K (C.submatrix j j)=
      wernerClampedQValue t C {e.symm (.inl ())} := by
    unfold wernerClampedQValue
    apply grouped_value_reindex
    intro p q
    let a := (j (p.1.1,p.2.1),j (p.1.2,p.2.2))
    let b := (j (q.1.1,q.2.1),j (q.1.2,q.2.2))
    let f (i : κ) := (if i ∈ ({e.symm (.inl ())} : Finset κ) then Q else wernerLocalBellKernel t)
      (wernerSitePairAt i a) (wernerSitePairAt i b)
    change (∏ i, f i)=_
    rw [←Equiv.prod_comp e.symm f,Fintype.prod_sum_type,Fintype.prod_unique]
    congr 1
    · simp [f,a,b,j,ins,v,wordReindex,wernerSiteInsert,wernerSitePairAt]
    · simp [f,a,b,j,ins,v,wordReindex,wernerSiteInsert,wernerSitePairAt,K,wernerBellTensor]
  let f (k : WernerQutritFrameLabel) (i : Fin 3) := star (wernerQutritFrameLeft k i)
  let g (k : WernerQutritFrameLabel) (i : Fin 3) := star (wernerQutritFrameRight k i)
  let w (k : WernerQutritFrameLabel) := wernerQutritFrameWeight k/3
  have hK : Q=∑ k, w k • vecMulVec (fun p => f k p.1*g k p.2)
      (star (fun p => f k p.1*g k p.2)) := by
    ext p q
    simpa only [w,f,g,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Complex.real_smul] using local_q_entry p q
  have hc (k : WernerQutritFrameLabel) :
      wernerGroupedProductContraction (f k) (g k) (C.submatrix j j)=
        wernerSiteProductContraction D (wernerQutritFrameLeft k) (wernerQutritFrameRight k) := by
    ext x y
    rw [werner_grouped_product_contraction_entry]
    simp only [wernerSiteProductContraction,Matrix.of_apply,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,f,g,star_star]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change wernerQutritFrameLeft k a*wernerQutritFrameRight k b*D (wernerSiteInsert a x) (wernerSiteInsert b y)=
      D (wernerSiteInsert a x) (wernerSiteInsert b y)*(wernerQutritFrameLeft k a*wernerQutritFrameRight k b)
    ring
  change wernerClampedQValue t C {e.symm (.inl ())} =
    wernerSiteSliceSum t D-NPT.q t (wernerSiteWeightedTrace (fun _ => 1) D)/3
  rw [←hgroup,werner_grouped_tensor_product_frame _ _ w f g hK]
  simp_rw [hc]
  simp_rw [show ∀ X : NPT.Op ι 3, wernerKernelValue K (fun p => X p.1 p.2)=NPT.q t X from
    fun X => werner_bell_tensor_value t ht X]
  change (∑ k, (wernerQutritFrameWeight k/3)*
    NPT.q t (wernerSiteProductContraction D (wernerQutritFrameLeft k) (wernerQutritFrameRight k)))=_
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div,werner_qutrit_frame_contraction_sum t ht]
  ring

section TwoSiteIncidence

private theorem directed_frame_cover {α K : Type*} [Fintype α] [Fintype K] [Nonempty α]
    [Nonempty K] (test : α → K → α → Prop)
    (h : ∀ a b, a≠b → (∃ k, test a k b) ∨ (∃ k, test b k a)) :
    ∃ a k, Fintype.card α-1≤2*Fintype.card K*
      (by classical exact ((Finset.univ : Finset α).filter (test a k)).card) := by
  classical
  let W (a : α) (k : K) (b : α) : ℕ := if test a k b then 1 else 0
  let D (a : α) (k : K) := ((Finset.univ : Finset α).filter (test a k)).card
  have hD (a : α) (k : K) : (∑ b, W a k b)=D a k := by
    have hC : (∑ _b ∈ (Finset.univ : Finset α).filter (test a k), (1:ℕ))=D a k := by simp [D]
    rw [Finset.sum_filter] at hC
    exact hC
  have hPair (a b : α) :
      (if a=b then 0 else 1:ℕ)≤(∑ k, W a k b)+(∑ k, W b k a) := by
    by_cases hab : a=b
    · simp [hab]
    simp only [hab,ite_false]
    rcases h a b hab with ⟨k,hk⟩|⟨k,hk⟩
    · have h₁ := Finset.single_le_sum (f:=fun k => W a k b) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
      rw [show W a k b=1 by simp [W,hk]] at h₁
      exact h₁.trans (Nat.le_add_right _ _)
    · have h₁ := Finset.single_le_sum (f:=fun k => W b k a) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
      rw [show W b k a=1 by simp [W,hk]] at h₁
      exact h₁.trans (Nat.le_add_left _ _)
  have hCount (a : α) : (∑ b : α, if a=b then 0 else 1:ℕ)=Fintype.card α-1 := by
    have he := Finset.sum_erase_add (Finset.univ : Finset α) (fun b => if a=b then (0:ℕ) else 1)
      (Finset.mem_univ a)
    simp only [ite_true,add_zero] at he
    rw [←he]
    calc
      _ = ∑ _b ∈ (Finset.univ : Finset α).erase a, (1:ℕ) := Finset.sum_congr rfl fun b hb => by
        simp [(Finset.mem_erase.mp hb).1.symm]
      _ = _ := by simp
  have hForward : (∑ a : α, ∑ b : α, ∑ k : K, W a k b)=∑ a, ∑ k, D a k := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp_rw [hD]
  have hBackward : (∑ a : α, ∑ b : α, ∑ k : K, W b k a)=∑ a, ∑ k, D a k := by
    rw [Finset.sum_comm,hForward]
  have hTotal : Fintype.card α*(Fintype.card α-1)≤(∑ a : α, ∑ k : K, D a k)+(∑ a : α, ∑ k : K, D a k) := by
    have hp := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset α)) =>
      Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset α)) => hPair a b
    simp_rw [hCount,Finset.sum_add_distrib] at hp
    rw [hForward,hBackward] at hp
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using hp
  obtain ⟨⟨a,k⟩,_,hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (α × K)) (fun p => D p.1 p.2) Finset.univ_nonempty
  have hUpper : (∑ a : α, ∑ k : K, D a k)≤Fintype.card α*(Fintype.card K*D a k) := by
    have hsum := Finset.sum_le_sum fun (b : α) (_ : b ∈ (Finset.univ : Finset α)) =>
      Finset.sum_le_sum fun (j : K) (_ : j ∈ (Finset.univ : Finset K)) => hmax (b,j) (Finset.mem_univ _)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using hsum
  refine ⟨a,k,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=α))
  calc
    _≤_ := hTotal.trans (add_le_add hUpper hUpper)
    _=_ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The other site lies in the low signed-cost region for a specified
single-site transverse measurement outcome. -/
def wernerLowCostAfterTransverse (C : NPT.Op ι 3) (a : ι) (z : WernerQutritFrameLabel) (b : ι) : Prop :=
  ∃ h : b≠a,
    let X := wernerSingletonTransverseChild C a (fun _ => z)
    let b' : {r : ι // r ∉ ({a} : Finset ι)} := ⟨b,by simpa using h⟩
    let s := fixedWernerParameter
    let γ : ℝ := (1/2)^256
    NPT.q s X<(1/2+γ^2/16)*wernerClampedQValue s X {b'}

/-- One transverse child of the possible first failure is simultaneously
low-cost at at least one forty-second of the remaining sites. This
uses one site and one physical product outcome for the entire set. -/
theorem werner_fixed_first_failure_shared_transverse_child [Nonempty ι]
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (hneg : NPT.q fixedWernerParameter C<0) :
    ∃ (a : ι) (z : WernerQutritFrameLabel),
      Fintype.card ι-1≤42*(by classical exact
        ((Finset.univ : Finset ι).filter (wernerLowCostAfterTransverse C a z)).card) := by
  have hCover (a b : ι) (hab : a≠b) :
      (∃ z, wernerLowCostAfterTransverse C a z b) ∨ (∃ z, wernerLowCostAfterTransverse C b z a) := by
    obtain ⟨i,j,hij,hor,k,_,_,_,hk⟩ :=
      werner_fixed_first_failure_two_site_transverse_child C hC hshort hneg a b hab
    let z := k ⟨i,Finset.mem_singleton_self i⟩
    have hfun : (fun _ : ↥({i} : Finset ι) => z)=k := by
      funext u
      have he : u=(⟨i,Finset.mem_singleton_self i⟩ : ↥({i} : Finset ι)) :=
        Subtype.ext (Finset.mem_singleton.mp u.property)
      rw [he]
    have hz : wernerLowCostAfterTransverse C i z j := by
      refine ⟨hij.symm,?_⟩
      rw [hfun]
      exact hk
    rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨z,hz⟩
    · exact Or.inr ⟨z,hz⟩
  have hCount : Fintype.card WernerQutritFrameLabel=21 := by
    norm_num [WernerQutritFrameLabel,FixedWernerPair,Fintype.card_sum,Fintype.card_prod]
  simpa only [hCount,show (2:ℕ)*21=42 by decide] using directed_frame_cover _ hCover

end TwoSiteIncidence

section ClampAmplification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem clamp_prefix_one_lower (t L : ℝ) (C : NPT.Op ι 3) (S : Finset ι)
    (m : ℕ) (hS : S.card=m+2) (hL : ∀ i ∈ S, L≤wernerClampedQValue t C {i}) :
    L≤wernerClampedPrefixAverage t C (clampMaskEmbedding S (m+2) hS) 1 := by
  let e := clampMaskEmbedding S (m+2) hS
  let H := Equiv.Perm (Fin (m+2))
  let N : ℝ := Fintype.card H
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card H:ℝ)
    exact_mod_cast (Fintype.card_pos (α:=H))
  have hlocal (p : H) : L≤wernerClampedQValue t C (orderedClampPrefix e p 1) := by
    let k : Fin (m+2) := ⟨0,by omega⟩
    have hi : e (p k)∈S := by
      let f : Fin (m+2) ≃ ↥S := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hS])
      exact (f (p k)).property
    have he : orderedClampPrefix e p 1={e (p k)} := by
      rw [show 1=0+1 by rfl,ordered_clamp_prefix_succ e p 0 (by omega)]
      simp [orderedClampPrefix,finClampPrefix,k]
    rw [he]
    exact hL _ hi
  change L≤(∑ p : H, wernerClampedQValue t C (orderedClampPrefix e p 1))/N
  apply (le_div_iff₀ hN).mpr
  have hsum := Finset.sum_le_sum (fun p (_ : p∈(Finset.univ : Finset H)) => hlocal p)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm L] using hsum

private theorem clamp_discount_bound (η : ℝ) (hη : 0≤η) (m : ℕ)
    (hm : η*(m : ℝ)≤1/16) : (1+η)^m≤3/2 := by
  have hprod : (1+η)^m*(1-(m : ℝ)*η)≤1 := by
    apply werner_one_add_pow_mul_one_sub η hη m
    linarith only [hm,mul_comm η (m : ℝ)]
  have hm' : (15/16:ℝ)≤1-(m : ℝ)*η := by linarith only [hm,mul_comm η (m : ℝ)]
  have hPower : 0≤(1+η)^m := pow_nonneg (by positivity) _
  have h := mul_le_mul_of_nonneg_left hm' hPower
  nlinarith only [hprod,h]

private theorem clamp_amplification_arithmetic (r L B q u v d A : ℝ)
    (hr : 0≤r) (hL : 0≤L) (hB : L≤B)
    (hq : 0≤q) (hq' : q≤(9/16)*L)
    (hu : (15/16)*r≤u) (hv : 0≤v) (hv' : v≤r) (hd : 0<d) (hd' : d≤3/2)
    (hrec : u*B-v*q≤d*A) :
    (r/4)*L≤A := by
  have hUpper : v*q≤r*((9/16)*L) := mul_le_mul hv' hq' hq (hv.trans hv')
  have hLower : ((15/16)*r)*L≤u*B := mul_le_mul hu hB hL
    ((mul_nonneg (by norm_num) hr).trans hu)
  have hScale : d*((r/4)*L)≤(3/2)*((r/4)*L) :=
    mul_le_mul_of_nonneg_right hd' (by positivity)
  apply le_of_mul_le_mul_left _ hd
  calc
    _≤(3/2)*((r/4)*L) := hScale
    _=((15/16)*r)*L-r*((9/16)*L) := by ring
    _≤u*B-v*q := sub_le_sub hLower hUpper
    _≤_ := hrec

/-- A physical signed test with a small unclamped cost must amplify
the common lower bound on its singleton clamped costs. The result
applies to any chosen subset, with one fixed signed matrix throughout. -/
theorem werner_clamped_mask_linear_amplification
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hshort : ∀ k < Fintype.card ι, NPT.EP (Fin k) 3 fixedWernerParameter)
    (S : Finset ι) (m : ℕ) (hS : S.card=m+2) (hm : m+2≤2^255)
    (L : ℝ) (hL : 0≤L)
    (hSingle : ∀ i ∈ S, L≤wernerClampedQValue fixedWernerParameter C {i})
    (hq : 0≤NPT.q fixedWernerParameter C) (hq' : NPT.q fixedWernerParameter C≤(9/16)*L) :
    ((S.card:ℝ)/4)*L≤wernerClampedQValue fixedWernerParameter C S := by
  let g : ℝ := (1/2)^256
  let η := g^2/8
  let d := 1+η
  let t := fixedWernerParameter
  let e := clampMaskEmbedding S (m+2) hS
  let B := wernerClampedPrefixAverage t C e
  have hη : 0≤η := by dsimp only [η]; positivity
  have hreal : (m : ℝ)+2≤(2:ℝ)^255 := by exact_mod_cast hm
  have hM : η*((m:ℝ)+1)*((m:ℝ)+2)≤1/16 := calc
    _≤η*(2:ℝ)^255*(2:ℝ)^255 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hreal]) hη)
        hreal (by positivity) (by positivity)
    _≤_ := by norm_num [η,g]
  have hM' : η*↑(m+1)*(↑(m+1)+1)≤1/16 := by
    push_cast
    convert hM using 1
    ring
  have hresp₁ := clamp_response_linear_bounds η hη (m+1) hM' (m+1) le_rfl
  have hresp₀ := clamp_response_linear_bounds η hη (m+1) hM' m (by omega)
  have hcoef₁ : (15/16)*((m:ℝ)+2)≤wernerClampResponse d (m+1) := by
    have h := hresp₁.1
    push_cast at h
    convert h using 1
    ring
  have hcoef₀ : wernerClampResponse d m≤(m:ℝ)+2 :=
    hresp₀.2.trans (by linarith)
  have hzero : 0≤wernerClampResponse d m :=
    werner_clamp_response_nonneg η hη (m+1) (hM'.trans (by norm_num)) m (by omega)
  have hd : 0<d^(m+1) := pow_pos (by dsimp only [d]; linarith only [hη]) _
  have hdisc : d^(m+1)≤3/2 := by
    apply clamp_discount_bound η hη (m+1)
    have hηm : 0≤η*↑(m+1) := mul_nonneg hη (Nat.cast_nonneg _)
    have hN : 0≤((m+1:ℕ):ℝ) := Nat.cast_nonneg _
    have hN' : (1:ℝ)≤((m+1:ℕ):ℝ)+1 := by linarith only [hN]
    calc
      η*↑(m+1)=η*↑(m+1)*1 := (mul_one _).symm
      _≤η*↑(m+1)*(↑(m+1)+1) := mul_le_mul_of_nonneg_left hN' hηm
      _≤_ := hM'
  have hB : L≤B 1 := clamp_prefix_one_lower t L C S m hS hSingle
  have hresp := werner_clamped_prefix_full_response C hC hshort m e (hM.trans (by norm_num))
  have hlast : B (m+2)=wernerClampedQValue t C S := clamp_mask_prefix_last t C S (m+2) hS
  change wernerClampResponse d (m+1)*B 1-wernerClampResponse d m*NPT.q t C≤d^(m+1)*B (m+2) at hresp
  rw [hlast] at hresp
  rw [hS,Nat.cast_add,Nat.cast_ofNat]
  exact clamp_amplification_arithmetic ((m:ℝ)+2) L (B 1) (NPT.q t C) _ _ _ _
    (by positivity) hL hB hq hq' hcoef₁ hzero hcoef₀ hd hdisc hresp

/-- The reflected positive Werner form dominates every signed
clamp, including masks of unbounded size. -/
theorem werner_clamped_value_le_reflected (g : ℝ) (hg : 0≤g)
    (C : NPT.Op ι 3) (S : Finset ι) :
    wernerClampedQValue ((1+g)/3) C S≤NPT.q ((1-g)/3) C := by
  have hden : 0<9-3*((1-g)/3) := by linarith only [hg]
  rw [←clamped_empty_eq_q ((1-g)/3) hden C]
  have ht : (1-g)/3=(1+(-g))/3 := by ring
  rw [ht,werner_clamped_sector_expansion,werner_clamped_sector_expansion]
  simp only [Finset.sdiff_empty,neg_neg]
  calc
    _≤∑ U ∈ (Finset.univ \ S).powerset, g^U.card*wernerQutritSectorMass C U := by
      refine Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right ?_
        (werner_qutrit_sector_mass_nonneg C U)
      calc
        (-g)^U.card ≤ |(-g)^U.card| := le_abs_self _
        _=g^U.card := by rw [abs_pow,abs_neg,abs_of_nonneg hg]
    _≤_ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr Finset.sdiff_subset) (fun U _ _ => by
        exact mul_nonneg (pow_nonneg hg _) (werner_qutrit_sector_mass_nonneg C U))

end ClampAmplification

set_option maxHeartbeats 900000 in
/-- A first failure would give one shorter rank-two matrix whose
signed clamp on a prescribed large mask dominates every common
lower bound on that mask's singleton costs by a factor of 2^248. -/
theorem werner_fixed_first_failure_amplified_shared_child_with_shorter_ep (h : ¬ AllCopyFixedCandidate) :
    let t := fixedWernerParameter
    let u := (1-(1/2:ℝ)^256)/3
    ∃ (n : ℕ), 7*2^253<n ∧
      ∃ (C : NPT.Op (Fin n) 3), NPT.RankLE2 C ∧ NPT.q t C<0 ∧
        ∃ (a : Fin n) (z : WernerQutritFrameLabel),
          let ρ := {r : Fin n // r ∉ ({a} : Finset (Fin n))}
          let X := wernerSingletonTransverseChild C a (fun _ => z)
          NPT.RankLE2 X ∧ 0≤NPT.q t X ∧
            (∀ k≤Fintype.card ρ, NPT.EP (Fin k) 3 t) ∧
            ∃ (S : Finset ρ) (L : ℝ), S.card=2^250 ∧ 0<L ∧
              (∀ i ∈ S, L≤wernerClampedQValue t X {i}) ∧ NPT.q t X≤(9/16)*L ∧
              (2:ℝ)^248*L≤wernerClampedQValue t X S ∧
                wernerClampedQValue t X S≤NPT.q u X := by
  classical
  let t := fixedWernerParameter
  let γ : ℝ := (1/2)^256
  let u := (1-γ)/3
  let β : ℝ := 1/2+γ^2/16
  have hγ : 0≤γ := by positivity
  have hβ : 0<β := by dsimp only [β]; positivity
  have hβ' : β≤9/16 := by norm_num [β,γ]
  have ht : 0<9-3*t := by linarith only [fixed_werner_candidate_parameter_range.2]
  obtain ⟨n,hn,hShort,C,hC,hNeg⟩ := werner_first_failure_minimal_paired h
  have hn' : 0<n := lt_of_le_of_lt (Nat.zero_le _) hn
  let _ : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  have hShort' : ∀ k < Fintype.card (Fin n), NPT.EP (Fin k) 3 t := by simpa using hShort
  obtain ⟨a,z,hCount⟩ := werner_fixed_first_failure_shared_transverse_child C hC hShort' hNeg
  let ρ := {r : Fin n // r ∉ ({a} : Finset (Fin n))}
  let X := wernerSingletonTransverseChild C a (fun _ => z)
  let A := wernerClampedQValue t X
  let f : ρ ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let T := (Finset.univ : Finset ρ).filter (fun b => wernerLowCostAfterTransverse C a z b.val)
  have hT : T.map f = (Finset.univ : Finset (Fin n)).filter (wernerLowCostAfterTransverse C a z) := by
    ext b
    simp only [T,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨r,hr,hrb⟩
      change r.val=b at hrb
      exact hrb ▸ hr
    · intro hb
      have hb' : b≠a := by obtain ⟨p,_⟩ := hb; exact p
      exact ⟨⟨b,by simpa using hb'⟩,hb,rfl⟩
  have hTc := congrArg Finset.card hT
  rw [Finset.card_map] at hTc
  rw [Fintype.card_fin,←hTc] at hCount
  have hsize : 2^250≤T.card := by
    have hnum : (42:ℕ)*2^250≤7*2^253 := by norm_num
    have hlarge : 7*2^253≤n-1 := by omega
    exact Nat.le_of_mul_le_mul_left (hnum.trans (hlarge.trans hCount)) (by decide)
  obtain ⟨S,hST,hS⟩ := Finset.exists_subset_card_eq hsize
  have hρ : Fintype.card ρ<n := by
    have h := Fintype.card_lt_of_injective_not_surjective f f.injective
      (by
        intro hg
        obtain ⟨r,hr⟩ := hg a
        exact r.property (Finset.mem_singleton.mpr hr))
    simpa only [Fintype.card_fin] using h
  have hShortX : ∀ k < Fintype.card ρ, NPT.EP (Fin k) 3 t :=
    fun k hk => hShort k (hk.trans hρ)
  have hEP : NPT.EP ρ 3 t :=
    copy_ep_reindex t ht (Fintype.equivFin ρ).symm (hShort (Fintype.card ρ) hρ)
  have hX : NPT.RankLE2 X := werner_singleton_transverse_child_rank_two C hC a _
  have hq : 0≤NPT.q t X := hEP X hX
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by rw [hS]; norm_num)
  let V := S.image (fun b => A {b})
  have hV : V.Nonempty := hnonempty.image _
  let L := V.min' hV
  have hmem : L∈V := V.min'_mem hV
  obtain ⟨b,hb,hbL⟩ := Finset.mem_image.mp hmem
  have hSmall : NPT.q t X<β*L := by
    have hgood : wernerLowCostAfterTransverse C a z b.val := (Finset.mem_filter.mp (hST hb)).2
    obtain ⟨_,hTest⟩ := hgood
    rw [←hbL]
    exact hTest
  have hL : 0<L := by
    apply lt_of_mul_lt_mul_left _ hβ.le
    simpa only [mul_zero] using hq.trans_lt hSmall
  have hFirst : ∀ b ∈ S, L≤A {b} :=
    fun b hb => V.min'_le _ (Finset.mem_image_of_mem (fun b => A {b}) hb)
  have hQuota : NPT.q t X≤(9/16)*L := hSmall.le.trans (mul_le_mul_of_nonneg_right hβ' hL.le)
  let m := (2:ℕ)^250-2
  have hm : m+2=(2:ℕ)^250 := by norm_num [m]
  have hS' : S.card=m+2 := hS.trans hm.symm
  have hAmp := werner_clamped_mask_linear_amplification X hX hShortX S m hS'
    (by rw [hm]; norm_num) L hL.le hFirst hq hQuota
  have hAmp' : (2:ℝ)^248*L≤A S := by
    rw [hS] at hAmp
    norm_num at hAmp ⊢
    exact hAmp
  exact ⟨n,hn,C,hC,hNeg,a,z,hX,hq,
    (fun k hk => hShort k (hk.trans_lt hρ)),S,L,hS,hL,hFirst,hQuota,hAmp',
    werner_clamped_value_le_reflected γ hγ X S⟩

theorem werner_fixed_first_failure_amplified_shared_child (h : ¬ AllCopyFixedCandidate) :
    let t := fixedWernerParameter
    let u := (1-(1/2:ℝ)^256)/3
    ∃ (n : ℕ), 7*2^253<n ∧
      ∃ (C : NPT.Op (Fin n) 3), NPT.RankLE2 C ∧ NPT.q t C<0 ∧
        ∃ (a : Fin n) (z : WernerQutritFrameLabel),
          let ρ := {r : Fin n // r ∉ ({a} : Finset (Fin n))}
          let X := wernerSingletonTransverseChild C a (fun _ => z)
          NPT.RankLE2 X ∧ 0≤NPT.q t X ∧
            ∃ (S : Finset ρ) (L : ℝ), S.card=2^250 ∧ 0<L ∧
              (∀ i ∈ S, L≤wernerClampedQValue t X {i}) ∧ NPT.q t X≤(9/16)*L ∧
              (2:ℝ)^248*L≤wernerClampedQValue t X S ∧
                wernerClampedQValue t X S≤NPT.q u X := by
  obtain ⟨n,hn,C,hC,hNeg,a,z,hX,hq,_,S,L,hS,hL,hFirst,hQuota,hAmp,hRef⟩ :=
    werner_fixed_first_failure_amplified_shared_child_with_shorter_ep h
  exact ⟨n,hn,C,hC,hNeg,a,z,hX,hq,S,L,hS,hL,hFirst,hQuota,hAmp,hRef⟩

section CopyTensorClamps

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Tensor product of coefficient matrices on disjoint copy registers,
with rows and columns still grouped by the physical parties. -/
def wernerCopyTensor (A : NPT.Op ι 3) (B : NPT.Op κ 3) : NPT.Op (ι ⊕ κ) 3 :=
  Matrix.of fun p q => A (p ∘ Sum.inl) (q ∘ Sum.inl)*B (p ∘ Sum.inr) (q ∘ Sum.inr)

private def copyTensorWords : (NPT.Idx ι 3 × NPT.Idx κ 3) ≃ NPT.Idx (ι ⊕ κ) 3 :=
  ⟨fun p => Sum.elim p.1 p.2,fun p => (p ∘ Sum.inl,p ∘ Sum.inr),
    fun _ => rfl,fun _ => by funext j; cases j <;> rfl⟩

private theorem qutrit_clamp_kernel_conj (t : ℝ) (S : Finset ι)
    (p q : QutritBipartiteIndex ι) :
    star (clampedQKernel t S p q)=clampedQKernel t S q p := by
  have hbell (p q : FixedWernerPair) : star (wernerBellRaw p q)=wernerBellRaw q p := by
    simp only [wernerBellRaw,Matrix.vecMulVec_apply,Pi.star_apply,star_mul,star_star]
  have hOne (p q : FixedWernerPair) :
      star ((1:Local) p q)=(1:Local) q p := by
    by_cases h : p=q
    · simp [Matrix.one_apply,h]
    · simp [h,Ne.symm h]
  have hcast (r : ℝ) : star (r:ℂ)=(r:ℂ) := Complex.conj_ofReal r
  have hQ (p q : FixedWernerPair) : star (Q p q)=Q q p := by
    simp only [wernerQutritBellComplement,wernerQutritBellProjector,Matrix.sub_apply,
      Matrix.smul_apply,Complex.real_smul,star_sub,star_mul,hcast,hOne,hbell]
    ring
  have hK (p q : FixedWernerPair) :
      star (wernerLocalBellKernel t p q)=wernerLocalBellKernel t q p := by
    simp only [wernerLocalBellKernel,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,
      star_sub,star_mul,hcast,hOne,hbell]
    ring
  simp only [clampedQKernel,Matrix.of_apply,star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j∈S
  · simp only [h,ite_true,hQ]
  · simp only [h,ite_false,hK]

private theorem clamped_bilinear_im_zero (t : ℝ) (S : Finset ι)
    (v : QutritBipartiteIndex ι → ℂ) :
    (star v ⬝ᵥ (clampedQKernel t S*ᵥv)).im=0 := by
  let z := star v ⬝ᵥ (clampedQKernel t S*ᵥv)
  have hz : star z=z := by
    simp only [z,dotProduct,Matrix.mulVec,Finset.mul_sum,star_sum,Pi.star_apply,
      star_mul,star_star,qutrit_clamp_kernel_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have h := congrArg Complex.im hz
  change -z.im=z.im at h
  change z.im=0
  linarith only [h]

private theorem copy_tensor_quadratic_mul {α β : Type*} [Fintype α] [Fintype β]
    (K : Matrix α α ℂ) (L : Matrix β β ℂ) (x : α → ℂ) (y : β → ℂ) :
    let z (p : α × β) := x p.1*y p.2
    star z ⬝ᵥ ((K⊗ₖL)*ᵥz)=(star x ⬝ᵥ (K*ᵥx))*(star y ⬝ᵥ (L*ᵥy)) := by
  let z (p : α × β) := x p.1*y p.2
  have hvec (p : α × β) : ((K⊗ₖL)*ᵥz) p=(K*ᵥx) p.1*(L*ᵥy) p.2 := by
    simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,z]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  change star z ⬝ᵥ ((K⊗ₖL)*ᵥz)=_
  simp only [dotProduct,Fintype.sum_prod_type,hvec,Pi.star_apply,z,star_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Signed clamping factors exactly on copy tensors, with independent
masks on the two physical registers. -/
theorem werner_clamped_copy_tensor (t : ℝ) (A : NPT.Op ι 3) (B : NPT.Op κ 3)
    (S : Finset ι) (T : Finset κ) :
    wernerClampedQValue t (wernerCopyTensor A B) (S.map Function.Embedding.inl ∪ T.map Function.Embedding.inr)=
      wernerClampedQValue t A S*wernerClampedQValue t B T := by
  let e := copyTensorWords (ι:=ι) (κ:=κ)
  let K := clampedQKernel t S
  let L := clampedQKernel t T
  let X := wernerCopyTensor A B
  let U := S.map (Function.Embedding.inl : ι ↪ ι ⊕ κ) ∪ T.map Function.Embedding.inr
  have hG : wernerGroupedTensorValue K L (X.submatrix e e)=wernerClampedQValue t X U := by
    unfold wernerClampedQValue
    apply grouped_value_reindex
    intro p q
    simp [clampedQKernel,K,L,Fintype.prod_sum_type,U,e,copyTensorWords,wernerSitePairAt]
    rfl
  let x (p : QutritBipartiteIndex ι) := A p.1 p.2
  let y (p : QutritBipartiteIndex κ) := B p.1 p.2
  let z (p : QutritBipartiteIndex ι × QutritBipartiteIndex κ) := x p.1*y p.2
  have h := copy_tensor_quadratic_mul K L x y
  change wernerClampedQValue t X U=wernerClampedQValue t A S*wernerClampedQValue t B T
  rw [←hG]
  change (star z ⬝ᵥ ((K⊗ₖL)*ᵥz)).re=(star x ⬝ᵥ (K*ᵥx)).re*(star y ⬝ᵥ (L*ᵥy)).re
  rw [h,Complex.mul_re,clamped_bilinear_im_zero t S x,zero_mul,sub_zero]

/-- Copy coordinates and the clamp mask can be relabeled together. -/
theorem werner_clamped_q_copy_reindex (t : ℝ) (C : NPT.Op ι 3) (e : ι ≃ κ) (S : Finset ι) :
    let v (x : NPT.Idx κ 3) : NPT.Idx ι 3 := fun j => x (e j)
    wernerClampedQValue t (C.submatrix v v) (S.map e.toEmbedding)=wernerClampedQValue t C S := by
  let v := wordReindex e
  let w := Equiv.prodCongr v v
  let K := clampedQKernel t S
  have hK : clampedQKernel t (S.map e.toEmbedding)=K.submatrix w w := by
    ext p q
    let f (i : ι) := (if i∈S then Q else wernerLocalBellKernel t)
      (wernerSitePairAt i (w p)) (wernerSitePairAt i (w q))
    change _=∏ i, f i
    rw [←Equiv.prod_comp e.symm f]
    simp [f,clampedQKernel,w,v,wordReindex,wernerSitePairAt]
  change wernerClampedQValue t (C.submatrix v v) (S.map e.toEmbedding)=_
  rw [wernerClampedQValue,hK,wernerClampedQValue]
  simp only [wernerKernelValue,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,
    Matrix.submatrix_apply]
  let f (p q : QutritBipartiteIndex ι) := star (C p.1 p.2)*(K p q*C q.1 q.2)
  change (∑ p, ∑ q, f (w p) (w q)).re=(∑ p, ∑ q, f p q).re
  congr 1
  exact Fintype.sum_equiv w _ _ fun p => Equiv.sum_comp w (f (w p))

/-- The actual signed expectation factors even before any copy is clamped. -/
theorem werner_q_copy_tensor (t : ℝ) (ht : 0<9-3*t) (A : NPT.Op ι 3) (B : NPT.Op κ 3) :
    NPT.q t (wernerCopyTensor A B)=NPT.q t A*NPT.q t B := by
  simpa only [Finset.map_empty,Finset.empty_union,clamped_empty_eq_q t ht] using
    werner_clamped_copy_tensor t A B ∅ ∅

/-- Left singleton clamps of a copy tensor only clamp the left block. -/
theorem werner_clamped_copy_tensor_left (t : ℝ) (ht : 0<9-3*t)
    (A : NPT.Op ι 3) (B : NPT.Op κ 3) (i : ι) :
    wernerClampedQValue t (wernerCopyTensor A B) {Sum.inl i}=
      wernerClampedQValue t A {i}*NPT.q t B := by
  simpa only [Finset.map_empty,Finset.union_empty,Finset.map_singleton,
    Function.Embedding.inl_apply,clamped_empty_eq_q t ht] using
    werner_clamped_copy_tensor t A B {i} ∅

/-- Right singleton clamps of a copy tensor only clamp the right block. -/
theorem werner_clamped_copy_tensor_right (t : ℝ) (ht : 0<9-3*t)
    (A : NPT.Op ι 3) (B : NPT.Op κ 3) (j : κ) :
    wernerClampedQValue t (wernerCopyTensor A B) {Sum.inr j}=
      NPT.q t A*wernerClampedQValue t B {j} := by
  simpa only [Finset.map_empty,Finset.empty_union,Finset.map_singleton,
    Function.Embedding.inr_apply,clamped_empty_eq_q t ht] using
    werner_clamped_copy_tensor t A B ∅ {j}

end CopyTensorClamps

private theorem dyad_of_zero_two_minors {α : Type*} (A : Matrix α α ℂ)
    (hminor : ∀ a b c d : α, A a c*A b d-A a d*A b c=0) :
    ∃ u v : α → ℂ, A=Matrix.vecMulVec u v := by
  classical
  by_cases hn : ∃ i j, A i j≠0
  · obtain ⟨i,j,hij⟩ := hn
    refine ⟨fun a => A a j,fun b => A i b/A i j,?_⟩
    ext a b
    simp only [Matrix.vecMulVec_apply]
    field_simp [hij]
    linear_combination hminor i a j b
  · push Not at hn
    refine ⟨0,0,?_⟩
    ext a b
    simp [hn]

private theorem non_dyad_has_two_minor {α : Type*} (A : Matrix α α ℂ)
    (h : ¬ ∃ u v : α → ℂ, A=Matrix.vecMulVec u v) :
    ∃ r c : Fin 2 → α, (A.submatrix r c).det≠0 := by
  classical
  by_contra! hdet
  refine h (dyad_of_zero_two_minors A ?_)
  intro a b c d
  have he := hdet ![a,b] ![c,d]
  rw [Matrix.det_fin_two] at he
  exact he

/-- A tensor product of Schmidt coefficient matrices of rank at most
two must have a one-term Schmidt factor on at least one block. -/
theorem werner_copy_tensor_rank_at_most_two_has_dyad {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : NPT.Op ι 3) (B : NPT.Op κ 3) (h : (wernerCopyTensor A B).rank≤2) :
    (∃ u v : NPT.Idx ι 3 → ℂ, A=Matrix.vecMulVec u v) ∨
    (∃ u v : NPT.Idx κ 3 → ℂ, B=Matrix.vecMulVec u v) := by
  classical
  by_contra hn
  obtain ⟨l,r,hA⟩ := non_dyad_has_two_minor A (fun hd => hn (Or.inl hd))
  obtain ⟨p,q,hB⟩ := non_dyad_has_two_minor B (fun hd => hn (Or.inr hd))
  let M := A.submatrix l r
  let N := B.submatrix p q
  have hAB : (M⊗ₖN).det≠0 := by
    rw [Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)
  let e := copyTensorWords (ι:=ι) (κ:=κ)
  let v (a : Fin 2 × Fin 2) := e (l a.1,p a.2)
  let w (a : Fin 2 × Fin 2) := e (r a.1,q a.2)
  have hs : (wernerCopyTensor A B).submatrix v w=M⊗ₖN := rfl
  have hl := Matrix.rank_submatrix_le (wernerCopyTensor A B) v w
  rw [hs,Matrix.rank_of_det_ne_zero hAB,Fintype.card_prod,Fintype.card_fin] at hl
  omega

section ReflectedClampContinuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive reflected form also dominates the magnitude of a
signed clamp, since clamping merely removes sectors from its expansion. -/
theorem werner_clamped_abs_le_reflected (g : ℝ) (hg : 0≤g)
    (C : NPT.Op ι 3) (S : Finset ι) :
    |wernerClampedQValue ((1+g)/3) C S|≤NPT.q ((1-g)/3) C := by
  have hden : 0<9-3*((1-g)/3) := by linarith only [hg]
  rw [←clamped_empty_eq_q ((1-g)/3) hden C]
  have ht : (1-g)/3=(1+(-g))/3 := by ring
  rw [ht,werner_clamped_sector_expansion,werner_clamped_sector_expansion]
  simp only [Finset.sdiff_empty,neg_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg hg,abs_of_nonneg (werner_qutrit_sector_mass_nonneg C _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powerset_mono.mpr Finset.sdiff_subset)
    (fun U _ _ => mul_nonneg (pow_nonneg hg _) (werner_qutrit_sector_mass_nonneg C U))

private theorem clamped_two_term_real (t : ℝ) (S : Finset ι) (X Y : NPT.Op ι 3) (a b : ℝ) :
    let F := fun Z => wernerClampedQValue t Z S
    F (a • X+b • Y)=a^2*F X+b^2*F Y+a*b*(F (X+Y)-F X-F Y) := by
  let K := clampedQKernel t S
  let x (p : QutritBipartiteIndex ι) := X p.1 p.2
  let y (p : QutritBipartiteIndex ι) := Y p.1 p.2
  let QF (v : QutritBipartiteIndex ι → ℂ) := (star v ⬝ᵥ (K*ᵥv)).re
  have hxy : (fun p : QutritBipartiteIndex ι => (X+Y) p.1 p.2)=x+y := rfl
  have hab : (fun p : QutritBipartiteIndex ι => (a • X+b • Y) p.1 p.2)=(a:ℂ) • x+(b:ℂ) • y := by
    funext p
    simp only [Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,x,y]
  change QF (fun p => (a • X+b • Y) p.1 p.2)=
    a^2*QF x+b^2*QF y+a*b*(QF (fun p => (X+Y) p.1 p.2)-QF x-QF y)
  rw [hab,hxy]
  simp only [QF,star_add,star_smul,Complex.star_def,Complex.conj_ofReal,Matrix.mulVec_add,
    Matrix.mulVec_smul,dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
    Complex.add_re,Complex.ofReal_re,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private theorem reflected_clamp_perturbation_arithmetic (R L r m d : ℝ)
    (hR : 0<R) (hL : 0<L) (hr : r=L/(32*R))
    (hm : m≤2*R) (hd : d≤L^2/(512*R)) :
    2*(r^2*m+d)≤(4*r)*(L/16) := by
  have ha := mul_le_mul_of_nonneg_left hm (sq_nonneg r)
  calc
    _≤2*(r^2*(2*R)+L^2/(512*R)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hd) (by norm_num)
    _=_ := by rw [hr]; field_simp [hR.ne']; ring

/-- Reflected-energy closeness controls every signed clamp with
the same error bound. The comparison uses q at the reflected
parameter on the actual difference of the physical matrices. -/
theorem werner_fixed_clamp_reflected_error (X Y : NPT.Op ι 3) (S : Finset ι)
    (L : ℝ) (hL : 0<L)
    (hNear :
      let u := (1-(1/2:ℝ)^256)/3
      let R := NPT.q u X+NPT.q u Y
      0<R ∧ NPT.q u (X-Y)≤L^2/(512*R)) :
    |wernerClampedQValue fixedWernerParameter X S-wernerClampedQValue fixedWernerParameter Y S|≤L/16 := by
  let g : ℝ := (1/2)^256
  let u := (1-g)/3
  let t := fixedWernerParameter
  let F (Z : NPT.Op ι 3) := wernerClampedQValue t Z S
  let U (Z : NPT.Op ι 3) := wernerClampedQValue u Z ∅
  let R := U X+U Y
  let D := X-Y
  let M := X+Y
  let r := L/(32*R)
  have hg : 0≤g := by positivity
  have hu : 0<9-3*u := by dsimp only [u]; linarith only [hg]
  have hU (Z : NPT.Op ι 3) : U Z=NPT.q u Z := clamped_empty_eq_q u hu Z
  obtain ⟨hR,hD⟩ : 0<R ∧ U D≤L^2/(512*R) := by
    simpa only [R,D,hU] using hNear
  have hr : 0<r := div_pos hL (mul_pos (by norm_num) hR)
  have hAbs (Z : NPT.Op ι 3) : |F Z|≤U Z := by
    rw [hU]
    exact werner_clamped_abs_le_reflected g hg Z S
  have hM : U M≤2*R := by
    have hp := clamped_two_term_real u ∅ X Y 1 (-1)
    change U ((1:ℝ) • X+(-1:ℝ) • Y)=
      (1:ℝ)^2*U X+(-1:ℝ)^2*U Y+(1:ℝ)*(-1)*(U (X+Y)-U X-U Y) at hp
    have hone : (-1:ℝ)^2=1 := by norm_num
    simp only [one_smul,neg_one_smul,←sub_eq_add_neg,one_pow,hone,one_mul,neg_one_mul] at hp
    have hDn := (abs_nonneg (F D)).trans (hAbs D)
    change U (X-Y)=_ at hp
    dsimp only [D,M,R] at hDn ⊢
    linarith only [hp,hDn]
  let A := r • M+D
  let B := r • M-D
  have hA : A=(r+1) • X+(r-1) • Y := by
    ext a b
    simp only [A,M,D,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Complex.real_smul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hB : B=(r-1) • X+(r+1) • Y := by
    ext a b
    simp only [B,M,D,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Complex.real_smul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hDiff : F A-F B=(4*r)*(F X-F Y) := by
    rw [hA,hB]
    have h₁ := clamped_two_term_real t S X Y (r+1) (r-1)
    have h₂ := clamped_two_term_real t S X Y (r-1) (r+1)
    change F ((r+1) • X+(r-1) • Y)=_ at h₁
    change F ((r-1) • X+(r+1) • Y)=_ at h₂
    rw [h₁,h₂]
    ring
  have hSum : U A+U B=2*(r^2*U M+U D) := by
    have h₁ := clamped_two_term_real u ∅ M D r 1
    have h₂ := clamped_two_term_real u ∅ M D r (-1)
    change U (r • M+(1:ℝ) • D)=_ at h₁
    change U (r • M+(-1:ℝ) • D)=_ at h₂
    simp only [one_smul] at h₁
    simp only [neg_one_smul,←sub_eq_add_neg] at h₂
    change U (r • M+D)+U (r • M-D)=_
    rw [h₁,h₂]
    ring
  change |F X-F Y|≤L/16
  have hr4 : 0<4*r := mul_pos (by norm_num) hr
  apply le_of_mul_le_mul_left _ hr4
  calc
    (4*r)*|F X-F Y|=|F A-F B| := by rw [hDiff,abs_mul,abs_of_pos hr4]
    _≤|F A|+|F B| := by simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (F A) (0:ℝ) (F B))
    _≤U A+U B := add_le_add (hAbs A) (hAbs B)
    _=2*(r^2*U M+U D) := hSum
    _≤_ := reflected_clamp_perturbation_arithmetic R L r (U M) (U D) hR hL rfl hM hD

/-- The corresponding error bound for the unclamped signed value. -/
theorem werner_fixed_signed_reflected_error (X Y : NPT.Op ι 3)
    (L : ℝ) (hL : 0<L)
    (hNear :
      let u := (1-(1/2:ℝ)^256)/3
      let R := NPT.q u X+NPT.q u Y
      0<R ∧ NPT.q u (X-Y)≤L^2/(512*R)) :
    |NPT.q fixedWernerParameter X-NPT.q fixedWernerParameter Y|≤L/16 := by
  have hden : 0<9-3*fixedWernerParameter := by linarith only [fixed_werner_candidate_parameter_range.2]
  simpa only [clamped_empty_eq_q fixedWernerParameter hden] using
    werner_fixed_clamp_reflected_error X Y ∅ L hL hNear

end ReflectedClampContinuity

section IdentityErasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity on the erased copy registers, with the same signed
Werner factors on all retained registers. -/
noncomputable def wernerIdentityErasureKernel (s : ℝ) (A : Finset ι) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  Matrix.of fun p q => ∏ i, (if i∈A then (1:Local) else wernerLocalBellKernel s)
    (wernerSitePairAt i p) (wernerSitePairAt i q)

noncomputable def wernerIdentityErasureValue (s : ℝ) (X : NPT.Op ι 3) (A : Finset ι) : ℝ :=
  wernerKernelValue (wernerIdentityErasureKernel s A) (fun p => X p.1 p.2)

omit [DecidableEq ι] in
private theorem identity_register_factor
    (p q : QutritBipartiteIndex ι) :
    (∏ i, (1:Local) (wernerSitePairAt i p) (wernerSitePairAt i q))=
      (1:Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ) p q := by
  by_cases hp : p=q
  · subst q
    simp
  · have hn : ∃ i, wernerSitePairAt i p≠wernerSitePairAt i q := by
      by_contra! h
      apply hp
      exact Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))
    obtain ⟨i,hi⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp only [Matrix.one_apply,hp,ite_false]

/-- Identity erasure is an exact sum over computational-basis product
contractions, so retained-copy positivity applies to the original
physical Schmidt-rank-two test. -/
theorem werner_identity_erasure_value_nonneg (s : ℝ) (hs : 0<9-3*s)
    (X : NPT.Op ι 3) (hX : NPT.RankLE2 X) (A : Finset ι)
    (hRest : NPT.EP {i : ι // i ∉ A} 3 s) :
    0≤wernerIdentityErasureValue s X A := by
  classical
  let α := ↥A
  let β := {i : ι // i ∉ A}
  let e := clampedWord A
  let D := X.submatrix e e
  let K : Matrix (QutritBipartiteIndex α) (QutritBipartiteIndex α) ℂ := 1
  let L := wernerBellTensor (Finset.univ : Finset β) s
  have hin (r : NPT.Idx α 3 × NPT.Idx β 3) (i : ↥A) :
      e r i.val=r.1 i := by
    change (if h : i.val∈A then r.1 ⟨i.val,h⟩ else r.2 ⟨i.val,h⟩)=_
    rw [dite_eq_left i.property]
  have hVal : wernerGroupedTensorValue K L D=wernerIdentityErasureValue s X A := by
    unfold wernerIdentityErasureValue
    apply grouped_value_reindex
    intro p q
    let j := clampedCopies A
    let a := (e (p.1.1,p.2.1),e (p.1.2,p.2.2))
    let b := (e (q.1.1,q.2.1),e (q.1.2,q.2.2))
    let f (i : ι) := (if i∈A then (1:Local) else wernerLocalBellKernel s)
      (wernerSitePairAt i a) (wernerSitePairAt i b)
    change (∏ i, f i)=_
    rw [←Equiv.prod_comp j.symm f,Fintype.prod_sum_type]
    congr 1
    · change _=(1:Matrix (QutritBipartiteIndex α) (QutritBipartiteIndex α) ℂ) p.1 q.1
      rw [←identity_register_factor p.1 q.1]
      refine Finset.prod_congr rfl fun i _ => ?_
      change f i.val=_
      have ha : wernerSitePairAt i.val a=wernerSitePairAt i p.1 :=
        Prod.ext (hin (p.1.1,p.2.1) i) (hin (p.1.2,p.2.2) i)
      have hb : wernerSitePairAt i.val b=wernerSitePairAt i q.1 :=
        Prod.ext (hin (q.1.1,q.2.1) i) (hin (q.1.2,q.2.2) i)
      dsimp only [f]
      rw [ite_eq_left i.property,ha,hb]
    · simp only [L,wernerBellTensor,Matrix.of_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [f,j,clampedCopies,i.property,a,b,e,clampedWord,wernerSitePairAt]
  let f (k : QutritBipartiteIndex α) (p : NPT.Idx α 3) : ℂ := if p=k.1 then 1 else 0
  let g (k : QutritBipartiteIndex α) (q : NPT.Idx α 3) : ℂ := if q=k.2 then 1 else 0
  have hk : K=∑ k : QutritBipartiteIndex α, (1:ℝ) •
      vecMulVec (fun p => f k p.1*g k p.2) (star (fun p => f k p.1*g k p.2)) := by
    ext p q
    have hh (k b : QutritBipartiteIndex α) : f k b.1*g k b.2=if b=k then 1 else 0 := by
      by_cases h₁ : b.1=k.1 <;> by_cases h₂ : b.2=k.2 <;> simp [f,g,h₁,h₂,Prod.ext_iff]
    simp only [K,Matrix.sum_apply,one_smul,Matrix.vecMulVec_apply,Pi.star_apply,hh]
    rw [Finset.sum_eq_single p]
    · simp only [ite_true,one_mul,Matrix.one_apply]
      by_cases h : p=q <;> simp [h,eq_comm]
    · intro k _ hk'
      simp [Ne.symm hk']
    · simp
  rw [←hVal,werner_grouped_tensor_product_frame _ _ _ _ _ hk]
  apply Finset.sum_nonneg
  intro k _
  rw [one_mul]
  let Y := wernerGroupedProductContraction (f k) (g k) D
  have hY : NPT.RankLE2 Y := by
    obtain ⟨U,V,hUV⟩ := hX
    change NPT.RankLE2 (wernerGroupedProductContraction (f k) (g k) (X.submatrix e e))
    rw [hUV]
    exact werner_grouped_product_contraction_rank_two _ _ (U.submatrix e id) (V.submatrix e id)
  change 0≤wernerKernelValue L (fun p => Y p.1 p.2)
  have hq : wernerKernelValue L (fun p => Y p.1 p.2)=NPT.q s Y :=
    werner_bell_tensor_value s hs Y
  exact hq.symm ▸ hRest Y hY

theorem werner_identity_erasure_value_nonneg_of_finite (s : ℝ) (hs : 0<9-3*s)
    (X : NPT.Op ι 3) (hX : NPT.RankLE2 X)
    (hShort : ∀ k≤Fintype.card ι, NPT.EP (Fin k) 3 s) (A : Finset ι) :
    0≤wernerIdentityErasureValue s X A := by
  let β := {i : ι // i ∉ A}
  have hcard : Fintype.card β≤Fintype.card ι :=
    Fintype.card_le_of_injective (fun i : β => i.val) Subtype.val_injective
  have hRest : NPT.EP β 3 s :=
    copy_ep_reindex s hs (Fintype.equivFin β).symm (hShort (Fintype.card β) hcard)
  exact werner_identity_erasure_value_nonneg s hs X hX A hRest

/-- A nonempty erasure uses strictly fewer copies even when the
full register is the first possible failure. -/
theorem werner_identity_erasure_value_nonneg_of_shorter (s : ℝ) (hs : 0<9-3*s)
    (X : NPT.Op ι 3) (hX : NPT.RankLE2 X)
    (hShort : ∀ k<Fintype.card ι, NPT.EP (Fin k) 3 s) (A : Finset ι) (hA : A.Nonempty) :
    0≤wernerIdentityErasureValue s X A := by
  let β := {i : ι // i ∉ A}
  let f : β ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  have hcard : Fintype.card β<Fintype.card ι := by
    apply Fintype.card_lt_of_injective_not_surjective f f.injective
    intro h
    obtain ⟨i,hi⟩ := hA
    obtain ⟨j,hj⟩ := h i
    change j.val=i at hj
    exact j.property (hj.symm ▸ hi)
  have hRest : NPT.EP β 3 s :=
    copy_ep_reindex s hs (Fintype.equivFin β).symm (hShort (Fintype.card β) hcard)
  exact werner_identity_erasure_value_nonneg s hs X hX A hRest

/-- The linear coefficient of identity erasure measures the same
singleton deficit, with its exact normalization. -/
theorem werner_identity_erasure_singleton_relation (g : ℝ) (hg : g<8)
    (X : NPT.Op ι 3) (i : ι) :
    let s := (1+g)/3
    g*wernerIdentityErasureValue s X {i}=
      (1+g)*wernerClampedQValue s X {i}-NPT.q s X := by
  let s := (1+g)/3
  have hloc : g • (1:Local)=(1+g) • Q-wernerLocalBellKernel s := by
    rw [signed_local_entry]
    ext p q
    simp only [wernerQutritBellComplement,Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_one]
    ring
  have hK : g • wernerIdentityErasureKernel s {i}=
      (1+g) • clampedQKernel s {i}-wernerBellTensor Finset.univ s := by
    ext p q
    let a (j : ι) := wernerSitePairAt j p
    let b (j : ι) := wernerSitePairAt j q
    let B (j : ι) := wernerLocalBellKernel s (a j) (b j)
    let R := ∏ j ∈ Finset.univ \ {i}, B j
    have hfact (E : Local) :
        (∏ j, (if j∈({i}:Finset ι) then E else wernerLocalBellKernel s) (a j) (b j))=
          E (a i) (b i)*R := by
      have h := clamped_prod_partition ({i}:Finset ι) (fun j => E (a j) (b j)) B
      simp only [Finset.prod_singleton] at h
      have hm (j : ι) : (if j∈({i}:Finset ι) then E else wernerLocalBellKernel s) (a j) (b j)=
          if j∈({i}:Finset ι) then E (a j) (b j) else B j := by
        by_cases hj : j∈({i}:Finset ι) <;> simp only [hj,ite_true,ite_false,B]
      simp_rw [hm]
      exact h
    have hfull : (∏ j, B j)=B i*R := by
      have h := hfact (wernerLocalBellKernel s)
      simpa only [ite_self] using h
    simp only [Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul,
      wernerIdentityErasureKernel,clampedQKernel,wernerBellTensor,Matrix.of_apply]
    change (g:ℂ)*(∏ j, (if j∈({i}:Finset ι) then (1:Local) else wernerLocalBellKernel s) (a j) (b j))=
      ((1+g:ℝ):ℂ)*(∏ j, (if j∈({i}:Finset ι) then Q else wernerLocalBellKernel s) (a j) (b j))-
        ∏ j, B j
    rw [hfact,hfact,hfull]
    have he := congrArg (fun E : Local => E (a i) (b i)) hloc
    simp only [Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul] at he
    change (g:ℂ)*(1:Local) (a i) (b i)=((1+g:ℝ):ℂ)*Q (a i) (b i)-B i at he
    linear_combination R*he
  let v (p : QutritBipartiteIndex ι) := X p.1 p.2
  have he := congrArg (fun E => wernerKernelValue E v) hK
  have hs : 0<9-3*s := by dsimp only [s]; linarith only [hg]
  have hv : wernerKernelValue (wernerBellTensor Finset.univ s) v=NPT.q s X :=
    werner_bell_tensor_value s hs X
  have hsigned : g*wernerIdentityErasureValue s X {i}=
      (1+g)*wernerClampedQValue s X {i}-wernerKernelValue (wernerBellTensor Finset.univ s) v := by
    simp only [wernerKernelValue,wernerIdentityErasureValue,wernerClampedQValue,Matrix.smul_mulVec,
      Matrix.sub_mulVec,dotProduct_sub,dotProduct_smul,Complex.sub_re,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he ⊢
    exact he
  rw [hv] at hsigned
  exact hsigned

end IdentityErasure

section IdentityErasureEndpoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Erasing every register leaves the identity on the complete
physical bipartition. -/
theorem werner_identity_erasure_kernel_univ (s : ℝ) :
    wernerIdentityErasureKernel s (Finset.univ : Finset ι)=1 := by
  ext p q
  simp only [wernerIdentityErasureKernel,Matrix.of_apply,Finset.mem_univ,ite_true]
  exact identity_register_factor p q

end IdentityErasureEndpoint

section IdentityPairBudget

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The correlated two-site frame directly controls how much signed
cost the two possible singleton identity erasures can carry together. -/
theorem werner_signed_pair_identity_budget (g : ℝ) (hg : g<8)
    (C : NPT.Op (Bool ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (hTail : NPT.EP ι 3 ((1+g)/3)) :
    let t := (1+g)/3
    let K := wernerLocalBellKernel t
    let v := wernerSignedPairValue t C
    (1-g/8)*(v 1 K+v K 1) ≤ (1+g^2/8)*v 1 1+(9/8)*NPT.q t C := by
  dsimp only
  let t := (1+g)/3
  have hden : 0<9-3*t := by dsimp only [t]; linarith only [hg]
  have hEven := (signed_pair_even_tests t hden C hC hTail).2
  have hI : (1 : Local)=Q-(-1:ℝ) • P := by simp [wernerQutritBellComplement]
  rw [← signed_pair_full t hden C,hI,show wernerLocalBellKernel t=Q-g • P from signed_local_entry g]
  simp only [left_sub_scaled,right_sub_scaled]
  nlinarith only [mul_nonneg (sq_nonneg (1+g)) hEven]

private theorem identity_pair_value_reindex (t : ℝ) (C : NPT.Op ι 3) (e : ι ≃ Bool ⊕ κ)
    (a b : Bool) :
    wernerIdentityErasureValue t C (frontPairMask e a b) =
      wernerSignedPairValue t (C.submatrix (wordReindex e) (wordReindex e))
        (if a then 1 else wernerLocalBellKernel t) (if b then 1 else wernerLocalBellKernel t) := by
  rw [signed_pair_value_entries,wernerIdentityErasureValue]
  let u := Equiv.prodCongr (wordReindex e) (wordReindex e)
  let K := wernerIdentityErasureKernel t (frontPairMask e a b)
  have hkernel (J : Local) :
      signedPairKernel (ι:=κ) t (if a then J else wernerLocalBellKernel t)
          (if b then J else wernerLocalBellKernel t) =
        (Matrix.of (fun p q : QutritBipartiteIndex ι =>
          ∏ i, (if i∈frontPairMask e a b then J else wernerLocalBellKernel t)
            (wernerSitePairAt i p) (wernerSitePairAt i q))).submatrix u u := by
    ext p q
    let f (i : ι) : ℂ := (if i∈frontPairMask e a b then J else wernerLocalBellKernel t)
      (wernerSitePairAt i (u p)) (wernerSitePairAt i (u q))
    change _=∏ i, f i
    rw [← Equiv.prod_comp e.symm f,Fintype.prod_sum_type,Fintype.prod_bool]
    cases a <;> cases b <;>
      simp [signedPairKernel,f,u,wordReindex,wernerSitePairAt,frontPairMask,mul_comm]
  have hm : signedPairKernel (ι:=κ) t (if a then 1 else wernerLocalBellKernel t)
      (if b then 1 else wernerLocalBellKernel t)=K.submatrix u u :=
    hkernel (1 : Local)
  rw [show signedPairKernel t (if a then 1 else wernerLocalBellKernel t)
    (if b then 1 else wernerLocalBellKernel t)=K.submatrix u u from hm]
  simp only [wernerKernelValue,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,
    Matrix.submatrix_apply]
  let f (p q : QutritBipartiteIndex ι) := star (C p.1 p.2)*(K p q*C q.1 q.2)
  change (∑ p, ∑ q, f p q).re=(∑ p, ∑ q, f (u p) (u q)).re
  congr 1
  exact (Fintype.sum_equiv u _ _ fun p => Equiv.sum_comp u (f (u p))).symm

/-- The two-singleton versus double-erasure budget applies to every
pair of distinct sites on the same physical test. -/
theorem werner_identity_erasure_pair_budget (g : ℝ) (hg : g<8)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hShort : ∀ k<Fintype.card ι, NPT.EP (Fin k) 3 ((1+g)/3))
    (i j : ι) (hij : i≠j) :
    let t := (1+g)/3
    let A := wernerIdentityErasureValue t C
    (1-g/8)*(A {i}+A {j}) ≤ (1+g^2/8)*A {i,j}+(9/8)*NPT.q t C := by
  dsimp only
  let μ := {k : ι // k≠i ∧ k≠j}
  let e : ι ≃ Bool ⊕ μ := chooseFrontPair i j hij
  let D := C.submatrix (wordReindex e) (wordReindex e)
  let t := (1+g)/3
  let A := wernerIdentityErasureValue t C
  let v := wernerSignedPairValue t D
  let K := wernerLocalBellKernel t
  have hden : 0<9-3*t := by dsimp only [t]; linarith only [hg]
  have hCount : Fintype.card ι=2+Fintype.card μ := by
    simpa only [Fintype.card_sum,Fintype.card_bool] using Fintype.card_congr e
  have hTail : NPT.EP μ 3 t := copy_ep_reindex t hden (Fintype.equivOfCardEq (by simp))
    (hShort (Fintype.card μ) (by omega))
  have hD : NPT.RankLE2 D := rank_two_word_reindex e C hC
  have hq : NPT.q t D=NPT.q t C := werner_q_copy_reindex e t hden C
  have hI : A {i}=v 1 K := by
    simpa [A,D,K,e,v,chooseFrontPair,frontPairMask] using identity_pair_value_reindex t C e true false
  have hJ : A {j}=v K 1 := by
    simpa [A,D,K,e,v,chooseFrontPair,frontPairMask] using identity_pair_value_reindex t C e false true
  have hIJ : A {i,j}=v 1 1 := by
    simpa [A,D,e,v,chooseFrontPair,frontPairMask,Finset.singleton_union] using
      identity_pair_value_reindex t C e true true
  change (1-g/8)*(A {i}+A {j}) ≤ (1+g^2/8)*A {i,j}+(9/8)*NPT.q t C
  rw [hI,hJ,hIJ,← hq]
  exact werner_signed_pair_identity_budget g hg D hD hTail

end IdentityPairBudget

section IdentityMatching

variable {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-- Coefficients of the identity-erasure residual on one ordered pair. -/
noncomputable def wernerIdentityPairCoeff (g : ℝ) (b : Bool × Bool) : ℝ :=
  if b.1 then if b.2 then 1+g^2/8 else -(1-g/8)
  else if b.2 then -(1-g/8) else 9/8

/-- Mixed identity-erasure difference for a whole matching, with an
independent identity-erasure mask on the unpaired sites. -/
noncomputable def wernerIdentityMatchingMoment (g : ℝ)
    (C : NPT.Op ((ρ × Bool) ⊕ ι) 3) (T : Finset ι) : ℝ :=
  ∑ c : ρ → Bool × Bool, (∏ j, wernerIdentityPairCoeff g (c j)) *
    wernerIdentityErasureValue ((1+g)/3) C (wernerPairClampMask T c)

private theorem identity_pair_local_residual (g : ℝ) (p q : WernerPairFrameIndex) :
    let K := wernerLocalBellKernel ((1+g)/3)
    (∑ b : Bool × Bool, (wernerIdentityPairCoeff g b : ℂ) *
      ((if b.1 then (1:Local) else K) p.1 q.1 *
        (if b.2 then (1:Local) else K) p.2 q.2)) =
      (((1+g)^2/8 : ℝ) : ℂ)*(wernerPairEvenKernel p q : ℂ) := by
  dsimp only
  have hI : (1 : Local)=Q+P := by simp [wernerQutritBellComplement]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,wernerIdentityPairCoeff,Bool.false_eq_true,ite_false,ite_true,
    signed_local_entry,hI,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,
    wernerPairEvenKernel,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,
    ← qutrit_bell_pair_entry,← qutrit_complement_pair_entry,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_neg]
  ring

set_option maxHeartbeats 4000000 in
private theorem identity_matching_grouped_value
    (g : ℝ) (C : NPT.Op ((ρ × Bool) ⊕ ι) 3) (T : Finset ι) :
    let D := C.submatrix pairBlockWord pairBlockWord
    wernerGroupedTensorValue (groupedPairResidual (1+g))
      (wernerIdentityErasureKernel ((1+g)/3) T) D = wernerIdentityMatchingMoment g C T := by
  dsimp only
  let t := (1+g)/3
  let e := pairBlockWord (ρ:=ρ) (ι:=ι)
  let R := groupedPairResidual (ρ:=ρ) (1+g)
  let L := wernerIdentityErasureKernel t T
  let w (c : ρ → Bool × Bool) := ∏ j, wernerIdentityPairCoeff g (c j)
  let M := ∑ c : ρ → Bool × Bool, w c • wernerIdentityErasureKernel t (wernerPairClampMask T c)
  have hVal : wernerGroupedTensorValue R L (C.submatrix e e) =
      wernerKernelValue M (fun p => C p.1 p.2) := by
    apply grouped_value_reindex
    intro p q
    let a := (e (p.1.1,p.2.1),e (p.1.2,p.2.2))
    let b := (e (q.1.1,q.2.1),e (q.1.2,q.2.2))
    change M a b=R p.1 q.1*L p.2 q.2
    have hprod :
        (∏ j, (((1+g)^2/8 : ℝ) : ℂ)*(wernerPairEvenKernel
          (groupedPairReadout j p.1) (groupedPairReadout j q.1) : ℂ)) =
        ∑ c : ρ → Bool × Bool, ∏ j,
          (wernerIdentityPairCoeff g (c j) : ℂ) *
            ((if (c j).1 then (1:Local) else wernerLocalBellKernel t)
              (groupedPairReadout j p.1).1 (groupedPairReadout j q.1).1 *
             (if (c j).2 then (1:Local) else wernerLocalBellKernel t)
              (groupedPairReadout j p.1).2 (groupedPairReadout j q.1).2) := by
      simp_rw [← identity_pair_local_residual g]
      exact Fintype.prod_sum _
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,wernerIdentityErasureKernel,
      Matrix.of_apply,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool,
      pair_clamp_mask_inl,pair_clamp_mask_inr,a,b,e,pair_block_word_inl,pair_block_word_inr,
      wernerSitePairAt,R,groupedPairResidual,L]
    rw [hprod,Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [pairClampChoice,Bool.false_eq_true,ite_false,ite_true,
      groupedPairReadout,w,Complex.ofReal_prod,Finset.prod_mul_distrib,mul_comm,mul_left_comm]
  rw [hVal,show M = _ from rfl,clamp_kernel_value_weighted_sum]
  rfl

private theorem identity_kernel_value_frob (X : NPT.Op ι 3) :
    wernerKernelValue (1 : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ)
      (fun p => X p.1 p.2)=NPT.frobSq X := by
  simp only [wernerKernelValue,Matrix.one_mulVec,dotProduct,Pi.star_apply,Complex.re_sum,
    Fintype.sum_prod_type,NPT.frobSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : star (X i j)*X i j=(Complex.normSq (X i j):ℂ) := by
    simpa only [Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z:=X i j)).symm
  rw [he,Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
/-- Every correlated-frame branch remains rank two. A uniform
Frobenius floor on the shorter signed branches transfers to the
whole matching, with an identity on the retained register. -/
private theorem werner_identity_matching_transport (g b : ℝ)
    (C : NPT.Op ((ρ × Bool) ⊕ ι) 3) (hC : NPT.RankLE2 C) (T : Finset ι)
    (hTail : ∀ Y : NPT.Op ι 3, NPT.RankLE2 Y →
      b*NPT.frobSq Y≤wernerIdentityErasureValue ((1+g)/3) Y T) :
    let e := pairBlockWord (ρ:=ρ) (ι:=ι)
    b*wernerGroupedTensorValue (groupedPairResidual (ρ:=ρ) (1+g))
      (1 : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ)
      (C.submatrix e e) ≤ wernerIdentityMatchingMoment g C T := by
  dsimp only
  let t := (1+g)/3
  let e := pairBlockWord (ρ:=ρ) (ι:=ι)
  let D := C.submatrix e e
  let R := groupedPairResidual (ρ:=ρ) (1+g)
  let L := wernerIdentityErasureKernel t T
  let v := groupedPairWeight (ρ:=ρ) (1+g)
  let E (l : ρ → WernerPairEvenFrameLabel) : NPT.Op ι 3 :=
    wernerGroupedProductContraction (groupedPairLeft l) (groupedPairRight l) D
  have hD : ∃ A B : Matrix (NPT.Idx (ρ × Bool) 3 × NPT.Idx ι 3) (Fin 2) ℂ, D=A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix e id,B.submatrix e id,rfl⟩
  have hE (l : ρ → WernerPairEvenFrameLabel) : NPT.RankLE2 (E l) := by
    obtain ⟨A,B,h⟩ := hD
    dsimp only [E]
    rw [h]
    exact werner_grouped_product_contraction_rank_two _ _ _ _
  have hFrame (K : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ) :
      wernerGroupedTensorValue R K D =
        ∑ l, v l*wernerKernelValue K (fun p => E l p.1 p.2) :=
    werner_grouped_tensor_product_frame R K v groupedPairLeft groupedPairRight
      (grouped_pair_residual_frame (1+g)) D
  have hRef : wernerGroupedTensorValue R 1 D=∑ l, v l*NPT.frobSq (E l) := by
    rw [hFrame (1 : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ)]
    exact Finset.sum_congr rfl fun l _ => congrArg (fun x => v l*x) (identity_kernel_value_frob (E l))
  have hEval : wernerGroupedTensorValue R L D=∑ l, v l*wernerIdentityErasureValue t (E l) T :=
    hFrame L
  change b*wernerGroupedTensorValue R 1 D ≤ wernerIdentityMatchingMoment g C T
  calc
    b*wernerGroupedTensorValue R 1 D = ∑ l, v l*(b*NPT.frobSq (E l)) := by
      rw [hRef,Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_comm b _ _
    _ ≤ ∑ l, v l*wernerIdentityErasureValue t (E l) T :=
      Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hTail (E l) (hE l)) (groupedPairWeight_nonneg (1+g) l)
    _ = wernerIdentityMatchingMoment g C T :=
      hEval.symm.trans (identity_matching_grouped_value g C T)

/-- Full mixed identity-erasure inequalities hold on every disjoint
matching with a physical shorter-copy hypothesis. -/
theorem werner_identity_matching_nonneg (g : ℝ) (hg : g<8)
    (C : NPT.Op ((ρ × Bool) ⊕ ι) 3) (hC : NPT.RankLE2 C) (T : Finset ι)
    (hTail : NPT.EP {i : ι // i∉T} 3 ((1+g)/3)) :
    0≤wernerIdentityMatchingMoment g C T := by
  have h := werner_identity_matching_transport g 0 C hC T (fun Y hY => by
    rw [zero_mul]
    exact werner_identity_erasure_value_nonneg _ (by linarith only [hg]) Y hY T hTail)
  simpa only [zero_mul] using h

set_option maxHeartbeats 4000000 in
private theorem identity_matching_reference_floor (g : ℝ)
    (C : NPT.Op ((ρ × Bool) ⊕ ι) 3) :
    (((1+g)^2/8)^Fintype.card ρ)*NPT.q (1/3) C ≤
      wernerGroupedTensorValue (groupedPairResidual (1+g)) 1
        (C.submatrix pairBlockWord pairBlockWord) := by
  classical
  let r : ℝ := ((1+g)^2/8)^Fintype.card ρ
  let e := pairBlockWord (ρ:=ρ) (ι:=ι)
  let R := groupedPairResidual (ρ:=ρ) (1+g)
  let W (f : ρ → Bool) : ℝ := ∏ j, if f j then 8 else 1
  let H (c : (ρ → Bool) × (ι → Bool)) : Finset ((ρ × Bool) ⊕ ι) :=
    Finset.univ.filter fun i => match i with
      | .inl (j,_) => c.1 j=true
      | .inr i => c.2 i=true
  let M := ∑ c : (ρ → Bool) × (ι → Bool), (r*W c.1) • wernerQutritSectorKernel (H c)
  have hR (a b : WernerPairFrameIndex) : (wernerPairEvenKernel a b : ℂ) =
      (∑ s : Bool, (if s then (8:ℂ) else 1) *
        ((if s then P else Q) a.1 b.1*(if s then P else Q) a.2 b.2)) := by
    simp only [wernerPairEvenKernel,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
      Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,← qutrit_bell_pair_entry,
      ← qutrit_complement_pair_entry,one_mul]
    ring
  have hId (a b : FixedWernerPair) : (1 : Local) a b =
      ∑ s : Bool, (if s then P else Q) a b := by
    simp [wernerQutritBellComplement]
  have hvalue : wernerGroupedTensorValue R 1 (C.submatrix e e)=
      wernerKernelValue M (fun p => C p.1 p.2) := by
    apply grouped_value_reindex
    intro p q
    let a := (e (p.1.1,p.2.1),e (p.1.2,p.2.2))
    let b := (e (q.1.1,q.2.1),e (q.1.2,q.2.2))
    let F (j : ρ) (s : Bool) : ℂ :=
      (if s then P else Q) (groupedPairReadout j p.1).1 (groupedPairReadout j q.1).1 *
      (if s then P else Q) (groupedPairReadout j p.1).2 (groupedPairReadout j q.1).2
    let G (i : ι) (s : Bool) : ℂ :=
      (if s then P else Q) (wernerSitePairAt i p.2) (wernerSitePairAt i q.2)
    have hR' : R p.1 q.1=(r:ℂ)*∑ f : ρ → Bool, (W f:ℂ)*∏ j, F j (f j) := by
      unfold R groupedPairResidual
      simp only [Matrix.of_apply, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        ← Complex.ofReal_pow,hR]
      change (r:ℂ)*(∏ j, ∑ s : Bool, (if s then (8:ℂ) else 1)*F j s)=_
      rw [Fintype.prod_sum]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      simp only [W,Complex.ofReal_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> norm_num
    have hI' : (1 : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ) p.2 q.2 =
        ∑ z : ι → Bool, ∏ i, G i (z i) := by
      rw [← identity_register_factor p.2 q.2]
      simp_rw [hId]
      exact Fintype.prod_sum _
    have hS (c : (ρ → Bool) × (ι → Bool)) :
        wernerQutritSectorKernel (H c) a b=(∏ j, F j (c.1 j))*∏ i, G i (c.2 i) := by
      simp only [wernerQutritSectorKernel,Matrix.of_apply,Fintype.prod_sum_type,
        Fintype.prod_prod_type,Fintype.prod_bool,H,Finset.mem_filter,Finset.mem_univ,true_and,
        a,b,e,wernerSitePairAt,pair_block_word_inl,pair_block_word_inr,F,G,groupedPairReadout,mul_comm]
      apply congrArg₂ (fun x y : ℂ => x*y)
      · refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : c.2 i=true <;> simp [hi]
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : c.1 j=true <;> simp [hj]
    change M a b=R p.1 q.1*(1 : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ) p.2 q.2
    rw [hR',hI']
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul,hS,
      Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have hQ : wernerQutritSectorMass C ∅=NPT.q (1/3) C := by
    have h : wernerLocalBellKernel (1/3)=Q := by simpa using signed_local_entry 0
    have hK : wernerQutritSectorKernel (∅ : Finset ((ρ × Bool) ⊕ ι)) =
        wernerBellTensor Finset.univ (1/3) := by
      ext p q
      simp only [wernerQutritSectorKernel,wernerBellTensor,Matrix.of_apply,
        Finset.notMem_empty,ite_false,h]
    rw [wernerQutritSectorMass,hK]
    exact werner_bell_tensor_value (1/3) (by norm_num) C
  have hWeighted : wernerKernelValue M (fun p => C p.1 p.2) =
      ∑ c : (ρ → Bool) × (ι → Bool), (r*W c.1)*wernerQutritSectorMass C (H c) :=
    clamp_kernel_value_weighted_sum (fun c => wernerQutritSectorKernel (H c))
      (fun c => r*W c.1) (fun p => C p.1 p.2)
  rw [hvalue,hWeighted,← hQ]
  let c : (ρ → Bool) × (ι → Bool) := (fun _ => false,fun _ => false)
  have hzero : H c=∅ := by ext i; cases i <;> simp [H,c]
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset ((ρ → Bool) × (ι → Bool))))
    (f := fun z => (r*W z.1)*wernerQutritSectorMass C (H z))
    (fun z _ => mul_nonneg (mul_nonneg
      (by dsimp only [r]; positivity) (Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num))
      (werner_qutrit_sector_mass_nonneg C (H z))) (Finset.mem_univ c)
  have hW : W c.1=1 := by simp [W,c]
  rw [hW,mul_one,hzero] at hsingle
  exact hsingle

/-- The matching residual preserves an explicit multiple of the full
PPT-boundary value whenever its genuinely shorter branches have a
Frobenius floor. -/
theorem werner_identity_matching_boundary_margin (g b : ℝ) (hb : 0≤b)
    (C : NPT.Op ((ρ × Bool) ⊕ ι) 3) (hC : NPT.RankLE2 C) (T : Finset ι)
    (hTail : ∀ Y : NPT.Op ι 3, NPT.RankLE2 Y →
      b*NPT.frobSq Y≤wernerIdentityErasureValue ((1+g)/3) Y T) :
    b*(((1+g)^2/8)^Fintype.card ρ)*NPT.q (1/3) C≤wernerIdentityMatchingMoment g C T := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (identity_matching_reference_floor g C) hb).trans
    (werner_identity_matching_transport g b C hC T hTail)

end IdentityMatching

section IdentityMatchingScalar

noncomputable def wernerIdentityPairDifference (g : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (9/8)*f k-2*(1-g/8)*f (k+1)+(1+g^2/8)*f (k+2)

private theorem iterate_identity_pair_linear (g : ℝ) (m k : ℕ) :
    (wernerIdentityPairDifference g)^[m] (fun j => (1+g)*(j:ℝ)) k =
      (((1+g)^2/8)^m)*((1+g)*(k:ℝ)+2*(m:ℝ)*g) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',wernerIdentityPairDifference,ih,ih,ih,pow_succ]
    push_cast
    ring

/-- An abstract nonnegative spectrum supported on zero and one Bell
hit. The all-Q mass is `N*g` and each singleton has unit weight.
The coefficients of a positive probe on the erased sites enter
through the corresponding exact hit sets. -/
noncomputable def wernerOneHitProbeValue {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g x : ℝ) (S : Finset κ) (v : Finset κ → ℝ) : ℝ :=
  (Fintype.card κ:ℝ)*g*v ∅ + ∑ i, if i∈S then v {i} else -x*v ∅

theorem werner_one_hit_probe_formula {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g x : ℝ) (S : Finset κ) (v : Finset κ → ℝ) :
    wernerOneHitProbeValue g x S v =
      ((Fintype.card κ:ℝ)*(g-x)+x*S.card)*v ∅+∑ i ∈ S, v {i} := by
  classical
  let f (i : κ) := v {i}+x*v ∅
  have h (i : κ) : (if i∈S then v {i} else -x*v ∅)=(if i∈S then f i else 0)-x*v ∅ := by
    by_cases hi : i∈S <;> simp [hi,f]
  have hS : (Finset.univ : Finset κ).filter (fun i => i∈S)=S := by ext i; simp
  simp only [wernerOneHitProbeValue,h,Finset.sum_sub_distrib,← Finset.sum_filter,hS,f,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

private theorem scalar_matching_floor_factor (d : ℝ) (hd : 0≤d) (hd' : d≤1/2)
    (m : ℕ) (hm : 0<m) (k : ℕ) : d^k*((2:ℝ)*m+k)≤2*m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm' : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    have hk' : 0≤(k:ℝ) := Nat.cast_nonneg k
    have hStep : d*(2*(m:ℝ)+k+1)≤2*(m:ℝ)+k :=
      (mul_le_mul_of_nonneg_right hd' (by linarith only [hm',hk'])).trans
        (by linarith only [hm',hk'])
    calc
      _ = d^k*(d*(2*(m:ℝ)+k+1)) := by push_cast; rw [pow_succ]; ring
      _ ≤ d^k*(2*(m:ℝ)+k) := mul_le_mul_of_nonneg_left hStep (pow_nonneg hd _)
      _ ≤ _ := ih

/-- Strict matching margins and positivity against all nonnegative
proper-deletion probes still admit a negative endpoint in the scalar
spectral relaxation. The model supplies no width-two factorization. -/
theorem werner_one_hit_strict_matching_obstruction (n : ℕ) (hn : 0<n)
    (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    ∃ g : ℝ, 0<g ∧ g<a ∧
      wernerOneHitProbeValue g g (∅ : Finset (Fin n)) (fun _ => 1)=0 ∧
      wernerOneHitProbeValue g a (∅ : Finset (Fin n)) (fun _ => 1)<0 ∧
      (∀ (S : Finset (Fin n)) (v : Finset (Fin n) → ℝ),
        S.Nonempty → (∀ H, 0≤v H) → 0≤wernerOneHitProbeValue g a S v) ∧
      ∀ m k : ℕ, 0<m → 2*m+k=n →
        let d := (a-g)/(1+a)
        let r := (1+g)^2/8
        let F := fun j : ℕ => (1+g)*(j:ℝ)
        d^k*r^m*((n:ℝ)*g)≤(wernerIdentityPairDifference g)^[m] F 0 ∧
          0<(wernerIdentityPairDifference g)^[m] F 0 := by
  let u := a/(2*(n:ℝ))
  let g := a-u
  have hn' : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := by linarith only [hn']
  have hu : 0<u := div_pos ha (by positivity)
  have hu' : u≤a/2 := (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).mpr
    (by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hn')])
  have hg : 0<g := by dsimp only [g]; linarith only [ha,hu']
  have hGA : g<a := by dsimp only [g]; linarith only [hu]
  have hN : (n:ℝ)*(g-a)=-a/2 := by
    dsimp only [g,u]
    field_simp [hn₀.ne']
    ring
  refine ⟨g,hg,hGA,?_,?_,?_,?_⟩
  · rw [werner_one_hit_probe_formula]
    simp
  · rw [werner_one_hit_probe_formula]
    simpa only [Fintype.card_fin,hN,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero,
      mul_one,Finset.sum_empty] using (show -a/2<0 by linarith only [ha])
  · intro S v hS hv
    have hCard : (1:ℝ)≤(S.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr hS)
    rw [werner_one_hit_probe_formula,Fintype.card_fin,hN]
    have hcoef : 0≤-a/2+a*(S.card:ℝ) := by
      nlinarith only [ha,mul_nonneg ha.le (sub_nonneg.mpr hCard)]
    exact add_nonneg (mul_nonneg hcoef (hv ∅)) (Finset.sum_nonneg fun i _ => hv {i})
  · intro m k hm hCard
    dsimp only
    let r := (1+g)^2/8
    let d := (a-g)/(1+a)
    have hr : 0<r := div_pos (pow_pos (by linarith only [hg]) _) (by norm_num)
    have hd : 0≤d := div_nonneg (sub_nonneg.mpr hGA.le) (by linarith only [ha])
    have hd' : d≤1/2 := (div_le_iff₀ (show 0<1+a by linarith only [ha])).mpr
      (by linarith only [ha',hg])
    have hCard' : (2:ℝ)*m+k=n := by exact_mod_cast hCard
    have hm' : 0<(m:ℝ) := by exact_mod_cast hm
    rw [iterate_identity_pair_linear]
    simp only [Nat.cast_zero,mul_zero,zero_add]
    refine ⟨?_,mul_pos (pow_pos hr _) (by positivity)⟩
    change d^k*r^m*((n:ℝ)*g)≤r^m*(2*(m:ℝ)*g)
    calc
      _ = (d^k*(2*(m:ℝ)+k))*(r^m*g) := by rw [hCard']; ring
      _ ≤ (2*(m:ℝ))*(r^m*g) :=
        mul_le_mul_of_nonneg_right (scalar_matching_floor_factor d hd hd' m hm k)
          (mul_nonneg (pow_nonneg hr.le _) hg.le)
      _ = _ := by ring

end IdentityMatchingScalar

end WernerNPT
