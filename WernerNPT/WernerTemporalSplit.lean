import WernerNPT.WernerMpsRectangularCut
import WernerNPT.WernerRelativeErasure
import Mathlib.Analysis.Matrix.Order

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace WernerNPT

variable {ι κ α β γ δ : Type*}

/-- The physical boundary families meet one of the two-column span tests. -/
abbrev WernerTemporalCutCondition
    (U : α → NPT.Idx ι 3 → ℂ) (V : β → NPT.Idx ι 3 → ℂ)
    (W : γ → NPT.Idx ι 3 → ℂ) (X : δ → NPT.Idx ι 3 → ℂ) : Prop :=
  ((wernerCutSingleWord U ∨ wernerCutSingleWord V) ∧
    (wernerCutSingleWord W ∨ wernerCutSingleWord X)) ∨
    wernerCutSharedWords U W ∨ wernerCutSharedWords V X

/-- Group the coordinates of a word by its two copy sets. -/
def wernerTemporalRestrict (a : NPT.Idx (ι ⊕ κ) 3) :
    NPT.Idx ι 3 × NPT.Idx κ 3 :=
  (fun i => a (.inl i), fun j => a (.inr j))

private def wernerTemporalPairEquiv :
    QutritBipartiteIndex (ι ⊕ κ) ≃ QutritBipartiteIndex ι × QutritBipartiteIndex κ where
  toFun a := (((wernerTemporalRestrict a.1).1, (wernerTemporalRestrict a.2).1),
               ((wernerTemporalRestrict a.1).2, (wernerTemporalRestrict a.2).2))
  invFun a := (Sum.elim a.1.1 a.2.1, Sum.elim a.1.2 a.2.2)
  left_inv a := by
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  right_inv a := by
    rcases a with ⟨⟨u, v⟩, ⟨w, x⟩⟩
    rfl

/-- A pair of dyads on two copy sets in global register order. -/
def wernerTemporalDyads
    (u v w x : NPT.Idx ι 3 × NPT.Idx κ 3 → ℂ) : NPT.Op (ι ⊕ κ) 3 :=
  Matrix.of fun a b =>
    u (wernerTemporalRestrict a) * v (wernerTemporalRestrict b) +
      w (wernerTemporalRestrict a) * x (wernerTemporalRestrict b)

/-- A factorization across the two copy sets, with the temporal index summed. -/
noncomputable def wernerTemporalGlue [Fintype α]
    (U : α → NPT.Idx ι 3 → ℂ) (V : α → NPT.Idx κ 3 → ℂ) :
    NPT.Idx ι 3 × NPT.Idx κ 3 → ℂ :=
  fun a => ∑ i, U i a.1 * V i a.2

private theorem werner_temporal_congruence_reindex
    {c p q : Type*} [Fintype p] [Fintype q] (e : p ≃ q)
    (K : Matrix q q ℂ) (P : Matrix q c ℂ) :
    (P.submatrix e id)ᴴ * K.submatrix e e * P.submatrix e id = Pᴴ * K * P := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private noncomputable def wernerTemporalKernel (ι : Type*) [Fintype ι] (t : ℝ) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  (tensorWernerPartialTranspose (tensorQutritWerner t)).map ((↑) : ℝ → ℂ)

private theorem werner_temporal_kernel_split (t : ℝ) :
    wernerTemporalKernel (ι ⊕ κ) t =
      (wernerTemporalKernel ι t ⊗ₖ wernerTemporalKernel κ t).submatrix
        wernerTemporalPairEquiv wernerTemporalPairEquiv := by
  ext a b
  simp [wernerTemporalKernel, tensorWernerPartialTranspose, tensorQutritWerner,
    wernerTemporalPairEquiv, wernerTemporalRestrict, Fintype.prod_sum_type]

private theorem werner_temporal_kernel_hermitian (t : ℝ) :
    (wernerTemporalKernel ι t).IsHermitian := by
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im, neg_zero]
  ext a b
  simp only [wernerTemporalKernel, Matrix.conjTranspose_apply, Matrix.map_apply,
    hreal, tensorWernerPartialTranspose, tensorQutritWerner, Matrix.of_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrFun (congrFun (qutrit_werner_symmetric t) (a.1 i,b.2 i)) (b.1 i,a.2 i)

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- A physical rank-two premise gives a positive semidefinite
compression to the joint boundary coordinates of either span test. -/
private theorem werner_temporal_cut_psd (t : ℝ) (ht : 0 < 9-3*t) (hEP : NPT.EP ι 3 t)
    (U : α → NPT.Idx ι 3 → ℂ) (V : β → NPT.Idx ι 3 → ℂ)
    (W : γ → NPT.Idx ι 3 → ℂ) (X : δ → NPT.Idx ι 3 → ℂ)
    (h : WernerTemporalCutCondition U V W X) :
    let P := wernerCutJointColumns U V W X
    (Pᴴ * wernerTemporalKernel ι t * P).PosSemidef := by
  dsimp
  let P := wernerCutJointColumns U V W X
  have hH : (Pᴴ * wernerTemporalKernel ι t * P).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul _ (werner_temporal_kernel_hermitian t)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro z
  apply Complex.nonneg_iff.mpr
  refine ⟨werner_cut_joint_choi_nonneg t ht hEP U V W X h z, ?_⟩
  have him := congrArg Complex.im (hH.star_dotProduct_mulVec_comm z z)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith only [him]

private noncomputable def wernerTemporalMatchingLabels (J : Type*) : J × J → ℂ := by
  classical
  exact fun p => if p.2 = p.1 then 1 else 0

private theorem werner_temporal_glue_columns
    (U : α → NPT.Idx ι 3 → ℂ) (V : β → NPT.Idx ι 3 → ℂ)
    (W : γ → NPT.Idx ι 3 → ℂ) (X : δ → NPT.Idx ι 3 → ℂ)
    (U' : α → NPT.Idx κ 3 → ℂ) (V' : β → NPT.Idx κ 3 → ℂ)
    (W' : γ → NPT.Idx κ 3 → ℂ) (X' : δ → NPT.Idx κ 3 → ℂ) :
    (wernerCutJointColumns U V W X ⊗ₖ wernerCutJointColumns U' V' W' X').submatrix
        wernerTemporalPairEquiv id *ᵥ wernerTemporalMatchingLabels _ =
      fun a => wernerTemporalDyads (wernerTemporalGlue U U') (wernerTemporalGlue V V')
        (wernerTemporalGlue W W') (wernerTemporalGlue X X') a.1 a.2 := by
  classical
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    Matrix.kroneckerMap_apply, wernerTemporalMatchingLabels, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, wernerCutJointColumns, Matrix.of_apply,
    wernerTemporalPairEquiv, Equiv.coe_fn_mk, wernerTemporalDyads, wernerTemporalGlue,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  all_goals
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The local rank-two premises tensorize on the two span-certified
word spaces, even when the global contraction is entangled across the cut. -/
theorem werner_temporal_split_q_nonneg
    (t : ℝ) (ht : 0 < 9-3*t) (hι : NPT.EP ι 3 t) (hκ : NPT.EP κ 3 t)
    (U : α → NPT.Idx ι 3 → ℂ) (V : β → NPT.Idx ι 3 → ℂ)
    (W : γ → NPT.Idx ι 3 → ℂ) (X : δ → NPT.Idx ι 3 → ℂ)
    (U' : α → NPT.Idx κ 3 → ℂ) (V' : β → NPT.Idx κ 3 → ℂ)
    (W' : γ → NPT.Idx κ 3 → ℂ) (X' : δ → NPT.Idx κ 3 → ℂ)
    (h : WernerTemporalCutCondition U V W X) (h' : WernerTemporalCutCondition U' V' W' X') :
    0 ≤ NPT.q t (wernerTemporalDyads (wernerTemporalGlue U U') (wernerTemporalGlue V V')
      (wernerTemporalGlue W W') (wernerTemporalGlue X X')) := by
  let P := wernerCutJointColumns U V W X
  let Q := wernerCutJointColumns U' V' W' X'
  let R := (P ⊗ₖ Q).submatrix wernerTemporalPairEquiv id
  have hPSD : (Rᴴ * wernerTemporalKernel (ι ⊕ κ) t * R).PosSemidef := by
    dsimp only [R]
    rw [werner_temporal_kernel_split, werner_temporal_congruence_reindex,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    exact (werner_temporal_cut_psd t ht hι U V W X h).kronecker
      (werner_temporal_cut_psd t ht hκ U' V' W' X' h')
  have hq := (Complex.nonneg_iff.mp
    (hPSD.dotProduct_mulVec_nonneg (wernerTemporalMatchingLabels _))).1
  dsimp only [wernerTemporalKernel, R, P, Q] at hq
  rw [werner_cut_congruence_expectation, werner_temporal_glue_columns,
    tensor_werner_expectation_eq_q] at hq
  simpa using (le_div_iff₀ (pow_pos ht _)).mp hq


/-- Any physical rank-two matrix admits a dyad decomposition in block order. -/
theorem werner_temporal_rank_two_eq_dyads
    (C : NPT.Op (ι ⊕ κ) 3) (hC : NPT.RankLE2 C) :
    ∃ u v w x, C = wernerTemporalDyads u v w x := by
  obtain ⟨A,B,h⟩ := (vectorized_two_product_terms_iff C).mpr hC
  let lift (p : NPT.Idx ι 3 × NPT.Idx κ 3) : NPT.Idx (ι ⊕ κ) 3 := Sum.elim p.1 p.2
  have hlift (a : NPT.Idx (ι ⊕ κ) 3) : lift (wernerTemporalRestrict a) = a := by
    funext i
    cases i <;> rfl
  refine ⟨fun a => A (lift a) 0, fun b => B (lift b) 0,
    fun a => A (lift a) 1, fun b => B (lift b) 1, ?_⟩
  ext a b
  simpa only [wernerTemporalDyads, Matrix.of_apply, hlift, Fin.sum_univ_two] using h a b

/-- An individual Alice or Bob factor is a product across the copy split. -/
def WernerTemporalProduct (u : NPT.Idx ι 3 × NPT.Idx κ 3 → ℂ) : Prop :=
  ∃ (f : NPT.Idx ι 3 → ℂ) (g : NPT.Idx κ 3 → ℂ), ∀ a b, u (a,b) = f a * g b

private theorem werner_temporal_expansion
    (u : NPT.Idx ι 3 × NPT.Idx κ 3 → ℂ) :
    ∃ U : Option (NPT.Idx ι 3) → NPT.Idx ι 3 → ℂ,
      ∃ U' : Option (NPT.Idx ι 3) → NPT.Idx κ 3 → ℂ,
        wernerTemporalGlue U U' = u ∧
        (WernerTemporalProduct u → wernerCutSingleWord U ∧ wernerCutSingleWord U') := by
  classical
  by_cases hu : WernerTemporalProduct u
  · obtain ⟨f,g,hfg⟩ := hu
    let c : Option (NPT.Idx ι 3) → ℂ := fun
      | none => 1
      | some _ => 0
    refine ⟨fun i a => c i * f a, fun i b => c i * g b, ?_,
      fun _ => ⟨⟨f,c,fun _ _ => rfl⟩, ⟨g,c,fun _ _ => rfl⟩⟩⟩
    funext a
    rcases a with ⟨a,b⟩
    simp [wernerTemporalGlue, Fintype.sum_option, c, hfg]
  · let U : Option (NPT.Idx ι 3) → NPT.Idx ι 3 → ℂ := fun
      | none => 0
      | some j => fun a => if a = j then 1 else 0
    let U' : Option (NPT.Idx ι 3) → NPT.Idx κ 3 → ℂ := fun
      | none => 0
      | some j => fun b => u (j,b)
    refine ⟨U,U',?_,fun h => (hu h).elim⟩
    funext p
    simp [wernerTemporalGlue, Fintype.sum_option, U, U', ite_mul]

/-- Each dyad may choose its own product factor across a shared copy split. -/
theorem werner_temporal_product_dyads_nonneg
    (t : ℝ) (ht : 0 < 9-3*t) (hι : NPT.EP ι 3 t) (hκ : NPT.EP κ 3 t)
    (u v w x : NPT.Idx ι 3 × NPT.Idx κ 3 → ℂ)
    (h₁ : WernerTemporalProduct u ∨ WernerTemporalProduct v)
    (h₂ : WernerTemporalProduct w ∨ WernerTemporalProduct x) :
    0 ≤ NPT.q t (wernerTemporalDyads u v w x) := by
  obtain ⟨U,U',eu,hu⟩ := werner_temporal_expansion u
  obtain ⟨V,V',ev,hv⟩ := werner_temporal_expansion v
  obtain ⟨W,W',ew,hw⟩ := werner_temporal_expansion w
  obtain ⟨X,X',ex,hx⟩ := werner_temporal_expansion x
  have h : WernerTemporalCutCondition U V W X :=
    Or.inl ⟨h₁.imp (fun a => (hu a).1) (fun a => (hv a).1),
      h₂.imp (fun a => (hw a).1) (fun a => (hx a).1)⟩
  have h' : WernerTemporalCutCondition U' V' W' X' :=
    Or.inl ⟨h₁.imp (fun a => (hu a).2) (fun a => (hv a).2),
      h₂.imp (fun a => (hw a).2) (fun a => (hx a).2)⟩
  simpa only [eu,ev,ew,ex] using
    werner_temporal_split_q_nonneg t ht hι hκ U V W X U' V' W' X' h h'

/-- A first negative witness needs two nonproduct factors in some dyad. -/
theorem werner_temporal_negative_requires_two_entangled
    (t : ℝ) (ht : 0 < 9-3*t) (hι : NPT.EP ι 3 t) (hκ : NPT.EP κ 3 t)
    (u v w x : NPT.Idx ι 3 × NPT.Idx κ 3 → ℂ)
    (hn : NPT.q t (wernerTemporalDyads u v w x) < 0) :
    (¬ WernerTemporalProduct u ∧ ¬ WernerTemporalProduct v) ∨
      (¬ WernerTemporalProduct w ∧ ¬ WernerTemporalProduct x) := by
  classical
  by_cases h₁ : WernerTemporalProduct u ∨ WernerTemporalProduct v
  · exact Or.inr (not_or.mp fun h₂ =>
      (not_lt_of_ge (werner_temporal_product_dyads_nonneg t ht hι hκ u v w x h₁ h₂)) hn)
  · exact Or.inl (not_or.mp h₁)


section SiteTrace

/-- Insert one qutrit register before the other copies. -/
def wernerSiteInsert (i : Fin 3) (a : NPT.Idx ι 3) : NPT.Idx (Unit ⊕ ι) 3 :=
  Sum.elim (fun _ => i) a

private def wernerSiteEquiv :
    QutritBipartiteIndex (Unit ⊕ ι) ≃ FixedWernerPair × QutritBipartiteIndex ι where
  toFun a := ((a.1 (.inl ()),a.2 (.inl ())), (fun i => a.1 (.inr i), fun i => a.2 (.inr i)))
  invFun a := (wernerSiteInsert a.1.1 a.2.1, wernerSiteInsert a.1.2 a.2.2)
  left_inv a := by
    apply Prod.ext <;> funext i <;> obtain ⟨⟨⟩ | i⟩ := i <;> rfl
  right_inv a := rfl

private def wernerSiteColumns (C : NPT.Op (Unit ⊕ ι) 3) :
    Matrix (QutritBipartiteIndex ι) FixedWernerPair ℂ :=
  Matrix.of fun a p => C (wernerSiteInsert p.1 a.1) (wernerSiteInsert p.2 a.2)

private def wernerSiteTraceLabel (s : Fin 3 → ℂ) : FixedWernerPair → ℂ :=
  fun p => if p.1 = p.2 then s p.1 else 0

/-- A weighted sum of the diagonal blocks at one site. -/
noncomputable def wernerSiteWeightedTrace
    (s : Fin 3 → ℂ) (C : NPT.Op (Unit ⊕ ι) 3) : NPT.Op ι 3 :=
  Matrix.of fun a b => (wernerSiteColumns C *ᵥ wernerSiteTraceLabel s) (a,b)

private def wernerSiteOuter {j : Type*} (z : j → ℂ) : Matrix j j ℂ :=
  Matrix.of fun p q => star (z p) * z q

private noncomputable def wernerMatched {j : Type*} [Fintype j] (J : Matrix j j ℂ) :
    Matrix j j ℂ →ₗ[ℂ] ℂ where
  toFun H := ∑ p, ∑ q, H p q * J p q
  map_add' H L := by
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c H := by
    simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem werner_matched_outer {j : Type*} [Fintype j]
    (J : Matrix j j ℂ) (z : j → ℂ) :
    wernerMatched J (wernerSiteOuter z) = star z ⬝ᵥ (J *ᵥ z) := by
  simp only [wernerMatched, LinearMap.coe_mk, AddHom.coe_mk, wernerSiteOuter, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private theorem werner_matched_kronecker {j : Type*} [Fintype j] (H J : Matrix j j ℂ) :
    star (wernerTemporalMatchingLabels j) ⬝ᵥ
      ((H ⊗ₖ J) *ᵥ wernerTemporalMatchingLabels j) = wernerMatched J H := by
  classical
  simp [wernerMatched, wernerTemporalMatchingLabels, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, mul_ite, ite_mul]

private noncomputable def wernerSiteKernel (t : ℝ) : Matrix FixedWernerPair FixedWernerPair ℂ :=
  1 - (t : ℂ) • wernerSiteOuter (wernerSiteTraceLabel fun _ => 1)

private theorem werner_site_normalized_entry (t : ℝ) (p q : FixedWernerPair) :
    ((qutritWernerPartialTranspose (qutritWernerState t) p q : ℝ) : ℂ) =
      ((((9-3*t)⁻¹ : ℝ) : ℂ) • wernerSiteKernel t) p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  have hδ : ((a,d) = (c,b)) ↔ ((a,b) = (c,d)) := by
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
  have hdc : d = c ↔ c = d := eq_comm
  have hcast (r : Prop) [Decidable r] :
      Complex.ofReal (if r then 1 else 0) = (if r then 1 else 0) := by
    by_cases h : r <;> simp [h]
  have hm :
      (if a = b ∧ c = d then (1 : ℂ) else 0) =
        star (if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) := by
    by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [hab,hcd]
  change (((((if (a,d) = (c,b) then 1 else 0) -
      t * (if a = b ∧ d = c then 1 else 0)) / (9-3*t)) : ℝ) : ℂ) =
    (((9-3*t)⁻¹ : ℝ) : ℂ) *
      ((if (a,b) = (c,d) then 1 else 0) -
        (t : ℂ) * (star (if a = b then 1 else 0) * (if c = d then 1 else 0)))
  simp only [hδ, hdc, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_sub, hcast, hm]
  ring


omit [DecidableEq ι] in
private theorem werner_site_kernel_split (t : ℝ) :
    wernerTemporalKernel (Unit ⊕ ι) t =
      (((((9-3*t)⁻¹ : ℝ) : ℂ) • wernerSiteKernel t) ⊗ₖ wernerTemporalKernel ι t).submatrix
        wernerSiteEquiv wernerSiteEquiv := by
  ext a b
  let p : FixedWernerPair := (a.1 (.inl ()), a.2 (.inl ()))
  let q : FixedWernerPair := (b.1 (.inl ()), b.2 (.inl ()))
  simp only [wernerTemporalKernel, Matrix.map_apply, tensorWernerPartialTranspose,
    tensorQutritWerner, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.prod_sum_type, Fintype.prod_unique, Complex.ofReal_mul]
  congr 1
  exact werner_site_normalized_entry t p q

omit [Fintype ι] [DecidableEq ι] in
private theorem werner_site_embed_columns (C : NPT.Op (Unit ⊕ ι) 3) :
    ((1 : Matrix FixedWernerPair FixedWernerPair ℂ) ⊗ₖ wernerSiteColumns C).submatrix
        wernerSiteEquiv id *ᵥ wernerTemporalMatchingLabels _ =
      fun a => C a.1 a.2 := by
  classical
  funext a
  have eins (x : NPT.Idx (Unit ⊕ ι) 3) :
      wernerSiteInsert (x (.inl ())) (fun i => x (.inr i)) = x := by
    funext i
    obtain ⟨⟨⟩ | i⟩ := i <;> rfl
  simp [Matrix.mulVec, dotProduct, wernerTemporalMatchingLabels, Fintype.sum_prod_type,
    mul_ite, ite_mul, Matrix.one_apply, wernerSiteEquiv, wernerSiteColumns]
  change C (wernerSiteInsert (a.1 (.inl ())) (fun i => a.1 (.inr i)))
    (wernerSiteInsert (a.2 (.inl ())) (fun i => a.2 (.inr i))) = C a.1 a.2
  rw [eins, eins]

private theorem werner_site_expectation (t : ℝ) (C : NPT.Op (Unit ⊕ ι) 3) :
    let P := wernerSiteColumns C
    let J := Pᴴ * wernerTemporalKernel ι t * P
    ((9-3*t)⁻¹ : ℝ) * (wernerMatched J (wernerSiteKernel t)).re =
      NPT.q t C / (9-3*t)^Fintype.card (Unit ⊕ ι) := by
  dsimp
  let P := wernerSiteColumns C
  let R := ((1 : Matrix FixedWernerPair FixedWernerPair ℂ) ⊗ₖ P).submatrix wernerSiteEquiv id
  let z := wernerTemporalMatchingLabels FixedWernerPair
  have hR :
      Rᴴ * wernerTemporalKernel (Unit ⊕ ι) t * R =
        ((((9-3*t)⁻¹ : ℝ) : ℂ) • wernerSiteKernel t) ⊗ₖ
          (Pᴴ * wernerTemporalKernel ι t * P) := by
    dsimp only [R]
    rw [werner_site_kernel_split, werner_temporal_congruence_reindex,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have h := congrArg (fun M => (star z ⬝ᵥ (M *ᵥ z)).re) hR
  change (star z ⬝ᵥ ((Rᴴ * wernerTemporalKernel (Unit ⊕ ι) t * R) *ᵥ z)).re = _ at h
  dsimp only [R, P, z, wernerTemporalKernel] at h
  rw [werner_cut_congruence_expectation, werner_site_embed_columns,
    tensor_werner_expectation_eq_q, werner_matched_kronecker] at h
  simpa only [wernerTemporalKernel, map_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h.symm

omit [Fintype ι] [DecidableEq ι] in
private theorem werner_site_contract_rank_two (C : NPT.Op (Unit ⊕ ι) 3)
    (hC : NPT.RankLE2 C) (f g : Fin 3 → ℂ) :
    HasTwoProductTerms (wernerSiteColumns C *ᵥ fun p => f p.1 * g p.2) := by
  obtain ⟨u,v,h⟩ := (vectorized_two_product_terms_iff C).mpr hC
  refine ⟨fun a k => ∑ i, f i * u (wernerSiteInsert i a) k,
    fun b k => ∑ j, g j * v (wernerSiteInsert j b) k, ?_⟩
  intro a b
  simp only [wernerSiteColumns, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.of_apply, h, Fin.sum_univ_two, add_mul, Finset.sum_add_distrib]
  congr 1
  all_goals
    conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem werner_site_product_test (t : ℝ) (ht : 0 < 9-3*t) (hι : NPT.EP ι 3 t)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) (f g : Fin 3 → ℂ) :
    let P := wernerSiteColumns C
    let J := Pᴴ * wernerTemporalKernel ι t * P
    0 ≤ (wernerMatched J (wernerSiteOuter fun p => f p.1 * g p.2)).re := by
  dsimp
  rw [werner_matched_outer, wernerTemporalKernel, werner_cut_congruence_expectation]
  let D : NPT.Op ι 3 := Matrix.of fun a b =>
    (wernerSiteColumns C *ᵥ fun p => f p.1 * g p.2) (a,b)
  change 0 ≤ wernerPhysicalExpectation _ (fun a => D a.1 a.2)
  rw [tensor_werner_expectation_eq_q]
  exact div_nonneg (hι D ((vectorized_two_product_terms_iff D).mp
    (werner_site_contract_rank_two C hC f g))) (pow_nonneg ht.le _)


private def wernerSiteBasis (i j : Fin 3) : ℂ :=
  if j = i then 1 else 0

private def wernerSitePhase (k : Fin 4) : ℂ :=
  ![1,-1,Complex.I,-Complex.I] k

private def wernerSitePair (r : Fin 3) : Fin 3 × Fin 3 :=
  ![(0,1),(0,2),(1,2)] r

private def wernerSiteFrameLeft (r : Fin 3) (k : Fin 4) (a : Fin 3) : ℂ :=
  wernerSiteBasis (wernerSitePair r).1 a + wernerSitePhase k * wernerSiteBasis (wernerSitePair r).2 a

private def wernerSiteFrameRight (s : Fin 3 → ℂ) (r : Fin 3) (k : Fin 4) (a : Fin 3) : ℂ :=
  let i := (wernerSitePair r).1
  let j := (wernerSitePair r).2
  star (s j) * wernerSiteBasis i a - star (wernerSitePhase k) * star (s i) * wernerSiteBasis j a

private def wernerSiteBasisOuter (p : FixedWernerPair) : Matrix FixedWernerPair FixedWernerPair ℂ :=
  wernerSiteOuter fun q => wernerSiteBasis p.1 q.1 * wernerSiteBasis p.2 q.2

private noncomputable def wernerSiteWeight (s : Fin 3 → ℂ) : ℝ :=
  ∑ i, Complex.normSq (s i)

private noncomputable def wernerSiteMismatchWeight (s : Fin 3 → ℂ) (p : FixedWernerPair) : ℝ :=
  if p.1 = p.2 then 0 else wernerSiteWeight s - Complex.normSq (s p.1)

private def wernerSiteFrameOuter (s : Fin 3 → ℂ) (r : Fin 3) (k : Fin 4) :
    Matrix FixedWernerPair FixedWernerPair ℂ :=
  wernerSiteOuter fun q => wernerSiteFrameLeft r k q.1 * wernerSiteFrameRight s r k q.2

private theorem werner_site_identity_sum :
    (1 : Matrix FixedWernerPair FixedWernerPair ℂ) = ∑ p, wernerSiteBasisOuter p := by
  ext a b
  have ha (p q : FixedWernerPair) :
      wernerSiteBasis p.1 q.1 * wernerSiteBasis p.2 q.2 = if p = q then 1 else 0 := by
    by_cases h : p = q
    · subst q
      simp [wernerSiteBasis]
    · by_cases h' : q.1 = p.1
      · have h'' : q.2 ≠ p.2 := fun hh => h (Prod.ext h'.symm hh.symm)
        simp [wernerSiteBasis, h, h', h'']
      · simp [wernerSiteBasis, h, h']
  simp only [Matrix.one_apply, Matrix.sum_apply, wernerSiteBasisOuter,
    wernerSiteOuter, Matrix.of_apply, ha]
  simp [apply_ite star, eq_comm]

private def wernerSiteMatchedPair (s : Fin 3 → ℂ) (r : Fin 3) (p : FixedWernerPair) : ℂ :=
  let i := (wernerSitePair r).1
  let j := (wernerSitePair r).2
  star (s j) * wernerSiteBasis i p.1 * wernerSiteBasis i p.2 -
    star (s i) * wernerSiteBasis j p.1 * wernerSiteBasis j p.2

set_option maxHeartbeats 1500000 in
private theorem werner_site_phase_average (s : Fin 3 → ℂ) (r : Fin 3) (p q : FixedWernerPair) :
    (1/4 : ℂ) * (∑ k, wernerSiteFrameOuter s r k p q) =
      wernerSiteOuter (wernerSiteMatchedPair s r) p q +
      (Complex.normSq (s (wernerSitePair r).2) : ℂ) *
        wernerSiteBasisOuter ((wernerSitePair r).2,(wernerSitePair r).1) p q +
      (Complex.normSq (s (wernerSitePair r).1) : ℂ) *
        wernerSiteBasisOuter ((wernerSitePair r).1,(wernerSitePair r).2) p q := by
  apply Complex.ext <;>
    norm_num [wernerSiteFrameOuter, wernerSiteOuter, Matrix.of_apply, wernerSiteFrameLeft,
      wernerSiteFrameRight, wernerSitePhase, wernerSiteMatchedPair, wernerSiteBasisOuter,
      Fin.sum_univ_succ, Complex.star_def, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;> ring

set_option maxHeartbeats 4500000 in
/-- The weighted Bell complement has an exact product-projector frame. -/
private theorem werner_site_weighted_frame (s : Fin 3 → ℂ) :
    ((wernerSiteWeight s : ℂ) • (1 : Matrix FixedWernerPair FixedWernerPair ℂ)) -
        wernerSiteOuter (wernerSiteTraceLabel s) =
      (∑ p, (wernerSiteMismatchWeight s p : ℂ) • wernerSiteBasisOuter p) +
        (1/4 : ℂ) • ∑ r, ∑ k, wernerSiteFrameOuter s r k := by
  rw [Finset.smul_sum]
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    werner_site_phase_average]
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [Matrix.sub_apply, Matrix.one_apply, wernerSiteWeight, wernerSiteMismatchWeight,
      wernerSiteBasisOuter, wernerSiteOuter, Matrix.of_apply, wernerSiteTraceLabel,
      wernerSiteMatchedPair, wernerSiteBasis, wernerSitePair, Fin.sum_univ_succ,
      Fintype.sum_prod_type, Complex.star_def, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;> ring

private theorem werner_site_mismatch_nonneg (s : Fin 3 → ℂ) (p : FixedWernerPair) :
    0 ≤ wernerSiteMismatchWeight s p := by
  unfold wernerSiteMismatchWeight
  split
  · exact le_rfl
  · apply sub_nonneg.mpr
    exact Finset.single_le_sum (f := fun i => Complex.normSq (s i))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ p.1)

omit [Fintype ι] [DecidableEq ι] in
/-- Direct expression for the weighted diagonal-block contraction. -/
theorem werner_site_weighted_trace_apply (s : Fin 3 → ℂ) (C : NPT.Op (Unit ⊕ ι) 3)
    (a b : NPT.Idx ι 3) :
    wernerSiteWeightedTrace s C a b =
      ∑ i, C (wernerSiteInsert i a) (wernerSiteInsert i b) * s i := by
  simp [wernerSiteWeightedTrace, wernerSiteColumns, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, wernerSiteTraceLabel, mul_ite, Finset.sum_ite_eq]

/-- The tail operator at a specified pair of local letters. -/
def wernerSiteSlice (C : NPT.Op (Unit ⊕ ι) 3) (p : FixedWernerPair) : NPT.Op ι 3 :=
  Matrix.of fun a b => wernerSiteColumns C (a,b) p

/-- Sum of the physical Werner forms of all nine local slices. -/
noncomputable def wernerSiteSliceSum (t : ℝ) (C : NPT.Op (Unit ⊕ ι) 3) : ℝ :=
  ∑ p, NPT.q t (wernerSiteSlice C p)

omit [Fintype ι] [DecidableEq ι] in
private theorem werner_site_select_basis (C : NPT.Op (Unit ⊕ ι) 3) (p : FixedWernerPair) :
    wernerSiteColumns C *ᵥ (fun q => wernerSiteBasis p.1 q.1 * wernerSiteBasis p.2 q.2) =
      fun a => wernerSiteSlice C p a.1 a.2 := by
  funext a
  simp [Matrix.mulVec, dotProduct, wernerSiteSlice, wernerSiteBasis, Fintype.sum_prod_type,
    mul_ite]

theorem werner_site_slice_sum_nonneg (t : ℝ) (hι : NPT.EP ι 3 t)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    0 ≤ wernerSiteSliceSum t C := by
  apply Finset.sum_nonneg
  intro p _
  have h := werner_site_contract_rank_two C hC
    (wernerSiteBasis p.1) (wernerSiteBasis p.2)
  rw [werner_site_select_basis] at h
  exact hι _ ((vectorized_two_product_terms_iff _).mp h)

private theorem werner_site_trace_value (t : ℝ)
    (C : NPT.Op (Unit ⊕ ι) 3) (s : Fin 3 → ℂ) :
    let P := wernerSiteColumns C
    let J := Pᴴ * wernerTemporalKernel ι t * P
    ((wernerMatched J) (wernerSiteOuter (wernerSiteTraceLabel s))).re =
      NPT.q t (wernerSiteWeightedTrace s C) / (9-3*t)^Fintype.card ι := by
  dsimp
  rw [werner_matched_outer, wernerTemporalKernel, werner_cut_congruence_expectation]
  exact tensor_werner_expectation_eq_q t (wernerSiteWeightedTrace s C)

private theorem werner_site_identity_value (t : ℝ) (C : NPT.Op (Unit ⊕ ι) 3) :
    let P := wernerSiteColumns C
    let J := Pᴴ * wernerTemporalKernel ι t * P
    ((wernerMatched J) 1).re = wernerSiteSliceSum t C / (9-3*t)^Fintype.card ι := by
  dsimp
  rw [werner_site_identity_sum]
  simp only [map_sum, Complex.re_sum, wernerSiteSliceSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wernerSiteBasisOuter, werner_matched_outer, wernerTemporalKernel,
    werner_cut_congruence_expectation, werner_site_select_basis, tensor_werner_expectation_eq_q]

/-- Splitting off a qutrit site keeps the nine slices and subtracts the
signed tail evaluation of their ordinary diagonal sum. -/
theorem werner_site_quadratic_split (t : ℝ) (hden : 0 < 9-3*t)
    (C : NPT.Op (Unit ⊕ ι) 3) :
    NPT.q t C = wernerSiteSliceSum t C -
      t * NPT.q t (wernerSiteWeightedTrace (fun _ => 1) C) := by
  have h := werner_site_expectation t C
  dsimp at h
  simp only [wernerSiteKernel, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [werner_site_identity_value, werner_site_trace_value, Fintype.card_sum,
    Fintype.card_unit, pow_add, pow_one] at h
  field_simp [ne_of_gt hden] at h
  linarith only [h]

private theorem werner_site_weighted_frame_bound (t : ℝ) (hden : 0 < 9-3*t)
    (hι : NPT.EP ι 3 t) (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) (s : Fin 3 → ℂ) :
    let P := wernerSiteColumns C
    let F := wernerMatched (Pᴴ * wernerTemporalKernel ι t * P)
    (F (wernerSiteOuter (wernerSiteTraceLabel s))).re ≤ wernerSiteWeight s * (F 1).re := by
  let P := wernerSiteColumns C
  let F := wernerMatched (Pᴴ * wernerTemporalKernel ι t * P)
  have hBasis (p : FixedWernerPair) : 0 ≤ (F (wernerSiteBasisOuter p)).re :=
    werner_site_product_test t hden hι C hC (wernerSiteBasis p.1) (wernerSiteBasis p.2)
  have hFrame (r : Fin 3) (k : Fin 4) : 0 ≤ (F (wernerSiteFrameOuter s r k)).re :=
    werner_site_product_test t hden hι C hC (wernerSiteFrameLeft r k) (wernerSiteFrameRight s r k)
  have hW : 0 ≤ (F (((wernerSiteWeight s : ℂ) • 1) - wernerSiteOuter (wernerSiteTraceLabel s))).re := by
    rw [werner_site_weighted_frame]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, Complex.add_re, Complex.re_sum]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro p _
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
        mul_nonneg (werner_site_mismatch_nonneg s p) (hBasis p)
    · rw [show (1/4 : ℂ) = (((1/4) : ℝ) : ℂ) by norm_num]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun k _ => hFrame r k)
  simpa only [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] using hW

/-- The product frame gives a quadratic upper bound on every weighted
trace, even when the weighted contraction has Schmidt rank above two. -/
theorem werner_site_trace_norm_bound (t : ℝ) (hden : 0 < 9-3*t)
    (hι : NPT.EP ι 3 t) (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) (s : Fin 3 → ℂ) :
    NPT.q t (wernerSiteWeightedTrace s C) ≤
      (∑ i, Complex.normSq (s i)) * wernerSiteSliceSum t C := by
  have h := werner_site_weighted_frame_bound t hden hι C hC s
  dsimp at h
  rw [werner_site_identity_value, werner_site_trace_value, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (pow_pos hden _)).mp h

/-- A diagonal-block reweighting may replace the Bell contraction on one site.
Only the other copies need the full rank-two premise. The hypothesis compares
the actual physical contractions, with no rank premise on their sums. -/
theorem werner_site_weighted_trace_nonneg (t : ℝ) (ht : 0 ≤ t) (hden : 0 < 9-3*t)
    (hι : NPT.EP ι 3 t) (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (s : Fin 3 → ℂ) (hweight : t * (∑ i, Complex.normSq (s i)) ≤ 1)
    (htrace : NPT.q t (wernerSiteWeightedTrace (fun _ => 1) C) ≤
      NPT.q t (wernerSiteWeightedTrace s C)) :
    0 ≤ NPT.q t C := by
  rw [werner_site_quadratic_split t hden C]
  apply sub_nonneg.mpr
  calc
    t * NPT.q t (wernerSiteWeightedTrace (fun _ => 1) C) ≤
        t * ((∑ i, Complex.normSq (s i)) * wernerSiteSliceSum t C) :=
      mul_le_mul_of_nonneg_left (htrace.trans (werner_site_trace_norm_bound t hden hι C hC s)) ht
    _ = (t * (∑ i, Complex.normSq (s i))) * wernerSiteSliceSum t C := (mul_assoc _ _ _).symm
    _ ≤ wernerSiteSliceSum t C := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hweight (werner_site_slice_sum_nonneg t hι C hC)

/-- When the weighted diagonal-block contraction equals the ordinary one,
only the coefficient norm condition is needed. -/
theorem werner_site_same_trace_nonneg (t : ℝ) (ht : 0 ≤ t) (hden : 0 < 9-3*t)
    (hι : NPT.EP ι 3 t) (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (s : Fin 3 → ℂ) (hweight : t * (∑ i, Complex.normSq (s i)) ≤ 1)
    (htrace : wernerSiteWeightedTrace (fun _ => 1) C = wernerSiteWeightedTrace s C) :
    0 ≤ NPT.q t C :=
  werner_site_weighted_trace_nonneg t ht hden hι C hC s hweight (le_of_eq (congrArg (NPT.q t) htrace))


/-- A real linear relation among the diagonal slices can be projected
out of the Bell coefficient vector. The weighted trace argument then
applies at its reduced squared norm. -/
theorem werner_site_trace_relation_nonneg (t : ℝ) (ht : 0 ≤ t) (hden : 0 < 9-3*t)
    (hι : NPT.EP ι 3 t) (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (d : Fin 3 → ℝ) (hD : 0 < ∑ i, (d i)^2)
    (hrel : wernerSiteWeightedTrace (fun i => (d i : ℂ)) C = 0)
    (hbudget : t * (3 - (∑ i, d i)^2 / (∑ i, (d i)^2)) ≤ 1) :
    0 ≤ NPT.q t C := by
  let D := ∑ i, (d i)^2
  let S := ∑ i, d i
  let r := S / D
  let s : Fin 3 → ℂ := fun i => ((1 - r*d i : ℝ) : ℂ)
  have hnorm : (∑ i, Complex.normSq (s i)) = 3 - S^2 / D := by
    have hDn : D ≠ 0 := ne_of_gt hD
    simp only [s, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero]
    simp only [sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]
    have hm : (∑ i, r * d i * (r * d i)) = r^2 * D := by
      simp only [D, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hm, ← Finset.mul_sum]
    change (3 - r*S) - (r*S - r^2*D) = 3 - S^2 / D
    dsimp only [r]
    field_simp
    ring
  apply werner_site_same_trace_nonneg t ht hden hι C hC s
  · rw [hnorm]
    exact hbudget
  · ext a b
    rw [werner_site_weighted_trace_apply, werner_site_weighted_trace_apply]
    have h0 : (∑ i, C (wernerSiteInsert i a) (wernerSiteInsert i b) * (d i : ℂ)) = 0 := by
      have h := congrFun (congrFun hrel a) b
      simpa only [werner_site_weighted_trace_apply, Matrix.zero_apply] using h
    simp only [s, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      mul_sub, mul_one, Finset.sum_sub_distrib]
    have hc :
        (∑ i, C (wernerSiteInsert i a) (wernerSiteInsert i b) * ((r : ℂ) * (d i : ℂ))) =
          (r : ℂ) * ∑ i, C (wernerSiteInsert i a) (wernerSiteInsert i b) * (d i : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hc, h0, mul_zero, sub_zero]


/-- The labels of the finite product decomposition of three times the
qutrit PPT kernel, consisting of basis and four-phase tests. -/
abbrev WernerQutritFrameLabel := FixedWernerPair ⊕ (Fin 3 × Fin 4)

noncomputable def wernerQutritFrameWeight : WernerQutritFrameLabel → ℝ
  | .inl p => if p.1 = p.2 then 0 else 2
  | .inr _ => 1/4

def wernerQutritFrameLeft : WernerQutritFrameLabel → Fin 3 → ℂ
  | .inl p => wernerSiteBasis p.1
  | .inr (r,k) => wernerSiteFrameLeft r k

def wernerQutritFrameRight : WernerQutritFrameLabel → Fin 3 → ℂ
  | .inl p => wernerSiteBasis p.2
  | .inr (r,k) => wernerSiteFrameRight (fun _ => 1) r k

theorem werner_qutrit_frame_weight_nonneg (k : WernerQutritFrameLabel) :
    0 ≤ wernerQutritFrameWeight k := by
  cases k with
  | inl p => simp [wernerQutritFrameWeight, apply_ite (fun x : ℝ => 0 ≤ x)]
  | inr p => norm_num [wernerQutritFrameWeight]

private theorem werner_qutrit_frame_matrix :
    (3 : ℂ) • (1 : Matrix FixedWernerPair FixedWernerPair ℂ) -
        wernerSiteOuter (wernerSiteTraceLabel fun _ => 1) =
      ∑ k : WernerQutritFrameLabel, Complex.ofReal (wernerQutritFrameWeight k) •
        wernerSiteOuter (fun p => wernerQutritFrameLeft k p.1 * wernerQutritFrameRight k p.2) := by
  have hmass : wernerSiteWeight (fun _ => 1) = 3 := by norm_num [wernerSiteWeight]
  have hb (p : FixedWernerPair) :
      wernerSiteMismatchWeight (fun _ => 1) p = (if p.1 = p.2 then 0 else 2) := by
    norm_num [wernerSiteMismatchWeight, hmass]
  have h := werner_site_weighted_frame (fun _ => 1)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.smul_sum,
    wernerQutritFrameWeight, wernerQutritFrameLeft, wernerQutritFrameRight,
    wernerSiteBasisOuter, wernerSiteFrameOuter, hmass, hb] at h ⊢
  norm_num only [Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one] at h ⊢
  exact h

/-- Entrywise product frame for the unnormalized PPT boundary kernel. -/
theorem werner_qutrit_frame_entry (p q : FixedWernerPair) :
    (3 : ℂ) * Complex.ofReal (oneCopyCoefficient (1/3) p.1 p.2 q.1 q.2) =
      ∑ k : WernerQutritFrameLabel, Complex.ofReal (wernerQutritFrameWeight k) *
        (star (wernerQutritFrameLeft k p.1 * wernerQutritFrameRight k p.2) *
            (wernerQutritFrameLeft k q.1 * wernerQutritFrameRight k q.2)) := by
  have h := congrArg (fun M : Matrix FixedWernerPair FixedWernerPair ℂ => M p q)
    werner_qutrit_frame_matrix
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    wernerSiteOuter, Matrix.of_apply] at h
  rw [← h]
  have he : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
  simp only [oneCopyCoefficient, Matrix.one_apply, he, wernerSiteTraceLabel]
  by_cases hd : p.1 = q.1 ∧ p.2 = q.2 <;>
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    norm_num [hd,hp,hq] <;> split <;> norm_num

/-- Contract the removed qutrit site with one left and one right vector. -/
noncomputable def wernerSiteProductContraction (C : NPT.Op (Unit ⊕ ι) 3)
    (f g : Fin 3 → ℂ) : NPT.Op ι 3 :=
  Matrix.of fun a b => (wernerSiteColumns C *ᵥ fun p => f p.1 * g p.2) (a,b)

omit [Fintype ι] [DecidableEq ι] in
theorem werner_site_product_contraction_rank_two (C : NPT.Op (Unit ⊕ ι) 3)
    (hC : NPT.RankLE2 C) (f g : Fin 3 → ℂ) :
    NPT.RankLE2 (wernerSiteProductContraction C f g) :=
  (vectorized_two_product_terms_iff _).mp (werner_site_contract_rank_two C hC f g)

/-- Evaluating the product contractions in the PPT frame gives the
part of the site split that keeps the complementary Bell sector. -/
theorem werner_qutrit_frame_contraction_sum (t : ℝ) (hden : 0 < 9-3*t)
    (C : NPT.Op (Unit ⊕ ι) 3) :
    (∑ k : WernerQutritFrameLabel, wernerQutritFrameWeight k *
      NPT.q t (wernerSiteProductContraction C (wernerQutritFrameLeft k) (wernerQutritFrameRight k))) =
      3 * wernerSiteSliceSum t C - NPT.q t (wernerSiteWeightedTrace (fun _ => 1) C) := by
  let P := wernerSiteColumns C
  let F := wernerMatched (Pᴴ * wernerTemporalKernel ι t * P)
  let d := (9-3*t)^Fintype.card ι
  have hd : 0 < d := pow_pos hden _
  have hI : (F 1).re = wernerSiteSliceSum t C/d := werner_site_identity_value t C
  have hB : (F (wernerSiteOuter (wernerSiteTraceLabel fun _ => 1))).re =
      NPT.q t (wernerSiteWeightedTrace (fun _ => 1) C)/d := werner_site_trace_value t C _
  have hVal (k : WernerQutritFrameLabel) :
      (F (wernerSiteOuter (fun p => wernerQutritFrameLeft k p.1 * wernerQutritFrameRight k p.2))).re =
        NPT.q t (wernerSiteProductContraction C (wernerQutritFrameLeft k) (wernerQutritFrameRight k))/d := by
    dsimp only [F,P]
    rw [werner_matched_outer, wernerTemporalKernel, werner_cut_congruence_expectation]
    exact tensor_werner_expectation_eq_q t (wernerSiteProductContraction C _ _)
  have h := congrArg (fun M => (F M).re) werner_qutrit_frame_matrix
  rw [show (3 : ℂ) = Complex.ofReal 3 by norm_num] at h
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hVal, hI, hB] at h
  simp_rw [← mul_div_assoc] at h
  rw [← Finset.sum_div, ← sub_div] at h
  simpa only [div_mul_cancel₀ _ hd.ne'] using (congrArg (fun a : ℝ => a*d) h).symm


private theorem werner_weighted_frame_tail_sum (t : ℝ) (hden : 0 < 9-3*t)
    (C : NPT.Op (Unit ⊕ ι) 3) (s : Fin 3 → ℂ) :
    (∑ p, wernerSiteMismatchWeight s p * NPT.q t (wernerSiteSlice C p)) +
      (1/4 : ℝ) * ∑ r, ∑ k,
        NPT.q t (wernerSiteProductContraction C (wernerSiteFrameLeft r k)
          (wernerSiteFrameRight s r k)) =
      wernerSiteWeight s * wernerSiteSliceSum t C - NPT.q t (wernerSiteWeightedTrace s C) := by
  let P := wernerSiteColumns C
  let F := wernerMatched (Pᴴ * wernerTemporalKernel ι t * P)
  let d := (9-3*t)^Fintype.card ι
  have hd : 0 < d := pow_pos hden _
  have hI : (F 1).re = wernerSiteSliceSum t C/d := werner_site_identity_value t C
  have hB : (F (wernerSiteOuter (wernerSiteTraceLabel s))).re =
      NPT.q t (wernerSiteWeightedTrace s C)/d := werner_site_trace_value t C _
  have hBasis (p : FixedWernerPair) :
      (F (wernerSiteBasisOuter p)).re = NPT.q t (wernerSiteSlice C p)/d := by
    dsimp only [F,P]
    rw [wernerSiteBasisOuter, werner_matched_outer, wernerTemporalKernel,
      werner_cut_congruence_expectation, werner_site_select_basis]
    exact tensor_werner_expectation_eq_q t (wernerSiteSlice C p)
  have hPhase (r : Fin 3) (k : Fin 4) :
      (F (wernerSiteFrameOuter s r k)).re =
        NPT.q t (wernerSiteProductContraction C (wernerSiteFrameLeft r k)
          (wernerSiteFrameRight s r k))/d := by
    dsimp only [F,P,wernerSiteFrameOuter]
    rw [werner_matched_outer, wernerTemporalKernel, werner_cut_congruence_expectation]
    exact tensor_werner_expectation_eq_q t (wernerSiteProductContraction C _ _)
  have h := congrArg (fun M => (F M).re) (werner_site_weighted_frame s)
  rw [show (1/4 : ℂ) = Complex.ofReal (1/4) by norm_num] at h
  simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, Complex.sub_re,
    Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hBasis, hPhase, hI, hB] at h
  simp only [← mul_div_assoc, ← Finset.sum_div, ← sub_div, ← add_div] at h
  simpa only [div_mul_cancel₀ _ hd.ne'] using (congrArg (fun a : ℝ => a*d) h).symm

/-- A physical restriction with a lower-weight diagonal trace transports
a positive relative bound on the shorter copies. A two-dimensional Bob
support uses the two surviving diagonal letters in a matched basis. -/
theorem werner_weighted_site_relative_compression (t u δ : ℝ)
    (hu : 0 ≤ u) (hut : u ≤ t) (htden : 0 < 9-3*t) (huden : 0 < 9-3*u)
    (hδ : 0 ≤ δ) (habs : NPT.EP ι 3 u)
    (htail : ∀ X : NPT.Op ι 3, NPT.RankLE2 X → δ * NPT.q u X ≤ NPT.q t X)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) (s : Fin 3 → ℂ)
    (hs : (∑ i, Complex.normSq (s i))*t ≤ 1)
    (htrace : wernerSiteWeightedTrace s C = wernerSiteWeightedTrace (fun _ => 1) C) :
    (1-(∑ i, Complex.normSq (s i))*t)*δ*NPT.q u C ≤
      (1-(∑ i, Complex.normSq (s i))*u)*NPT.q t C := by
  let r := wernerSiteWeight s
  let h (a : ℝ) := wernerSiteSliceSum a C
  let g (a : ℝ) := r*h a-NPT.q a (wernerSiteWeightedTrace s C)
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hrt : 0 ≤ 1-r*t := sub_nonneg.mpr hs
  have hru : 0 ≤ 1-r*u :=
    hrt.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hut hr) 1)
  have ht : 0 ≤ t := hu.trans hut
  have hRank (p : FixedWernerPair) : NPT.RankLE2 (wernerSiteSlice C p) := by
    have hp := werner_site_contract_rank_two C hC
      (wernerSiteBasis p.1) (wernerSiteBasis p.2)
    rw [werner_site_select_basis] at hp
    exact (vectorized_two_product_terms_iff _).mp hp
  have hsum : δ*h u ≤ h t := by
    dsimp only [h,wernerSiteSliceSum]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => htail _ (hRank p)
  have hgu : 0 ≤ g u := by
    dsimp only [g,r,h,wernerSiteWeight]
    exact sub_nonneg.mpr (werner_site_trace_norm_bound u huden habs C hC s)
  have hcomp : δ*g u ≤ g t := by
    dsimp only [g,h,r]
    rw [← werner_weighted_frame_tail_sum u huden C s,
      ← werner_weighted_frame_tail_sum t htden C s, mul_add,
      mul_left_comm δ (1/4 : ℝ)]
    simp only [Finset.mul_sum]
    apply add_le_add
    · exact Finset.sum_le_sum fun p _ => by
        rw [mul_left_comm δ]
        exact mul_le_mul_of_nonneg_left (htail _ (hRank p))
          (werner_site_mismatch_nonneg s p)
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (htail _ (werner_site_product_contraction_rank_two C hC _ _))
          (by norm_num : 0 ≤ (1/4 : ℝ))
  have hsplit (a : ℝ) (ha : 0 < 9-3*a) : NPT.q a C = (1-r*a)*h a + a*g a := by
    rw [werner_site_quadratic_split a ha C, ← htrace]
    dsimp only [g,h]
    ring
  have hstep : δ*((1-r*t)*h u+t*g u) ≤ (1-r*t)*h t+t*g t := by
    rw [mul_add, mul_left_comm δ (1-r*t), mul_left_comm δ t]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum hrt)
      (mul_le_mul_of_nonneg_left hcomp ht)
  have hh := mul_le_mul_of_nonneg_left hstep hru
  have hh' := mul_nonneg hδ (mul_nonneg (sub_nonneg.mpr hut) hgu)
  change (1-r*t)*δ*NPT.q u C ≤ (1-r*u)*NPT.q t C
  rw [hsplit u huden, hsplit t htden]
  nlinarith only [hh,hh']


private def rayCompletionPhaseWeight (x y z : ℝ) (r i : Fin 3) : ℂ :=
  if r = 2 then (z : ℂ) else if i = 0 then (y : ℂ) else (x : ℂ)

private noncomputable def rayCompletionBasisWeight (t d : ℝ) (p : FixedWernerPair) : ℝ :=
  if p.1 = p.2 then 0
  else if p.1 = 0 then 1-t/d
  else if p.2 = 0 then 1-t*d
  else 1-t

set_option maxHeartbeats 6500000 in
private theorem werner_site_ray_completion_frame (t d x y z : ℝ)
    (hx : x^2 = t*d) (hy : y^2 = t/d) (hxy : x*y = t) (hz : z^2 = t)
    (hd₀ : d-t = 2*(t*d)) (hd₁ : 1-t = t/d+t) :
    wernerSiteKernel t + ((d-1 : ℝ) : ℂ) • wernerSiteBasisOuter (0,0) =
      (∑ p, (rayCompletionBasisWeight t d p : ℂ) • wernerSiteBasisOuter p) +
        ∑ r, (1/4 : ℂ) • ∑ k,
          wernerSiteFrameOuter (rayCompletionPhaseWeight x y z r) r k := by
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    werner_site_phase_average]
  obtain ⟨a,b⟩ := p
  obtain ⟨c,e⟩ := q
  have hxy' : y*x = t := by rwa [mul_comm]
  simp only [pow_two] at hx hy hz
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    apply Complex.ext <;>
    norm_num [wernerSiteKernel, rayCompletionPhaseWeight, rayCompletionBasisWeight,
      wernerSiteTraceLabel, Matrix.sub_apply, Matrix.one_apply, wernerSiteBasisOuter,
      wernerSiteOuter, Matrix.of_apply, wernerSiteMatchedPair, wernerSiteBasis,
      wernerSitePair, Fin.sum_univ_three, Fintype.sum_prod_type, Complex.star_def,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, pow_two] <;>
    linarith only [hx, hy, hxy, hxy', hz, hd₀, hd₁]

/-- Add the matched computational ray to the local signed kernel. -/
noncomputable def wernerMatchedRayKernel (t : ℝ) :
    Matrix FixedWernerPair FixedWernerPair ℂ :=
  wernerSiteKernel t+((((3*t-1)/(1-2*t) : ℝ) : ℂ) • wernerSiteBasisOuter (0,0))

theorem werner_matched_ray_kernel_entry (t : ℝ) (p q : FixedWernerPair) :
    wernerMatchedRayKernel t p q =
      (if p=q then 1 else 0) -
        (t : ℂ)*((if p.1=p.2 then 1 else 0)*(if q.1=q.2 then 1 else 0)) +
        (((3*t-1)/(1-2*t) : ℝ) : ℂ)*(if p=(0,0) ∧ q=(0,0) then 1 else 0) := by
  have h0 (a : FixedWernerPair) :
      wernerSiteBasis (0 : Fin 3) a.1*wernerSiteBasis (0 : Fin 3) a.2 =
        if a=(0,0) then (1 : ℂ) else 0 := by
    by_cases h1 : a.1=0 <;> by_cases h2 : a.2=0 <;> simp [wernerSiteBasis,Prod.ext_iff,h1,h2]
  simp only [wernerMatchedRayKernel,wernerSiteKernel,Matrix.add_apply,Matrix.sub_apply,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,wernerSiteBasisOuter,
    wernerSiteOuter,Matrix.of_apply,wernerSiteTraceLabel,h0,
    apply_ite star,star_one,star_zero,mul_ite,mul_one,mul_zero,ite_and]
  by_cases hp : p=(0,0) <;> by_cases hq : q=(0,0) <;> simp [hp,hq]

private theorem werner_harmonic_frame_data
    (t : ℝ) (ht : 1/3 ≤ t) (ht' : t ≤ 3/8) :
    ∃ (d x y z : ℝ),
      (∀ p : FixedWernerPair, 0 ≤ rayCompletionBasisWeight t d p) ∧
      wernerMatchedRayKernel t =
        (∑ p, (rayCompletionBasisWeight t d p : ℂ) • wernerSiteBasisOuter p) +
          ∑ r, (1/4 : ℂ) • ∑ k,
            wernerSiteFrameOuter (rayCompletionPhaseWeight x y z r) r k := by
  let d := t/(1-2*t)
  have hden : 0 < 1-2*t := by linarith only [ht']
  have ht₀ : 0 < t := by linarith only [ht]
  have hd : 0 < d := div_pos ht₀ hden
  have hde : d*(1-2*t) = t := div_mul_cancel₀ _ hden.ne'
  have hd₀ : d-t = 2*(t*d) := by nlinarith only [hde]
  have hd₁ : 1-t = t/d+t := by
    have he : t/d = 1-2*t := (div_eq_iff hd.ne').mpr (by nlinarith only [hde])
    linarith only [he]
  have hd' : d-1 = (3*t-1)/(1-2*t) :=
    (eq_div_iff hden.ne').mpr (by nlinarith only [hde])
  have hx' : t*d ≤ 1 := by
    dsimp only [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    have hsq := mul_nonneg (show 0 ≤ 3/8-t by linarith only [ht'])
      (show 0 ≤ 3/8+t by linarith only [ht])
    nlinarith only [hsq, ht']
  have hy' : t/d ≤ 1 := by linarith only [hd₁, ht]
  let x := Real.sqrt (t*d)
  let y := Real.sqrt (t/d)
  let z := Real.sqrt t
  have hx : x^2 = t*d := Real.sq_sqrt (by positivity)
  have hy : y^2 = t/d := Real.sq_sqrt (by positivity)
  have hz : z^2 = t := Real.sq_sqrt ht₀.le
  have hxy : x*y = t := by
    apply (sq_eq_sq₀ (by positivity) ht₀.le).mp
    rw [mul_pow, hx, hy]
    field_simp [hd.ne'] <;> ring
  have hcoef (p : FixedWernerPair) : 0 ≤ rayCompletionBasisWeight t d p := by
    unfold rayCompletionBasisWeight
    split
    · exact le_rfl
    · split
      · exact sub_nonneg.mpr hy'
      · split
        · exact sub_nonneg.mpr hx'
        · linarith only [ht']
  refine ⟨d,x,y,z,hcoef,?_⟩
  unfold wernerMatchedRayKernel
  rw [← hd']
  exact werner_site_ray_completion_frame t d x y z hx hy hxy hz hd₀ hd₁

abbrev WernerMatchedRayFrameLabel := FixedWernerPair ⊕ (Fin 3 × Fin 4)

/-- The repaired local kernel is an exact positive product frame
across the original two physical parties. -/
theorem werner_matched_ray_product_frame
    (t : ℝ) (ht : 1/3 ≤ t) (ht' : t ≤ 3/8) :
    ∃ (w : WernerMatchedRayFrameLabel → ℝ)
      (f g : WernerMatchedRayFrameLabel → Fin 3 → ℂ),
      (∀ j, 0 ≤ w j) ∧
      wernerMatchedRayKernel t =
        ∑ j, w j • vecMulVec (fun p : FixedWernerPair => f j p.1*g j p.2)
          (star (fun p : FixedWernerPair => f j p.1*g j p.2)) := by
  obtain ⟨d,x,y,z,hcoef,hframe⟩ := werner_harmonic_frame_data t ht ht'
  let w : WernerMatchedRayFrameLabel → ℝ :=
    Sum.elim (rayCompletionBasisWeight t d) (fun _ => 1/4)
  let f : WernerMatchedRayFrameLabel → Fin 3 → ℂ :=
    Sum.elim (fun p i => star (wernerSiteBasis p.1 i))
      (fun k i => star (wernerSiteFrameLeft k.1 k.2 i))
  let g : WernerMatchedRayFrameLabel → Fin 3 → ℂ :=
    Sum.elim (fun p i => star (wernerSiteBasis p.2 i))
      (fun k i => star (wernerSiteFrameRight (rayCompletionPhaseWeight x y z k.1) k.1 k.2 i))
  refine ⟨w,f,g,?_,?_⟩
  · intro j
    cases j with
    | inl p => exact hcoef p
    | inr k => norm_num [w]
  rw [hframe]
  ext p q
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Complex.real_smul,wernerSiteBasisOuter,wernerSiteFrameOuter,
    wernerSiteOuter,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    w,f,g,Sum.elim_inl,Sum.elim_inr,star_mul,star_star]
  norm_num [Complex.ofReal_div,Finset.mul_sum]
  congr 1
  all_goals
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Adding the exact harmonic correction on one chosen matched ray
makes the site a nonnegative sum of physical product contractions.
This form uses the label zero in the chosen site basis. -/
theorem werner_site_matched_ray_completion
    (t : ℝ) (ht : 1/3 ≤ t) (ht' : t ≤ 3/8) (hTail : NPT.EP ι 3 t)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    0 ≤ NPT.q t C + (3*t-1)/(1-2*t)*NPT.q t (wernerSiteSlice C (0,0)) := by
  obtain ⟨d,x,y,z,hcoef,hFrame⟩ := werner_harmonic_frame_data t ht ht'
  let P := wernerSiteColumns C
  let F := wernerMatched (Pᴴ * wernerTemporalKernel ι t * P)
  have hb (p : FixedWernerPair) : 0 ≤ (F (wernerSiteBasisOuter p)).re :=
    werner_site_product_test t (by linarith only [ht']) hTail C hC
      (wernerSiteBasis p.1) (wernerSiteBasis p.2)
  have hp (r : Fin 3) (k : Fin 4) :
      0 ≤ (F (wernerSiteFrameOuter (rayCompletionPhaseWeight x y z r) r k)).re :=
    werner_site_product_test t (by linarith only [ht']) hTail C hC
      (wernerSiteFrameLeft r k) (wernerSiteFrameRight (rayCompletionPhaseWeight x y z r) r k)
  have hf (p : FixedWernerPair) :
      (F (wernerSiteBasisOuter p)).re = NPT.q t (wernerSiteSlice C p) /
        (9-3*t)^Fintype.card ι := by
    dsimp only [F,P,wernerSiteBasisOuter]
    rw [werner_matched_outer, wernerTemporalKernel, werner_cut_congruence_expectation,
      werner_site_select_basis, tensor_werner_expectation_eq_q]
  have hk :
      (F (wernerSiteKernel t)).re = NPT.q t C / (9-3*t)^Fintype.card ι := by
    unfold wernerSiteKernel
    simp only [map_sub,map_smul,Complex.sub_re,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [werner_site_identity_value, werner_site_trace_value,
      werner_site_quadratic_split t (by linarith only [ht']) C]
    ring
  have h := congrArg (fun M => (F M).re) hFrame
  unfold wernerMatchedRayKernel at h
  rw [show (1/4 : ℂ) = Complex.ofReal (1/4) by norm_num] at h
  simp only [map_add, map_sum, map_smul, Complex.add_re, Complex.re_sum,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hf (0,0), hk] at h
  have hsum :
      0 ≤ (∑ p, rayCompletionBasisWeight t d p * (F (wernerSiteBasisOuter p)).re) +
        ∑ r, (1/4 : ℝ) * ∑ k,
          (F (wernerSiteFrameOuter (rayCompletionPhaseWeight x y z r) r k)).re :=
    add_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hcoef p) (hb p))
      (Finset.sum_nonneg fun r _ => mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun k _ => hp r k))
  rw [← h, ← mul_div_assoc, ← add_div] at hsum
  have hD : 0 < (9-3*t)^Fintype.card ι := pow_pos (by linarith only [ht']) _
  simpa only [zero_mul] using (le_div_iff₀ hD).mp hsum


private def wernerSiteSplitCorner : Matrix FixedWernerPair FixedWernerPair ℂ :=
  wernerSiteBasisOuter (1,2) + wernerSiteBasisOuter (2,1) +
    wernerSiteOuter (wernerSiteMatchedPair (fun _ => 1) 2) -
      wernerSiteBasisOuter (1,1) - wernerSiteBasisOuter (2,2)

private noncomputable def wernerSiteSplitWeights (t : ℝ) (p : FixedWernerPair) : ℝ :=
  if p.1 = p.2 then
    if p.1 = 0 then 1-7*t/3 else 1-5*t/2
  else if p.1 = 0 then 1-3*t/2
  else if p.2 = 0 then 1-2*t/3
  else 1-t

private theorem werner_site_split_weights_nonneg (t : ℝ) (ht : t ≤ 2/5)
    (p : FixedWernerPair) : 0 ≤ wernerSiteSplitWeights t p := by
  unfold wernerSiteSplitWeights
  split
  · split <;> linarith only [ht]
  · split
    · linarith only [ht]
    · split <;> linarith only [ht]

private noncomputable def wernerSiteSplitFrameWeights : Fin 3 → ℂ := ![3/2,1,1]

set_option maxHeartbeats 6500000 in
private theorem werner_site_split_repaired_frame (t : ℝ) :
    wernerSiteKernel t - (t : ℂ) • wernerSiteSplitCorner =
      (∑ p, (wernerSiteSplitWeights t p : ℂ) • wernerSiteBasisOuter p) +
      ((2*t/3 : ℝ) : ℂ) •
        ((1/4 : ℂ) • (∑ k, wernerSiteFrameOuter wernerSiteSplitFrameWeights 0 k)) +
      ((2*t/3 : ℝ) : ℂ) •
        ((1/4 : ℂ) • (∑ k, wernerSiteFrameOuter wernerSiteSplitFrameWeights 1 k)) := by
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    werner_site_phase_average]
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [wernerSiteKernel, wernerSiteSplitCorner, wernerSiteSplitWeights,
      wernerSiteSplitFrameWeights, Matrix.sub_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wernerSiteBasisOuter,
      wernerSiteOuter, Matrix.of_apply, wernerSiteTraceLabel,
      wernerSiteMatchedPair, wernerSiteBasis, wernerSitePair, Fin.sum_univ_succ,
      Fintype.sum_prod_type, Complex.star_def, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring

/-- Signed tail pairing with the partial transpose of the
unnormalized antisymmetric ray on the two complementary labels. -/
noncomputable def wernerSiteSplitCornerValue (t : ℝ)
    (C : NPT.Op (Unit ⊕ ι) 3) : ℝ :=
  let P := wernerSiteColumns C
  (wernerMatched (Pᴴ * wernerTemporalKernel ι t * P) wernerSiteSplitCorner).re

/-- The repaired local kernel is a positive sum of rank-preserving
product tests. The only extra signed condition is its corner term. -/
theorem werner_site_split_corner_nonneg (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2/5)
    (hTail : NPT.EP ι 3 t) (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C)
    (hCorner : 0 ≤ wernerSiteSplitCornerValue t C) :
    0 ≤ NPT.q t C := by
  have hDen : 0 < 9-3*t := by linarith only [ht]
  let P := wernerSiteColumns C
  let J := Pᴴ * wernerTemporalKernel ι t * P
  have hRepair : 0 ≤ (wernerMatched J
      (wernerSiteKernel t - (t : ℂ) • wernerSiteSplitCorner)).re := by
    rw [werner_site_split_repaired_frame,
      show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, Complex.add_re,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    apply add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (werner_site_split_weights_nonneg t ht p)
          (werner_site_product_test t hDen hTail C hC
            (wernerSiteBasis p.1) (wernerSiteBasis p.2))
    · exact mul_nonneg (by positivity) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun k _ =>
          werner_site_product_test t hDen hTail C hC
            (wernerSiteFrameLeft 0 k)
            (wernerSiteFrameRight wernerSiteSplitFrameWeights 0 k)))
    · exact mul_nonneg (by positivity) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun k _ =>
          werner_site_product_test t hDen hTail C hC
            (wernerSiteFrameLeft 1 k)
            (wernerSiteFrameRight wernerSiteSplitFrameWeights 1 k)))
  simp only [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRepair
  change 0 ≤ (wernerMatched J wernerSiteSplitCorner).re at hCorner
  have hKernel : 0 ≤ (wernerMatched J (wernerSiteKernel t)).re := by
    exact le_trans (mul_nonneg ht0 hCorner) (sub_nonneg.mp hRepair)
  have hValue := werner_site_expectation t C
  change (9-3*t)⁻¹ * (wernerMatched J (wernerSiteKernel t)).re =
    NPT.q t C / (9-3*t)^Fintype.card (Unit ⊕ ι) at hValue
  have hDiv : 0 ≤ NPT.q t C / (9-3*t)^Fintype.card (Unit ⊕ ι) := by
    rw [← hValue]
    exact mul_nonneg (inv_nonneg.mpr hDen.le) hKernel
  simpa only [zero_mul] using (le_div_iff₀ (pow_pos hDen _)).mp hDiv


private def wernerPhysicalPairDifference (r : Fin 3) (p : FixedWernerPair) : ℂ :=
  wernerSiteBasis (wernerSitePair r).1 p.1 * wernerSiteBasis (wernerSitePair r).2 p.2 -
  wernerSiteBasis (wernerSitePair r).2 p.1 * wernerSiteBasis (wernerSitePair r).1 p.2

set_option maxHeartbeats 2500000 in
private theorem werner_physical_singleton_psd (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((qutritWernerState t).map Complex.ofReal).PosSemidef := by
  have hDen : 0 < 9-3*t := by linarith only [ht1]
  let B (r : Fin 3) := Matrix.vecMulVec (wernerPhysicalPairDifference r)
    (star (wernerPhysicalPairDifference r))
  let numerator : Matrix FixedWernerPair FixedWernerPair ℂ := Matrix.of fun p q =>
    (((if p = q then 1 else 0) -
      t * (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)) : ℝ)
  have hNum : numerator = (1-t) • (1 : Matrix FixedWernerPair FixedWernerPair ℂ) +
      t • (B 0+B 1+B 2) := by
    ext p q
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      apply Complex.ext <;>
      norm_num [numerator, Matrix.of_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.add_apply, B, Matrix.vecMulVec_apply, Pi.star_apply,
        wernerPhysicalPairDifference, wernerSiteBasis, wernerSitePair,
        Complex.real_smul, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring
  have hEntry : (qutritWernerState t).map Complex.ofReal = (9-3*t)⁻¹ • numerator := by
    ext p q
    simp only [qutritWernerState, numerator, Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [hEntry, hNum]
  have hB (r : Fin 3) : (B r).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  exact ((Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht1)).add
    ((((hB 0).add (hB 1)).add (hB 2)).smul ht0)).smul (inv_nonneg.mpr hDen.le)

/-- Positivity of the original Werner tensor on complex coefficient vectors. -/
theorem tensor_qutrit_werner_psd (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((tensorQutritWerner (ι := ι) t).map Complex.ofReal).PosSemidef := by
  classical
  let M := (qutritWernerState t).map Complex.ofReal
  let K (J : Finset ι) : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
    Matrix.of fun a b => ∏ i ∈ J, M (a.1 i,a.2 i) (b.1 i,b.2 i)
  have hM : M.PosSemidef := werner_physical_singleton_psd t ht0 ht1
  have hK (J : Finset ι) : (K J).PosSemidef := by
    induction J using Finset.induction_on with
    | empty =>
      have hEq : K ∅ = Matrix.vecMulVec (fun _ : QutritBipartiteIndex ι => (1 : ℂ))
          (star (fun _ : QutritBipartiteIndex ι => (1 : ℂ))) := by
        ext a b
        simp [K, Matrix.vecMulVec_apply]
      rw [hEq]
      exact Matrix.posSemidef_vecMulVec_self_star _
    | @insert i J hi ih =>
      let f (a : QutritBipartiteIndex ι) : FixedWernerPair := (a.1 i,a.2 i)
      have hEq : K (insert i J) = (M.submatrix f f).hadamard (K J) := by
        ext a b
        simp [K, f, Finset.prod_insert hi, Matrix.hadamard_apply]
      rw [hEq]
      exact (hM.submatrix f).hadamard ih
  have hEq : (tensorQutritWerner (ι := ι) t).map Complex.ofReal = K Finset.univ := by
    ext a b
    simp [tensorQutritWerner, K, M, Matrix.map_apply, Complex.ofReal_prod]
  rw [hEq]
  exact hK _

set_option maxHeartbeats 900000 in
private theorem werner_site_split_corner_entries (J : Matrix FixedWernerPair FixedWernerPair ℂ) :
    wernerMatched J wernerSiteSplitCorner =
      J (1,2) (1,2)+J (2,1) (2,1)-J (1,1) (2,2)-J (2,2) (1,1) := by
  dsimp [wernerMatched]
  norm_num [wernerSiteSplitCorner, wernerSiteBasisOuter, wernerSiteOuter,
    wernerSiteMatchedPair, wernerSitePair, wernerSiteBasis, Matrix.add_apply, Matrix.sub_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring


private theorem werner_site_gram_entry (t : ℝ) (C : NPT.Op (Unit ⊕ ι) 3)
    (p q : FixedWernerPair) :
    ((wernerSiteColumns C)ᴴ * wernerTemporalKernel ι t * wernerSiteColumns C) p q =
      star (fun a => wernerSiteColumns C a p) ⬝ᵥ
        (wernerTemporalKernel ι t *ᵥ (fun a => wernerSiteColumns C a q)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private noncomputable def wernerSitePhysicalGram (t : ℝ)
    (x y : QutritBipartiteIndex ι → ℂ) : ℂ :=
  star x ⬝ᵥ (((tensorQutritWerner (ι := ι) t).map Complex.ofReal) *ᵥ y)

private theorem werner_site_pt_product_gram (t : ℝ)
    (u v x y : NPT.Idx ι 3 → ℂ) :
    star (fun p : QutritBipartiteIndex ι => u p.1 * v p.2) ⬝ᵥ
        (wernerTemporalKernel ι t *ᵥ (fun p => x p.1 * y p.2)) =
      wernerSitePhysicalGram t (fun p => u p.1 * star (y p.2))
        (fun p => x p.1 * star (v p.2)) := by
  let f (p q : QutritBipartiteIndex ι) : ℂ :=
    star (u p.1 * star (y p.2)) * (tensorQutritWerner (ι := ι) t p q : ℂ) *
      (x q.1 * star (v q.2))
  let flip : (QutritBipartiteIndex ι × QutritBipartiteIndex ι) ≃
      (QutritBipartiteIndex ι × QutritBipartiteIndex ι) :=
    { toFun := fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2))
      invFun := fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p : QutritBipartiteIndex ι, ∑ q : QutritBipartiteIndex ι,
        f (p.1,q.2) (q.1,p.2) := by
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum,
        wernerTemporalKernel, Matrix.map_apply, tensorWernerPartialTranspose, Matrix.of_apply,
        f, star_mul, star_star]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    _ = ∑ z : QutritBipartiteIndex ι × QutritBipartiteIndex ι,
        f (z.1.1,z.2.2) (z.2.1,z.1.2) :=
      (Fintype.sum_prod_type (fun z : QutritBipartiteIndex ι × QutritBipartiteIndex ι =>
        f (z.1.1,z.2.2) (z.2.1,z.1.2))).symm
    _ = ∑ z : QutritBipartiteIndex ι × QutritBipartiteIndex ι, f z.1 z.2 :=
      Fintype.sum_equiv flip _ _ (by intro p; rfl)
    _ = ∑ p : QutritBipartiteIndex ι, ∑ q, f p q :=
      Fintype.sum_prod_type (fun z : QutritBipartiteIndex ι × QutritBipartiteIndex ι => f z.1 z.2)
    _ = _ := by
      simp only [wernerSitePhysicalGram, Matrix.mulVec, dotProduct, Pi.star_apply,
        Finset.mul_sum, Matrix.map_apply, f]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private theorem werner_site_split_gram_entry (t : ℝ) (C : NPT.Op (Unit ⊕ ι) 3)
    (u v : Fin 3 → NPT.Idx ι 3 → ℂ)
    (hSlice : ∀ i j a b, i ≠ 0 →
      C (wernerSiteInsert i a) (wernerSiteInsert j b) = u i a * v j b)
    (i j k l : Fin 3) (hi : i ≠ 0) (hk : k ≠ 0) :
    ((wernerSiteColumns C)ᴴ * wernerTemporalKernel ι t * wernerSiteColumns C)
      (i,j) (k,l) =
        star (fun p : QutritBipartiteIndex ι => u i p.1 * star (v l p.2)) ⬝ᵥ
          (((tensorQutritWerner (ι := ι) t).map Complex.ofReal) *ᵥ
            (fun p : QutritBipartiteIndex ι => u k p.1 * star (v j p.2))) := by
  rw [werner_site_gram_entry]
  simp only [wernerSiteColumns, Matrix.of_apply, hSlice _ _ _ _ hi, hSlice _ _ _ _ hk]
  exact werner_site_pt_product_gram t (u i) (v j) (u k) (v l)

/-- In matched coordinates a product first Alice factor leaves a single
dyad on labels 1 and 2. The corner sign is then a physical expectation. -/
theorem werner_site_split_corner_pullback (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (C : NPT.Op (Unit ⊕ ι) 3) (u v : Fin 3 → NPT.Idx ι 3 → ℂ)
    (hSlice : ∀ i j a b, i ≠ 0 →
      C (wernerSiteInsert i a) (wernerSiteInsert j b) = u i a * v j b) :
    0 ≤ wernerSiteSplitCornerValue t C := by
  let x (p : QutritBipartiteIndex ι) := u 1 p.1 * star (v 2 p.2)
  let y (p : QutritBipartiteIndex ι) := u 2 p.1 * star (v 1 p.2)
  let K := (tensorQutritWerner (ι := ι) t).map Complex.ofReal
  have h := (tensor_qutrit_werner_psd (ι := ι) t ht0 ht1).dotProduct_mulVec_nonneg (x-y)
  change 0 ≤ (star (x-y) ⬝ᵥ (K *ᵥ (x-y))) at h
  have hRe := (Complex.nonneg_iff.mp h).1
  simp only [wernerSiteSplitCornerValue, werner_site_split_corner_entries]
  rw [werner_site_split_gram_entry t C u v hSlice 1 2 1 2 (by decide) (by decide),
      werner_site_split_gram_entry t C u v hSlice 2 1 2 1 (by decide) (by decide),
      werner_site_split_gram_entry t C u v hSlice 1 1 2 2 (by decide) (by decide),
      werner_site_split_gram_entry t C u v hSlice 2 2 1 1 (by decide) (by decide)]
  change 0 ≤ ((star x ⬝ᵥ (K *ᵥ x))+(star y ⬝ᵥ (K *ᵥ y))-
      (star x ⬝ᵥ (K *ᵥ y))-(star y ⬝ᵥ (K *ᵥ x))).re
  simp only [star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    Complex.add_re, Complex.sub_re] at hRe ⊢
  linarith only [hRe]

/-- One split Schmidt direction removes the matched singleton at the
fixed Werner parameter, using only the rank-two inequality on the tail. -/
theorem werner_fixed_split_singleton_nonneg
    (hTail : NPT.EP ι 3 fixedWernerParameter) (C : NPT.Op (Unit ⊕ ι) 3)
    (hC : NPT.RankLE2 C) (u v : Fin 3 → NPT.Idx ι 3 → ℂ)
    (hSlice : ∀ i j a b, i ≠ 0 →
      C (wernerSiteInsert i a) (wernerSiteInsert j b) = u i a * v j b) :
    0 ≤ NPT.q fixedWernerParameter C := by
  have ht0 : 0 ≤ fixedWernerParameter := by norm_num [fixedWernerParameter]
  have ht : fixedWernerParameter ≤ 2/5 := by norm_num [fixedWernerParameter]
  exact werner_site_split_corner_nonneg fixedWernerParameter ht0 ht hTail C hC
    (werner_site_split_corner_pullback fixedWernerParameter ht0 (by linarith only [ht]) C u v hSlice)


/-- The tail vector obtained by taking a singleton wedge of a crossed
Alice and Bob column. The Bob coefficient is conjugated back before
evaluation on the original physical Werner tensor. -/
def wernerSiteCornerWedge (u v : Fin 2 → Fin 3 → NPT.Idx ι 3 → ℂ)
    (r s : Fin 2) (p : QutritBipartiteIndex ι) : ℂ :=
  u r 1 p.1 * star (v s 2 p.2) - u r 2 p.1 * star (v s 1 p.2)

private theorem werner_site_physical_gram_real (t : ℝ) (x : QutritBipartiteIndex ι → ℂ) :
    (wernerSitePhysicalGram t x x).re =
      wernerPhysicalExpectation (tensorQutritWerner t) x := by
  simp only [wernerSitePhysicalGram, wernerPhysicalExpectation, dotProduct,
    Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [starRingEnd_apply, mul_left_comm (star (x p))]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem werner_site_two_dyad_gram (t : ℝ) (C : NPT.Op (Unit ⊕ ι) 3)
    (u v : Fin 2 → Fin 3 → NPT.Idx ι 3 → ℂ)
    (hSlice : ∀ i j a b, C (wernerSiteInsert i a) (wernerSiteInsert j b) =
      u 0 i a * v 0 j b + u 1 i a * v 1 j b)
    (i j k l : Fin 3) :
    ((wernerSiteColumns C)ᴴ * wernerTemporalKernel ι t * wernerSiteColumns C) (i,j) (k,l) =
      ∑ r : Fin 2, ∑ s : Fin 2, wernerSitePhysicalGram t
        (fun p => u r i p.1 * star (v s l p.2))
        (fun p => u s k p.1 * star (v r j p.2)) := by
  rw [werner_site_gram_entry]
  simp only [wernerSiteColumns, Matrix.of_apply, hSlice, Fin.sum_univ_two]
  change star ((fun p : QutritBipartiteIndex ι => u 0 i p.1 * v 0 j p.2) +
      (fun p => u 1 i p.1 * v 1 j p.2)) ⬝ᵥ
    (wernerTemporalKernel ι t *ᵥ
      ((fun p : QutritBipartiteIndex ι => u 0 k p.1 * v 0 l p.2) +
        fun p => u 1 k p.1 * v 1 l p.2)) = _
  simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    werner_site_pt_product_gram]
  ring

/-- The complementary corner for an arbitrary two-dyad matrix is a
difference of original Werner energies on the logical singlet and
triplet vectors. No assumption about split columns is needed. -/
theorem werner_site_two_dyad_corner_energy (t : ℝ) (C : NPT.Op (Unit ⊕ ι) 3)
    (u v : Fin 2 → Fin 3 → NPT.Idx ι 3 → ℂ)
    (hSlice : ∀ i j a b, C (wernerSiteInsert i a) (wernerSiteInsert j b) =
      u 0 i a * v 0 j b + u 1 i a * v 1 j b) :
    let E := wernerPhysicalExpectation (tensorQutritWerner (ι := ι) t)
    let z := wernerSiteCornerWedge u v
    2*wernerSiteSplitCornerValue t C =
      2*E (z 0 0)+2*E (z 1 1)+E (z 0 1+z 1 0)-E (z 0 1-z 1 0) := by
  dsimp only
  simp only [wernerSiteSplitCornerValue, werner_site_split_corner_entries,
    werner_site_two_dyad_gram t C u v hSlice, Fin.sum_univ_two, ← werner_site_physical_gram_real]
  have hz (r s : Fin 2) :
      wernerSiteCornerWedge u v r s =
        (fun p : QutritBipartiteIndex ι => u r 1 p.1 * star (v s 2 p.2)) -
          (fun p => u r 2 p.1 * star (v s 1 p.2)) := rfl
  simp only [hz, wernerSitePhysicalGram, star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re]
  ring

/-- A comparison of the original Werner energies on the tail removes
the singleton for the genuine two-column physical witness. -/
theorem werner_fixed_singleton_corner_energy_nonneg
    (hTail : NPT.EP ι 3 fixedWernerParameter) (C : NPT.Op (Unit ⊕ ι) 3)
    (hC : NPT.RankLE2 C) (u v : Fin 2 → Fin 3 → NPT.Idx ι 3 → ℂ)
    (hSlice : ∀ i j a b, C (wernerSiteInsert i a) (wernerSiteInsert j b) =
      u 0 i a * v 0 j b + u 1 i a * v 1 j b)
    (hBalance :
      let E := wernerPhysicalExpectation (tensorQutritWerner (ι := ι) fixedWernerParameter)
      let z := wernerSiteCornerWedge u v
      E (z 0 1-z 1 0) ≤ 2*E (z 0 0)+2*E (z 1 1)+E (z 0 1+z 1 0)) :
    0 ≤ NPT.q fixedWernerParameter C := by
  have ht0 : 0 ≤ fixedWernerParameter := by norm_num [fixedWernerParameter]
  have ht : fixedWernerParameter ≤ 2/5 := by norm_num [fixedWernerParameter]
  have hCorner := werner_site_two_dyad_corner_energy fixedWernerParameter C u v hSlice
  dsimp only at hBalance hCorner
  exact werner_site_split_corner_nonneg fixedWernerParameter ht0 ht hTail C hC
    (by linarith only [hBalance,hCorner])


/-- Identical crossed wedges cancel the logical singlet energy. -/
theorem werner_fixed_singleton_equal_wedges_nonneg
    (hTail : NPT.EP ι 3 fixedWernerParameter) (C : NPT.Op (Unit ⊕ ι) 3)
    (hC : NPT.RankLE2 C) (u v : Fin 2 → Fin 3 → NPT.Idx ι 3 → ℂ)
    (hSlice : ∀ i j a b, C (wernerSiteInsert i a) (wernerSiteInsert j b) =
      u 0 i a * v 0 j b + u 1 i a * v 1 j b)
    (hEq : wernerSiteCornerWedge u v 0 1 = wernerSiteCornerWedge u v 1 0) :
    0 ≤ NPT.q fixedWernerParameter C := by
  apply werner_fixed_singleton_corner_energy_nonneg hTail C hC u v hSlice
  let E := wernerPhysicalExpectation (tensorQutritWerner (ι := ι) fixedWernerParameter)
  let z := wernerSiteCornerWedge u v
  change E (z 0 1-z 1 0) ≤ 2*E (z 0 0)+2*E (z 1 1)+E (z 0 1+z 1 0)
  have hPhysical := tensor_qutrit_werner_psd (ι := ι) fixedWernerParameter
    (by norm_num [fixedWernerParameter]) (by norm_num [fixedWernerParameter])
  have hE (a : QutritBipartiteIndex ι → ℂ) : 0 ≤ E a := by
    change 0 ≤ wernerPhysicalExpectation _ a
    rw [← werner_site_physical_gram_real]
    exact (Complex.nonneg_iff.mp (hPhysical.dotProduct_mulVec_nonneg a)).1
  have hZero : E 0 = 0 := by simp [E,wernerPhysicalExpectation]
  have hz : z 0 1 = z 1 0 := hEq
  rw [hz, sub_self, hZero]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hE _))
    (mul_nonneg (by norm_num) (hE _))) (hE _)


/-- After a common phase rotation, eigenvalues with imaginary parts
of the same sign give a nonnegative antisymmetric swap coefficient. -/
theorem werner_swap_corner_weight_nonneg (k : ℝ) (hk : 0 ≤ k) (a b : ℂ)
    (hab : 0 ≤ a.im*b.im) :
    0 ≤ (1+k^2)*Complex.normSq (a+b)-8*k*(a*b).re := by
  have hGap : 0 ≤ Complex.normSq (a+b)-4*(a*b).re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re]
    nlinarith only [sq_nonneg (a.re-b.re), sq_nonneg (a.im+b.im), hab]
  have hCoeff := mul_nonneg (sq_nonneg (k-1)) (Complex.normSq_nonneg (a+b))
  have hScaled := mul_nonneg (show 0 ≤ 2*k by positivity) hGap
  nlinarith only [hCoeff,hScaled]

end SiteTrace

section MatchedRayMargin

set_option maxHeartbeats 1000000 in
private theorem matched_ray_frame_tail_value (t u : ℝ) (hu : 0<9-3*u)
    (C : NPT.Op (Unit ⊕ ι) 3)
    (w : WernerMatchedRayFrameLabel → ℝ)
    (f g : WernerMatchedRayFrameLabel → Fin 3 → ℂ)
    (hframe : wernerMatchedRayKernel t =
      ∑ j, w j • vecMulVec (fun p : FixedWernerPair => f j p.1*g j p.2)
        (star (fun p : FixedWernerPair => f j p.1*g j p.2))) :
    ∑ j, w j*NPT.q u (wernerSiteProductContraction C (star (f j)) (star (g j))) =
      wernerSiteSliceSum u C-t*NPT.q u (wernerSiteWeightedTrace (fun _ => 1) C)+
        (3*t-1)/(1-2*t)*NPT.q u (wernerSiteSlice C (0,0)) := by
  let P := wernerSiteColumns C
  let F := wernerMatched (Pᴴ * wernerTemporalKernel ι u * P)
  let d := (9-3*u)^Fintype.card ι
  have hd : 0<d := pow_pos hu _
  have hK : wernerTemporalKernel ι u =
      (tensorWernerPartialTranspose (tensorQutritWerner u)).map Complex.ofReal := rfl
  have hi : (F 1).re = wernerSiteSliceSum u C/d := werner_site_identity_value u C
  have hb : (F (wernerSiteOuter (wernerSiteTraceLabel fun _ => 1))).re =
      NPT.q u (wernerSiteWeightedTrace (fun _ => 1) C)/d := werner_site_trace_value u C _
  have hr : (F (wernerSiteBasisOuter (0,0))).re = NPT.q u (wernerSiteSlice C (0,0))/d := by
    change (F (wernerSiteOuter fun p => wernerSiteBasis 0 p.1*wernerSiteBasis 0 p.2)).re = _
    dsimp only [F,P]
    rw [werner_matched_outer,hK,werner_cut_congruence_expectation,werner_site_select_basis C (0,0)]
    exact tensor_werner_expectation_eq_q u (wernerSiteSlice C (0,0))
  have he (j : WernerMatchedRayFrameLabel) :
      (F (vecMulVec (fun p : FixedWernerPair => f j p.1*g j p.2)
        (star (fun p : FixedWernerPair => f j p.1*g j p.2)))).re =
        NPT.q u (wernerSiteProductContraction C (star (f j)) (star (g j)))/d := by
    rw [show vecMulVec (fun p : FixedWernerPair => f j p.1*g j p.2)
        (star (fun p : FixedWernerPair => f j p.1*g j p.2)) =
        wernerSiteOuter (fun p : FixedWernerPair => star (f j) p.1*star (g j) p.2) by
      ext p q
      change (f j p.1*g j p.2)*star (f j q.1*g j q.2) =
        star (star (f j) p.1*star (g j) p.2)*(star (f j) q.1*star (g j) q.2)
      simp [star_mul,mul_comm]]
    dsimp only [F,P]
    rw [werner_matched_outer,hK,werner_cut_congruence_expectation]
    let D := wernerSiteProductContraction C (star (f j)) (star (g j))
    change wernerPhysicalExpectation (tensorWernerPartialTranspose (tensorQutritWerner u))
      (fun p => D p.1 p.2) = NPT.q u D/d
    exact tensor_werner_expectation_eq_q u D
  change wernerMatchedRayKernel t = ∑ j, (w j : ℂ) •
    vecMulVec (fun p : FixedWernerPair => f j p.1*g j p.2)
      (star (fun p : FixedWernerPair => f j p.1*g j p.2)) at hframe
  have h := congrArg (fun M => (F M).re) hframe
  have hM : wernerMatchedRayKernel t =
      1-(t:ℂ) • wernerSiteOuter (wernerSiteTraceLabel fun _ => 1)+
        (((3*t-1)/(1-2*t):ℝ):ℂ) • wernerSiteBasisOuter (0,0) := rfl
  simp only [hM,map_add,map_sub,map_smul,map_sum,
    Complex.add_re,Complex.sub_re,Complex.re_sum,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he,hi,hb,hr] at h
  simp only [← mul_div_assoc,← Finset.sum_div,← sub_div,← add_div] at h
  exact ((div_left_inj' hd.ne').mp h).symm

/-- The head repair parameter and the signed tail parameter are
independent. The same physical contractions work at either parameter. -/
theorem werner_site_matched_ray_mixed_completion (r t : ℝ)
    (hr : 1/3≤r) (hr' : r≤3/8) (hden : 0<9-3*t) (hTail : NPT.EP ι 3 t)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    0≤wernerSiteSliceSum t C-r*NPT.q t (wernerSiteWeightedTrace (fun _ => 1) C)+
      (3*r-1)/(1-2*r)*NPT.q t (wernerSiteSlice C (0,0)) := by
  obtain ⟨w,f,g,hw,hframe⟩ := werner_matched_ray_product_frame r hr hr'
  rw [← matched_ray_frame_tail_value r t hden C w f g hframe]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j)
    (hTail _ (werner_site_product_contraction_rank_two C hC _ _))

/-- The one-ray repair transports a uniform tail inequality by applying
it separately to the rank-two contraction of each product outcome. -/
theorem werner_site_matched_ray_tail_margin (t u b : ℝ)
    (ht : 1/3≤t) (ht' : t≤3/8) (hu : 0<9-3*u)
    (hTail : ∀ X : NPT.Op ι 3, NPT.RankLE2 X → b*NPT.q u X ≤ NPT.q t X)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    let δ := (3*t-1)/(1-2*t)
    b*(wernerSiteSliceSum u C-t*NPT.q u (wernerSiteWeightedTrace (fun _ => 1) C)+
      δ*NPT.q u (wernerSiteSlice C (0,0))) ≤
    NPT.q t C+δ*NPT.q t (wernerSiteSlice C (0,0)) := by
  obtain ⟨w,f,g,hw,hframe⟩ := werner_matched_ray_product_frame t ht ht'
  have hden : 0<9-3*t := by linarith only [ht']
  dsimp only
  rw [werner_site_quadratic_split t hden C,← matched_ray_frame_tail_value t t hden C w f g hframe,
    ← matched_ray_frame_tail_value t u hu C w f g hframe,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left
    (hTail _ (werner_site_product_contraction_rank_two C hC _ _)) (hw j)

theorem werner_q_zero_eq_frob (X : NPT.Op ι 3) : NPT.q 0 X=NPT.frobSq X := by
  unfold NPT.q
  rw [Finset.sum_eq_single (∅ : Finset ι)]
  · simp [NPT.ptrace_empty]
  · intro J _ hJ
    have hJ' : J.card≠0 := fun h => hJ (Finset.card_eq_zero.mp h)
    simp [zero_pow hJ']
  · simp

private theorem matched_ray_slice_frob_sum (C : NPT.Op (Unit ⊕ ι) 3) :
    wernerSiteSliceSum 0 C=NPT.frobSq C := by
  simp only [wernerSiteSliceSum,werner_q_zero_eq_frob,NPT.frobSq]
  change (∑ p : FixedWernerPair, ∑ a : NPT.Idx ι 3, ∑ b : NPT.Idx ι 3,
    Complex.normSq (C (wernerSiteInsert p.1 a) (wernerSiteInsert p.2 b)))=_
  let F (a : QutritBipartiteIndex (Unit ⊕ ι)) := Complex.normSq (C a.1 a.2)
  let e : QutritBipartiteIndex (Unit ⊕ ι) ≃ FixedWernerPair × QutritBipartiteIndex ι :=
    wernerSiteEquiv
  have h := Equiv.sum_comp e.symm F
  change (∑ p : FixedWernerPair × QutritBipartiteIndex ι,
    Complex.normSq (C (wernerSiteInsert p.1.1 p.2.1) (wernerSiteInsert p.1.2 p.2.2))) =
      (∑ p : QutritBipartiteIndex (Unit ⊕ ι), Complex.normSq (C p.1 p.2)) at h
  simpa only [Fintype.sum_prod_type] using h

/-- Each fixed-basis tail contraction leaves a three-by-three matrix
of rank at most two at the distinguished site. -/
theorem werner_site_identity_tail_trace_bound
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    NPT.q 0 (wernerSiteWeightedTrace (fun _ => 1) C) ≤ 2*NPT.frobSq C := by
  rw [← matched_ray_slice_frob_sum C]
  simp only [wernerSiteSliceSum,werner_q_zero_eq_frob,NPT.frobSq,
    werner_site_weighted_trace_apply,mul_one,Fintype.sum_prod_type]
  have hsum (f : Fin 3 → Fin 3 → NPT.Idx ι 3 → NPT.Idx ι 3 → ℝ) :
      (∑ i, ∑ j, ∑ a, ∑ b, f i j a b)=∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    calc
      _ = ∑ p : Fin 3 × Fin 3, ∑ q : NPT.Idx ι 3 × NPT.Idx ι 3, f p.1 p.2 q.1 q.2 := by
        simp only [Fintype.sum_prod_type]
      _ = ∑ q : NPT.Idx ι 3 × NPT.Idx ι 3, ∑ p : Fin 3 × Fin 3, f p.1 p.2 q.1 q.2 :=
        Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [hsum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  let M : Matrix (Fin 3) (Fin 3) ℂ := C.submatrix (fun i => wernerSiteInsert i a)
    (fun j => wernerSiteInsert j b)
  have hM : ∃ A B : Matrix (Fin 3) (Fin 2) ℂ, M=A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix (fun i => wernerSiteInsert i a) id,
      B.submatrix (fun j => wernerSiteInsert j b) id,rfl⟩
  exact werner_rank_two_trace_bound M hM

/-- A Frobenius floor on the signed tail implies a quantitative
strict reserve for the repaired test across the original rank-two cut. -/
theorem werner_site_matched_ray_frob_margin
    (t b : ℝ) (ht : 1/3≤t) (ht' : t≤3/8) (hb : 0≤b)
    (hTail : ∀ X : NPT.Op ι 3, NPT.RankLE2 X → b*NPT.frobSq X ≤ NPT.q t X)
    (C : NPT.Op (Unit ⊕ ι) 3) (hC : NPT.RankLE2 C) :
    b*(1-2*t)*NPT.frobSq C ≤
      NPT.q t C+(3*t-1)/(1-2*t)*NPT.q t (wernerSiteSlice C (0,0)) := by
  have h := werner_site_matched_ray_tail_margin t 0 b ht ht' (by norm_num)
    (fun X hX => by rw [werner_q_zero_eq_frob]; exact hTail X hX) C hC
  dsimp only at h
  rw [matched_ray_slice_frob_sum C] at h
  have hB := werner_site_identity_tail_trace_bound C hC
  have ht₀ : 0≤t := by linarith only [ht]
  have hδ : 0≤(3*t-1)/(1-2*t) := div_nonneg
    (by linarith only [ht]) (by linarith only [ht'])
  have hC₀ : 0≤NPT.q 0 (wernerSiteSlice C (0,0)) := by
    rw [werner_q_zero_eq_frob]
    exact NPT.frobSq_nonneg _
  rw [mul_assoc b]
  apply le_trans (mul_le_mul_of_nonneg_left _ hb) h
  nlinarith only [mul_le_mul_of_nonneg_left hB ht₀,mul_nonneg hδ hC₀]

end MatchedRayMargin

end WernerNPT
