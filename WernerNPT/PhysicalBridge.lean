import WernerNPT.FixedCandidate
import WernerNPT.PermutationWitness

open scoped BigOperators

namespace WernerNPT

abbrev QutritBipartiteIndex (ι : Type*) := NPT.Idx ι 3 × NPT.Idx ι 3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def clearSites (J : Finset ι) (x : NPT.Idx ι 3) : NPT.Idx ι 3 :=
  fun i => if i ∈ J then 0 else x i

private def traceLabel (J : Finset ι) (a : QutritBipartiteIndex ι) :
    QutritBipartiteIndex ι :=
  (clearSites J a.1, clearSites J a.2)

private def traceMatch (J : Finset ι) (a : QutritBipartiteIndex ι) : Prop :=
  ∀ i ∈ J, a.1 i = a.2 i

private noncomputable def traceMask (J : Finset ι) (a b : QutritBipartiteIndex ι) : ℝ := by
  classical
  exact if traceMatch J a ∧ traceMatch J b ∧ traceLabel J a = traceLabel J b then 1 else 0

private noncomputable def labeledEntry (J : Finset ι) (C : NPT.Op ι 3)
    (s a : QutritBipartiteIndex ι) : ℂ := by
  classical
  exact if traceMatch J a ∧ traceLabel J a = s then C a.1 a.2 else 0

omit [Fintype ι] in
private theorem clear_zero (J : Finset ι) (x : NPT.Idx ι 3) :
    NPT.ZeroOn J (clearSites J x) := by
  intro i hi
  simp [clearSites, hi]

omit [Fintype ι] in
private theorem clear_eq_of_zero {J : Finset ι} {x : NPT.Idx ι 3}
    (hx : NPT.ZeroOn J x) : clearSites J x = x := by
  funext i
  by_cases hi : i ∈ J
  · simp [clearSites, hi, hx i hi]
  · simp [clearSites, hi]

omit [Fintype ι] in
private theorem clear_upd (J : Finset ι) (x : NPT.Idx ι 3) (z : J → Fin 3) :
    clearSites J (NPT.upd J x z) = clearSites J x := by
  funext i
  by_cases hi : i ∈ J <;> simp [clearSites, NPT.upd, hi]

private theorem labeled_sum (J : Finset ι) (C : NPT.Op ι 3)
    (s : QutritBipartiteIndex ι) :
    (∑ a, labeledEntry J C s a) = NPT.ptrace J C s.1 s.2 := by
  classical
  by_cases hs : NPT.ZeroOn J s.1 ∧ NPT.ZeroOn J s.2
  · rw [NPT.ptrace_apply_pos hs]
    unfold labeledEntry
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun z _ => (NPT.upd J s.1 z, NPT.upd J s.2 z)) ?_ ?_ ?_ ?_
    · intro z _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i hi
        simp [NPT.upd, hi]
      · exact Prod.ext ((clear_upd J s.1 z).trans (clear_eq_of_zero hs.1))
          ((clear_upd J s.2 z).trans (clear_eq_of_zero hs.2))
    · intro z _ w _ he
      funext i
      have h := congrFun (congrArg Prod.fst he) i.1
      simpa [NPT.upd, i.2] using h
    · intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨hm, hl⟩
      refine ⟨fun i => a.1 i, Finset.mem_univ _, ?_⟩
      have hl₁ := congrArg Prod.fst hl
      have hl₂ := congrArg Prod.snd hl
      apply Prod.ext
      · funext i
        by_cases hi : i ∈ J
        · simp [NPT.upd, hi]
        · have h := congrFun hl₁ i
          simpa [traceLabel, clearSites, NPT.upd, hi] using h.symm
      · funext i
        by_cases hi : i ∈ J
        · simp [NPT.upd, hi, hm i hi]
        · have h := congrFun hl₂ i
          simpa [traceLabel, clearSites, NPT.upd, hi] using h.symm
    · intro z hz
      rfl
  · rw [NPT.ptrace_apply_neg hs]
    apply Finset.sum_eq_zero
    intro a _
    have hne : traceLabel J a ≠ s := by
      intro he
      apply hs
      rw [← he]
      exact ⟨clear_zero J a.1, clear_zero J a.2⟩
    simp [labeledEntry, hne]

private theorem trace_mask_expansion (J : Finset ι) (C : NPT.Op ι 3)
    (a b : QutritBipartiteIndex ι) :
    traceMask J a b * (starRingEnd ℂ (C a.1 a.2) * C b.1 b.2).re =
      ∑ s, (starRingEnd ℂ (labeledEntry J C s a) * labeledEntry J C s b).re := by
  classical
  rw [Finset.sum_eq_single (traceLabel J a)]
  · by_cases ha : traceMatch J a
    · by_cases hb : traceMatch J b
      · by_cases h : traceLabel J a = traceLabel J b
        · simp [traceMask, labeledEntry, ha, hb, h]
        · simp [traceMask, labeledEntry, ha, hb, h, Ne.symm h]
      · simp [traceMask, labeledEntry, ha, hb]
    · simp [traceMask, labeledEntry, ha]
  · intro s _ hs
    simp [labeledEntry, Ne.symm hs]
  · simp

private theorem trace_mask_quadratic (J : Finset ι) (C : NPT.Op ι 3) :
    (∑ a, ∑ b, traceMask J a b * (starRingEnd ℂ (C a.1 a.2) * C b.1 b.2).re) =
      NPT.frobSq (NPT.ptrace J C) := by
  classical
  simp_rw [trace_mask_expansion]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hgroups : NPT.frobSq (NPT.ptrace J C) =
      ∑ s : QutritBipartiteIndex ι, Complex.normSq (NPT.ptrace J C s.1 s.2) := by
    unfold NPT.frobSq
    exact (Fintype.sum_prod_type (fun s : QutritBipartiteIndex ι =>
      Complex.normSq (NPT.ptrace J C s.1 s.2))).symm
  rw [hgroups]
  apply Finset.sum_congr rfl
  intro s _
  rw [← labeled_sum J C s]
  have hn := congrArg Complex.re
    (Complex.normSq_eq_conj_mul_self (z := ∑ a, labeledEntry J C s a))
  rw [Complex.ofReal_re] at hn
  rw [hn]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_comm

private theorem indicator_prod {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∏ i ∈ s, if p i then (1 : ℝ) else 0) =
      if ∀ i ∈ s, p i then 1 else 0 := by
  classical
  by_cases hs : ∀ i ∈ s, p i
  · rw [ite_eq_left hs]
    exact Finset.prod_eq_one (fun i hi => ite_eq_left (hs i hi))
  · rw [ite_eq_right hs]
    push Not at hs
    obtain ⟨i, hi, hn⟩ := hs
    exact Finset.prod_eq_zero hi (ite_eq_right hn)

private theorem trace_labels_iff (J : Finset ι) (a b : QutritBipartiteIndex ι) :
    (∀ i ∈ Finset.univ \ J, a.1 i = b.1 i ∧ a.2 i = b.2 i) ↔
      traceLabel J a = traceLabel J b := by
  constructor
  · intro h
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ J
      · simp [traceLabel, clearSites, hi]
      · simpa [traceLabel, clearSites, hi] using
          (h i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)).1
    · funext i
      by_cases hi : i ∈ J
      · simp [traceLabel, clearSites, hi]
      · simpa [traceLabel, clearSites, hi] using
          (h i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)).2
  · intro h i hi
    have hn := (Finset.mem_sdiff.mp hi).2
    exact ⟨by simpa [traceLabel, clearSites, hn] using congrFun (congrArg Prod.fst h) i,
      by simpa [traceLabel, clearSites, hn] using congrFun (congrArg Prod.snd h) i⟩

private theorem marker_trace_mask (J : Finset ι) (a b : QutritBipartiteIndex ι) :
    (∏ i ∈ J, if a.1 i = a.2 i ∧ b.1 i = b.2 i then (1 : ℝ) else 0) *
        (∏ i ∈ Finset.univ \ J, if a.1 i = b.1 i ∧ a.2 i = b.2 i then (1 : ℝ) else 0) =
      traceMask J a b := by
  classical
  rw [indicator_prod, indicator_prod]
  have h : (∀ i ∈ J, a.1 i = a.2 i ∧ b.1 i = b.2 i) ↔
      traceMatch J a ∧ traceMatch J b := by
    exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  simp only [h, trace_labels_iff]
  by_cases hm : traceMatch J a ∧ traceMatch J b <;>
    by_cases hl : traceLabel J a = traceLabel J b <;> simp [traceMask, ← and_assoc, hm, hl]

private theorem tensor_kernel_expansion (t : ℝ) (a b : QutritBipartiteIndex ι) :
    (∏ i, oneCopyCoefficient t (a.1 i) (a.2 i) (b.1 i) (b.2 i)) =
      ∑ J : Finset ι, (-t)^J.card * traceMask J a b := by
  classical
  have h : (Finset.univ : Finset ι).powerset = Finset.univ := by
    ext J
    simp
  rw [marker_tensor_expansion, h]
  simp_rw [mul_assoc, marker_trace_mask]

/-- Tensor product of the normalized qutrit Werner matrix in paired
Alice and Bob multi-index coordinates. -/
noncomputable def tensorQutritWerner (t : ℝ) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℝ :=
  Matrix.of fun a b => ∏ i, qutritWernerState t (a.1 i, a.2 i) (b.1 i, b.2 i)

/-- Partial transpose across all of Bob's qutrits. -/
def tensorWernerPartialTranspose {R : Type*}
    (K : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) R) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) R :=
  Matrix.of fun a b => K (a.1,b.2) (b.1,a.2)

/-- Quadratic expectation on a complex vector of a real matrix. -/
noncomputable def wernerPhysicalExpectation
    (K : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℝ)
    (ψ : QutritBipartiteIndex ι → ℂ) : ℝ :=
  ∑ a, ∑ b, K a b * (starRingEnd ℂ (ψ a) * ψ b).re

omit [DecidableEq ι] in
/-- Entrywise unnormalized tensor kernel and its positive state normalization. -/
theorem tensor_pt_entry (t : ℝ) (a b : QutritBipartiteIndex ι) :
    tensorWernerPartialTranspose (tensorQutritWerner t) a b =
      (∏ i, oneCopyCoefficient t (a.1 i) (a.2 i) (b.1 i) (b.2 i)) /
        (9-3*t)^Fintype.card ι := by
  simp only [tensorWernerPartialTranspose, tensorQutritWerner, qutritWernerState, Matrix.of_apply]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h₁ : a.1 i = b.1 i ∧ a.2 i = b.2 i <;>
    by_cases h₂ : a.1 i = a.2 i ∧ b.1 i = b.2 i <;>
    simp [oneCopyCoefficient, Prod.mk.injEq, eq_comm, h₁, h₂] at *

/-- The physical expectation is exactly the partial-trace quadratic form,
including the positive normalization of every copy of the state. -/
theorem tensor_werner_expectation_eq_q (t : ℝ) (C : NPT.Op ι 3) :
    wernerPhysicalExpectation (tensorWernerPartialTranspose (tensorQutritWerner t))
      (fun a => C a.1 a.2) = NPT.q t C / (9-3*t)^Fintype.card ι := by
  classical
  unfold wernerPhysicalExpectation
  simp_rw [tensor_pt_entry, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  simp_rw [tensor_kernel_expansion, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  unfold NPT.q
  apply Finset.sum_congr rfl
  intro J _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [trace_mask_quadratic]

/-- A sum of at most two product vectors across Alice and Bob. -/
def HasTwoProductTerms (ψ : QutritBipartiteIndex ι → ℂ) : Prop :=
  ∃ u v : NPT.Idx ι 3 → Fin 2 → ℂ,
    ∀ a b, ψ (a,b) = ∑ k, u a k * v b k

/-- Independent local linear maps preserve the two-column factorization,
even when they change the number of physical qutrit registers. -/
theorem two_product_terms_local_linear {κ : Type*}
    {ψ : QutritBipartiteIndex ι → ℂ} (hψ : HasTwoProductTerms ψ)
    (A B : NPT.Idx κ 3 → NPT.Idx ι 3 → ℂ) :
    HasTwoProductTerms (fun a =>
      ∑ x, ∑ y, A a.1 x * B a.2 y * ψ (x,y)) := by
  classical
  obtain ⟨u, v, h⟩ := hψ
  refine ⟨fun a k => ∑ x, A a x * u x k,
    fun b k => ∑ y, B b y * v y k, ?_⟩
  intro a b
  calc
    (∑ x, ∑ y, A a x * B b y * ψ (x,y)) =
        ∑ x, ∑ y, ∑ k, (A a x * u x k) * (B b y * v y k) := by
      simp_rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
        Finset.sum_congr rfl (fun k _ => ?_)))
      ring
    _ = ∑ x, ∑ k, ∑ y, (A a x * u x k) * (B b y * v y k) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ x, ∑ y, (A a x * u x k) * (B b y * v y k) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

omit [Fintype ι] [DecidableEq ι] in
theorem vectorized_two_product_terms_iff (C : NPT.Op ι 3) :
    HasTwoProductTerms (fun a => C a.1 a.2) ↔ NPT.RankLE2 C := by
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨Matrix.of u, Matrix.of (fun b k => star (v b k)), ?_⟩
    ext a b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h a b
  · rintro ⟨A,B,rfl⟩
    refine ⟨A, fun b k => star (B b k), ?_⟩
    intro a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Physical undistillability inequality at every finite copy count. -/
abbrev AllCopyFixedPhysical : Prop :=
  ∀ n (ψ : QutritBipartiteIndex (Fin n) → ℂ), HasTwoProductTerms ψ →
    0 ≤ wernerPhysicalExpectation
      (tensorWernerPartialTranspose (tensorQutritWerner fixedWernerParameter)) ψ

theorem all_copy_fixed_candidate_iff_physical :
    AllCopyFixedCandidate ↔ AllCopyFixedPhysical := by
  have hd : 0 < 9-3*fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  constructor
  · intro h n ψ hψ
    let C : NPT.Op (Fin n) 3 := Matrix.of fun a b => ψ (a,b)
    have he : (fun a : QutritBipartiteIndex (Fin n) => C a.1 a.2) = ψ := by
      funext a
      cases a
      rfl
    have hr : NPT.RankLE2 C := (vectorized_two_product_terms_iff C).1 (he ▸ hψ)
    rw [← he, tensor_werner_expectation_eq_q]
    exact div_nonneg (h n C hr) (pow_nonneg hd.le _)
  · intro h n C hC
    have hg := h n (fun a => C a.1 a.2) ((vectorized_two_product_terms_iff C).2 hC)
    rw [tensor_werner_expectation_eq_q] at hg
    simpa using (le_div_iff₀ (pow_pos hd _)).1 hg


/-- The trace of a real test against a pure state is its physical expectation. -/
theorem werner_pure_trace_expectation
    (K : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℝ)
    (ψ : QutritBipartiteIndex ι → ℂ) :
    ((K.map Complex.ofReal * Matrix.vecMulVec ψ (star ψ)).trace).re =
      wernerPhysicalExpectation K ψ := by
  unfold wernerPhysicalExpectation
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm (ψ b) (star (ψ a))]
  simp [Complex.mul_re]

/-- A verified Schmidt-number-two decomposition of a matrix with
negative trace pairing supplies a genuine negative rank-two witness. -/
theorem negative_fixed_werner_trace_from_rank_two_ensemble
    {κ : Type*} [Fintype κ] (n : ℕ)
    (ψ : κ → QutritBipartiteIndex (Fin n) → ℂ)
    (hrank : ∀ i, HasTwoProductTerms (ψ i))
    (hneg : (((tensorWernerPartialTranspose
        (tensorQutritWerner fixedWernerParameter)).map Complex.ofReal *
          ∑ i, Matrix.vecMulVec (ψ i) (star (ψ i))).trace).re < 0) :
    ∃ C : NPT.Op (Fin n) 3, NPT.RankLE2 C ∧ NPT.q fixedWernerParameter C < 0 := by
  classical
  let K : Matrix (QutritBipartiteIndex (Fin n)) (QutritBipartiteIndex (Fin n)) ℝ :=
    tensorWernerPartialTranspose (tensorQutritWerner fixedWernerParameter)
  change (((K.map Complex.ofReal * ∑ i, Matrix.vecMulVec (ψ i) (star (ψ i))).trace).re < 0)
    at hneg
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    werner_pure_trace_expectation] at hneg
  have h : ∃ i, wernerPhysicalExpectation K (ψ i) < 0 := by
    by_contra! hi
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => hi i)) hneg
  obtain ⟨i, hi⟩ := h
  let C : NPT.Op (Fin n) 3 := Matrix.of fun a b => ψ i (a,b)
  refine ⟨C, (vectorized_two_product_terms_iff C).1 ?_, ?_⟩
  · simpa [C] using hrank i
  · have hp : wernerPhysicalExpectation K (fun a => C a.1 a.2) < 0 := by
      simpa [C] using hi
    dsimp [K] at hp
    rw [tensor_werner_expectation_eq_q] at hp
    have hd : 0 < 9-3*fixedWernerParameter := by
      linarith only [fixed_werner_candidate_parameter_range.2]
    simpa using (div_lt_iff₀ (pow_pos hd _)).1 hp

end WernerNPT
