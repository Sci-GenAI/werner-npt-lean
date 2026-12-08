import WernerNPT.FaisalBellProtocolCore

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT.FaisalCertificate

variable {α β : Type} [Fintype α] [Fintype β]

/-- A physical tensor power with input words grouped by party. -/
noncomputable def grouped (W : Matrix (α × β) (α × β) ℂ)
    (κ : Type) [Fintype κ] : Matrix ((κ → α) × (κ → β)) ((κ → α) × (κ → β)) ℂ :=
  (faisalTensor W Finset.univ).submatrix faisalWordEquiv faisalWordEquiv

theorem grouped_psd {W : Matrix (α × β) (α × β) ℂ} (hW : W.PosSemidef)
    (κ : Type) [Fintype κ] [DecidableEq κ] : (grouped W κ).PosSemidef :=
  (faisal_tensor_psd W hW (Finset.univ : Finset κ)).submatrix faisalWordEquiv

/-- A finite separable two-qubit output of a tensor power of `W`. -/
inductive Reachable (W : Matrix (α × β) (α × β) ℂ) :
    Matrix FaisalQubitPair FaisalQubitPair ℂ → Prop
  | filter {κ ζ : Type} [Fintype κ] [DecidableEq κ] [Fintype ζ]
      (A : ζ → Matrix (κ → α) Bool ℂ) (B : ζ → Matrix (κ → β) Bool ℂ) :
      Reachable W (wernerSeparableCompress (grouped W κ) A B)

variable {W : Matrix (α × β) (α × β) ℂ}

/-- The uniform Bell weight cap on every finite separable output. -/
def BellCap (W : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∀ R : Matrix FaisalQubitPair FaisalQubitPair ℂ, Reachable W R →
    faisalBellWeight R ≤ ((1+Real.sqrt 2)/4)*R.trace.re

/-- The exact equivalence between the physical tensor on the disjoint
union of copies and the two grouped independent states. -/
theorem grouped_sum (W : Matrix (α × β) (α × β) ℂ) {κ ν : Type} [Fintype κ] [Fintype ν] :
    let eA := Equiv.sumArrowEquivProdArrow κ ν α
    let eB := Equiv.sumArrowEquivProdArrow κ ν β
    (grouped W (κ ⊕ ν)).submatrix (eA.symm.prodCongr eB.symm) (eA.symm.prodCongr eB.symm) =
      wernerBipartiteTensor (grouped W κ) (grouped W ν) := by
  dsimp only
  ext i j
  change (∏ k : κ ⊕ ν, W
    (Sum.elim i.1.1 i.1.2 k,Sum.elim i.2.1 i.2.2 k)
    (Sum.elim j.1.1 j.1.2 k,Sum.elim j.2.1 j.2.2 k)) =
    (∏ k : κ, W (i.1.1 k,i.2.1 k) (j.1.1 k,j.2.1 k)) *
      (∏ k : ν, W (i.1.2 k,i.2.2 k) (j.1.2 k,j.2.2 k))
  simp only [Fintype.prod_sum_type, faisalTensor, Finset.mem_univ, ite_true]
  rfl

theorem reachable_comp {R : Matrix FaisalQubitPair FaisalQubitPair ℂ}
    (hR : Reachable W R) {ζ : Type} [Fintype ζ]
    (A B : ζ → Matrix Bool Bool ℂ) :
    Reachable W (wernerSeparableCompress R A B) := by
  cases hR with
  | filter C D =>
      rw [werner_separable_compress_comp]
      exact .filter _ _

/-- Repeat a reachable output twice and perform any separable
two-copy operation with two-qubit output. -/
theorem reachable_square_comp {R : Matrix FaisalQubitPair FaisalQubitPair ℂ}
    (hR : Reachable W R) {ζ : Type} [Fintype ζ]
    (A B : ζ → Matrix (Bool × Bool) Bool ℂ) :
    Reachable W (wernerSeparableCompress (wernerBipartiteTensor R R) A B) := by
  cases hR with
  | @filter κ η _ _ _ C D =>
      rw [werner_separable_compress_tensor, werner_separable_compress_comp]
      let eA := Equiv.sumArrowEquivProdArrow κ κ α
      let eB := Equiv.sumArrowEquivProdArrow κ κ β
      rw [← grouped_sum W]
      let U (p : ζ × (η × η)) := (C p.2.1 ⊗ₖ C p.2.2)*A p.1
      let V (p : ζ × (η × η)) := (D p.2.1 ⊗ₖ D p.2.2)*B p.1
      let U' p := (U p).submatrix eA id
      let V' p := (V p).submatrix eB id
      have h := werner_separable_compress_input_reindex (grouped W (κ ⊕ κ))
        U' V' eA.symm eB.symm
      have hU : (fun p => (U' p).submatrix eA.symm id)=U := by
        funext p
        ext i j
        simp [U',Matrix.submatrix_apply]
      have hV : (fun p => (V' p).submatrix eB.symm id)=V := by
        funext p
        ext i j
        simp [V',Matrix.submatrix_apply]
      rw [hU,hV] at h
      rw [h]
      exact .filter U' V'

theorem reachable_twirl {R : Matrix FaisalBellIndex FaisalBellIndex ℂ} (hR : Reachable W R) :
    Reachable W (faisalBellTwirl R) := by
  unfold faisalBellTwirl faisalCycleAverage faisalPauliTwirl
  exact reachable_comp (reachable_comp hR _ _) _ _

theorem reachable_protocol_step {R : Matrix FaisalBellIndex FaisalBellIndex ℂ}
    (hR : Reachable W R) : Reachable W (faisalBellProtocolStep R) :=
  reachable_twirl (reachable_square_comp hR _ _)

/-- A reachable output with Bell fidelity above one half would,
after finitely many verified steps, violate the all-copy Bell cap. -/
theorem reachable_no_fidelity_above_half
    {R : Matrix FaisalBellIndex FaisalBellIndex ℂ} (hR : R.PosSemidef)
    (hCap : BellCap W) (hr : Reachable W R) (ht : 0 < R.trace.re) :
    faisalBellWeight R ≤ R.trace.re/2 := by
  by_contra! hbad
  let f := faisalBellProbability R (false,false)/R.trace.re
  have hf : 1/2 < f := by
    dsimp [f]
    rw [faisal_bell_standard_probability]
    exact (lt_div_iff₀ ht).2 (by linarith only [hbad])
  have hmass : 0 < 12*R.trace.re := by positivity
  have hstart : Reachable W (faisalBellIsotropic (12*R.trace.re) f) := by
    rw [← faisal_bell_twirl_isotropic R hR ht]
    exact reachable_twirl hr
  have hbound (t g : ℝ) (ht' : 0 < t) (hg : Reachable W (faisalBellIsotropic t g)) :
      g ≤ (1+Real.sqrt 2)/4 := by
    have hc := hCap _ hg
    rw [faisal_bell_isotropic_weight, faisal_bell_isotropic_trace] at hc
    exact le_of_mul_le_mul_left (by simpa only [mul_comm ((1+Real.sqrt 2)/4)] using hc) ht'
  have hall (n : ℕ) : ∃ t' : ℝ, 0 < t' ∧
      1/2 < faisalBellIterate f n ∧ Reachable W (faisalBellIsotropic t' (faisalBellIterate f n)) := by
    induction n with
    | zero => exact ⟨12*R.trace.re,hmass,hf,hstart⟩
    | succ n ih =>
        obtain ⟨t',ht',hg,hr'⟩ := ih
        let g := faisalBellIterate f n
        have hc : g ≤ 5/8 := (hbound _ _ ht' hr').trans faisal_bell_cap_below_purified.le
        have hn : 1/2 < faisalBellStep g := by
          have hmargin := faisal_bell_step_margin g hg hc
          linarith only [hmargin,hg]
        obtain ⟨t'',ht'',he⟩ := faisal_bell_protocol_step t' g ht' hg (by linarith only [hc])
        refine ⟨t'',ht'',hn,?_⟩
        change Reachable W (faisalBellIsotropic t'' (faisalBellStep g))
        rw [← he]
        exact reachable_protocol_step hr'
  obtain ⟨n,hn⟩ := faisal_bell_iteration_crosses f hf
  obtain ⟨t',ht',_,hr'⟩ := hall n
  exact (not_lt_of_ge ((hbound _ _ ht' hr').trans faisal_bell_cap_below_purified.le)) hn

private def singletRotation : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i=j then 0 else if i then 1 else -1

private def singletProduct : Matrix FaisalQubitPair FaisalQubitPair ℂ :=
  wernerLocalProduct (1 : Matrix Bool Bool ℂ) singletRotation

private noncomputable def rotateSinglet (R : Matrix FaisalQubitPair FaisalQubitPair ℂ) :
    Matrix FaisalQubitPair FaisalQubitPair ℂ :=
  singletProductᴴ * R * singletProduct

private theorem faisal_rotate_trace (R : Matrix FaisalQubitPair FaisalQubitPair ℂ) :
    (rotateSinglet R).trace = R.trace := by
  have hunitary : singletProduct * singletProductᴴ = 1 := by
    ext i j
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [singletProduct,singletRotation,wernerLocalProduct,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Fintype.sum_prod_type,
        Fintype.sum_bool]
  unfold rotateSinglet
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hunitary, Matrix.one_mul]

private theorem faisal_rotate_weight (R : Matrix FaisalQubitPair FaisalQubitPair ℂ) :
    2*faisalBellWeight (rotateSinglet R) = R.trace.re-(wernerFilterFlip*R).trace.re := by
  norm_num [faisalBellWeight,faisalPairing,rotateSinglet,singletProduct,singletRotation,
    wernerFilterBell,wernerFilterFlip,wernerLocalProduct,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Matrix.conjTranspose_apply,Matrix.one_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

private def boolColumns {α : Type*} (A : Matrix α (Fin 2) ℂ) : Matrix α Bool ℂ :=
  Matrix.of fun i b => A i (if b then 1 else 0)

private theorem faisal_bool_abstract_test {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α (Fin 2) ℂ) (B : Matrix β (Fin 2) ℂ) :
    wernerLocalProduct (boolColumns A) (boolColumns B) *ᵥ wernerFilterBell =
      wernerLocalProduct A B *ᵥ wernerFilterBell := by
  rw [werner_local_product_bell,werner_local_product_bell]
  funext q
  simp [boolColumns,Fin.sum_univ_two,Fintype.sum_bool,add_comm]

/-- A genuine rank-two negative direction gives a reachable physical
two-qubit output of positive trace and fidelity above one half. -/
theorem negative_rank_two_high_fidelity {κ : Type} [Fintype κ] [DecidableEq κ]
    (hW : W.PosSemidef)
    (A : Matrix (κ → α) (Fin 2) ℂ) (B : Matrix (κ → β) (Fin 2) ℂ)
    (hneg : let ψ := wernerLocalProduct A B *ᵥ wernerFilterBell
      (faisalPairing (wernerBobTranspose (grouped W κ)) ψ ψ).re < 0) :
    ∃ R : Matrix FaisalQubitPair FaisalQubitPair ℂ,
      R.PosSemidef ∧ Reachable W R ∧ 0 < R.trace.re ∧ R.trace.re/2 < faisalBellWeight R := by
  dsimp only at hneg
  let Wn := grouped W κ
  let U := boolColumns A
  let V := boolColumns B
  let L := wernerLocalProduct U (V.map (starRingEnd ℂ))
  let R := Lᴴ*Wn*L
  have hR : R.PosSemidef := (grouped_psd hW κ).conjTranspose_mul_mul_same L
  have hflip : (wernerFilterFlip*R).trace.re < 0 := by
    change (wernerFilterFlip*(Lᴴ*Wn*L)).trace.re < 0
    dsimp only [L]
    rw [werner_filter_swap_eq_rank_test, ← werner_local_product_bell]
    change (faisalPairing (wernerBobTranspose Wn) (wernerLocalProduct U V *ᵥ wernerFilterBell)
      (wernerLocalProduct U V *ᵥ wernerFilterBell)).re < 0
    rw [show wernerLocalProduct U V *ᵥ wernerFilterBell =
      wernerLocalProduct A B *ᵥ wernerFilterBell from faisal_bool_abstract_test A B]
    exact hneg
  have hne : R ≠ 0 := by
    intro he
    simp [he] at hflip
  have ht : 0 < R.trace.re := (Complex.pos_iff.mp (lt_of_le_of_ne hR.trace_nonneg
    (Ne.symm fun h => hne (hR.trace_eq_zero_iff.mp h)))).1
  have hr : Reachable W R := by
    have h := Reachable.filter (W := W) (κ := κ) (ζ := Unit) (fun _ => U)
      (fun _ => V.map (starRingEnd ℂ))
    simpa [R,L,Wn,wernerSeparableCompress] using h
  have he : rotateSinglet R = wernerSeparableCompress R (fun _ : Unit => (1 : Matrix Bool Bool ℂ))
      (fun _ => singletRotation) := by
    simp [rotateSinglet,singletProduct,wernerSeparableCompress]
  refine ⟨rotateSinglet R,hR.conjTranspose_mul_mul_same _,?_,?_,?_⟩
  · rw [he]
    exact reachable_comp hr _ _
  · rwa [faisal_rotate_trace]
  · rw [faisal_rotate_trace]
    linarith only [faisal_rotate_weight R,hflip]

/-- A uniform all-copy Bell cap implies the physical rank-two inequality. -/
theorem all_copy_rank_two_of_bell_cap {κ : Type} [Fintype κ] [DecidableEq κ]
    (hW : W.PosSemidef) (hCap : BellCap W) :
    WernerRankTwoNonnegative (wernerBobTranspose (grouped W κ)) := by
  intro A B
  dsimp only
  by_contra! hneg
  obtain ⟨R,hR,hr,ht,hf⟩ := negative_rank_two_high_fidelity hW A B hneg
  exact (not_lt_of_ge (reachable_no_fidelity_above_half hR hCap hr ht)) hf

end WernerNPT.FaisalCertificate
