import WernerNPT.FaisalRankOneBlocks
import WernerNPT.FaisalRankOneEffects
import WernerNPT.FaisalPopulationSplit
import WernerNPT.FaisalTensorMatrixElements
import WernerNPT.FaisalCoherenceScalars
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT.FaisalCertificate

variable {ιA ιB ηA ηB : Type} [Fintype ιA] [Fintype ιB] [Fintype ηA] [Fintype ηB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ηA] [DecidableEq ηB]

/-- A certificate with product local Choi matrices and a pure input anchor. -/
structure ProductCertificate (ιA ιB ηA ηB : Type)
    [Fintype ιA] [Fintype ιB] [Fintype ηA] [Fintype ηB]
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ηA] [DecidableEq ηB] where
  alice : Matrix (ιA × ηA) (ιA × ηA) ℂ
  bob : Matrix (ιB × ηB) (ιB × ηB) ℂ
  comparison : Matrix ((ιA × ιB) × (ηA × ηB)) ((ιA × ιB) × (ηA × ηB)) ℂ
  anchor : ιA × ιB → ℂ
  aliceFloor : ℝ
  aliceFloor_pos : 0 < aliceFloor
  alice_floor : (alice - aliceFloor • (1 : Matrix (ιA × ηA) (ιA × ηA) ℂ)).PosSemidef
  bob_psd : bob.PosSemidef
  plus_psd : (faisalProductChoi alice bob + comparison).PosSemidef
  minus_psd : (faisalProductChoi alice bob - comparison).PosSemidef
  input_transpose_psd : (faisalChoiInputTranspose comparison).PosSemidef
  agrees_on_anchor : faisalProductChoi alice bob * faisalColumns (star anchor) =
    comparison * faisalColumns (star anchor)

variable (C : ProductCertificate ιA ιB ηA ηB)

abbrev ProductCertificate.choi := faisalProductChoi C.alice C.bob

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The output of the tensor Choi map on an input dyad. -/
noncomputable def output (x y : (κ → ιA × ιB) → ℂ) :
    Matrix (κ → ηA × ηB) (κ → ηA × ηB) ℂ :=
  (faisalColumns (star x))ᴴ * faisalGroupedTensor C.choi * faisalColumns (star y)

theorem anchored_tensor_psd (z : (κ → ιA × ιB) → ℂ) :
    (Matrix.of fun r s : Bool × (κ → ηA × ηB) =>
      output C (if s.1 then z else faisalVectorPower C.anchor)
        (if r.1 then z else faisalVectorPower C.anchor) r.2 s.2).PosSemidef :=
  faisal_all_copy_anchored_choi_block C.choi C.comparison C.anchor z C.plus_psd
    C.minus_psd C.input_transpose_psd C.agrees_on_anchor

theorem tensor_choi_product :
    let eI := faisalWordEquiv (ι := ιA) (η := ιB) (κ := κ)
    let eO := faisalWordEquiv (ι := ηA) (η := ηB) (κ := κ)
    (faisalGroupedTensor (κ := κ) C.choi).submatrix (eI.prodCongr eO) (eI.prodCongr eO) =
      faisalProductChoi (faisalGroupedTensor (κ := κ) C.alice)
        (faisalGroupedTensor (κ := κ) C.bob) := by
  dsimp only
  ext p q
  simp [faisalGroupedTensor, faisalTensor, ProductCertificate.choi,
    faisalProductChoi, faisalWordEquiv, Finset.prod_mul_distrib]

private def faisalBlockSubtract {η : Type*} [DecidableEq η] :
    Matrix (Bool × η) (Bool × η) ℂ :=
  Matrix.of fun r s => if r.2=s.2 then
    (if r.1 then (if s.1 then 1 else -1) else (if s.1 then 0 else 1))
    else 0

private theorem faisal_columns_star_sub {ι η : Type*} [DecidableEq η]
    (x y : ι → ℂ) :
    (faisalColumns (star (x-y)) : Matrix (ι × η) η ℂ) =
      faisalColumns (star x) - faisalColumns (star y) := by
  ext p r
  by_cases h : p.2=r <;> simp [faisalColumns,h]

/-- The anchored Choi inequality gives the sign-reversed block for
the two summands of a split of the physical anchor. -/
theorem split_choi_block_psd
    (v : (κ → ιA × ιB) → ℂ) :
    (Matrix.of fun r s : Bool × (κ → ηA × ηB) =>
      output C
        (if s.1 then v else faisalVectorPower C.anchor-v)
        (if r.1 then v else faisalVectorPower C.anchor-v) r.2 s.2).PosSemidef := by
  classical
  let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
  let M : Matrix (Bool × (κ → ηA × ηB)) (Bool × (κ → ηA × ηB)) ℂ := Matrix.of fun r s =>
    output C (if s.1 then v else u) (if r.1 then v else u) r.2 s.2
  let D : Matrix (Bool × (κ → ηA × ηB)) (Bool × (κ → ηA × ηB)) ℂ := faisalBlockSubtract
  have hM : M.PosSemidef := anchored_tensor_psd C v
  have h := hM.conjTranspose_mul_mul_same D
  convert h using 1
  ext i j
  obtain ⟨b,i⟩ := i
  obtain ⟨d,j⟩ := j
  cases b <;> cases d <;>
    simp [M,D,Matrix.mul_apply,Matrix.conjTranspose_apply,faisalBlockSubtract,
      Fintype.sum_prod_type,apply_ite (starRingEnd ℂ),ite_mul,mul_ite,
      Finset.sum_ite_eq'] <;>
    simp only [u,output,faisal_columns_star_sub,Matrix.conjTranspose_sub,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_apply] <;> ring

/-- Matrix element of the Choi output on an input dyad. -/
noncomputable def outputElement (x y : (κ → ιA × ιB) → ℂ) (a b : (κ → ηA × ηB) → ℂ) : ℂ :=
  faisalPairing (output C x y) b a

/-- The output population measured by a rank-one vector test. -/
noncomputable def population (x : (κ → ιA × ιB) → ℂ) (a : (κ → ηA × ηB) → ℂ) : ℝ :=
  (outputElement C x x a a).re

private theorem choi_psd : C.choi.PosSemidef := by
  have h := (C.plus_psd.add C.minus_psd).smul
    (by norm_num : (0 : ℝ) ≤ 1/2)
  convert h using 1
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]
  ring

theorem diagonal_output_psd (x : (κ → ιA × ιB) → ℂ) :
    (output C x x).PosSemidef :=
  (faisal_grouped_tensor_psd (choi_psd C)).conjTranspose_mul_mul_same _

theorem population_nonnegative (x : (κ → ιA × ιB) → ℂ) (a : (κ → ηA × ηB) → ℂ) :
    0 ≤ population C x a := by
  have h := diagonal_output_psd C x
  exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg a)).1

/-- A diagonal rank-one output matrix element is real. -/
theorem population_as_complex (x : (κ → ιA × ιB) → ℂ) (a : (κ → ηA × ηB) → ℂ) :
    outputElement C x x a a = (population C x a : ℂ) := by
  have h := diagonal_output_psd C x
  have hzero := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg a)).2
  apply Complex.ext
  · rfl
  · exact hzero.symm

private theorem ordinary_block_psd (x y : (κ → ιA × ιB) → ℂ) :
    (Matrix.of fun r s : Bool × (κ → ηA × ηB) =>
      output C (if r.1 then y else x) (if s.1 then y else x) r.2 s.2).PosSemidef :=
  faisal_ordinary_choi_block_psd _
    (faisal_grouped_tensor_psd (choi_psd C)) (fun i => star (if i then y else x))

theorem ordinary_coherence (x y : (κ → ιA × ιB) → ℂ) (a b : (κ → ηA × ηB) → ℂ) :
    ‖outputElement C x y a b‖ ≤
      Real.sqrt (population C x a * population C y b) := by
  have h := faisal_rank_one_block_bound _ (ordinary_block_psd C x y) a b
  change Complex.normSq (outputElement C x y a b) ≤ _ at h
  rw [← Complex.sq_norm] at h
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg
    (population_nonnegative C x a) (population_nonnegative C y b))).2 h

private theorem reversed_coherence (v w : (κ → ιA × ιB) → ℂ) (a b : (κ → ηA × ηB) → ℂ)
    (hvw : v+w=faisalVectorPower C.anchor) :
    ‖outputElement C v w a b‖ ≤
      Real.sqrt (population C w a * population C v b) := by
  have hw : faisalVectorPower C.anchor-v=w := by rw [← hvw, add_sub_cancel_left]
  have hblock := split_choi_block_psd C v
  rw [hw] at hblock
  have h := faisal_rank_one_block_bound _ hblock a b
  change Complex.normSq (outputElement C v w a b) ≤ _ at h
  rw [← Complex.sq_norm] at h
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg
    (population_nonnegative C w a) (population_nonnegative C v b))).2 h

private theorem faisal_columns_star_add {ι η : Type*} [DecidableEq η]
    (v w : ι → ℂ) : (faisalColumns (star (v+w)) : Matrix (ι × η) η ℂ) =
      faisalColumns (star v)+faisalColumns (star w) := by
  ext i j
  by_cases h : i.2=j <;> simp [faisalColumns,h]

theorem element_add_split (v w : (κ → ιA × ιB) → ℂ) (a b : (κ → ηA × ηB) → ℂ) :
    outputElement C (v+w) (v+w) a b =
      outputElement C v v a b + outputElement C w w a b +
        outputElement C v w a b + outputElement C w v a b := by
  simp only [outputElement, output, faisal_columns_star_add,
    Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, faisalPairing,
    Matrix.add_mulVec, dotProduct_add]
  abel

/-- For the physical anchor, a population-ordered split and the
verified reversed block imply the weak rank-one coherence bound. -/
theorem weak_coherence (a : Bool → Bool → (κ → ηA × ηB) → ℂ)
    (v w : (κ → ιA × ιB) → ℂ) (hvw : v+w=faisalVectorPower C.anchor)
    (hP : ∀ i j, population C (faisalVectorPower C.anchor) (a i j) =
      population C v (a i j)+population C w (a i j))
    (hV : ∀ j, population C v (a true j) ≤ population C v (a false j))
    (hW : ∀ j, population C w (a false j) ≤ population C w (a true j)) :
    let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
    let p (i j : Bool) := population C u (a i j)
    ‖outputElement C u u (a false false) (a true true)‖ ≤
      Real.sqrt (p false false*p false true) +
        Real.sqrt (p true false*p true true) +
        2*Real.sqrt (p false true*p true false) := by
  dsimp only
  let p (i j : Bool) := population C (faisalVectorPower C.anchor) (a i j)
  let pV (i j : Bool) := population C v (a i j)
  let pW (i j : Bool) := population C w (a i j)
  have hv0 (i j : Bool) : 0 ≤ pV i j := population_nonnegative C _ _
  have hw0 (i j : Bool) : 0 ≤ pW i j := population_nonnegative C _ _
  have hvp (i j : Bool) : pV i j ≤ p i j := by have := hP i j; linarith [hw0 i j]
  have hwp (i j : Bool) : pW i j ≤ p i j := by have := hP i j; linarith [hv0 i j]
  have hv11 : pV true true ≤ p false true := (hV true).trans (hvp _ _)
  have hw00 : pW false false ≤ p true false := (hW false).trans (hwp _ _)
  let k (x y : (κ → ιA × ιB) → ℂ) := outputElement C x y (a false false) (a true true)
  have hVV : ‖k v v‖ ≤ Real.sqrt (p false false*p false true) :=
    (ordinary_coherence C _ _ _ _).trans (Real.sqrt_le_sqrt
      (mul_le_mul (hvp _ _) hv11 (hv0 _ _) (population_nonnegative C _ _)))
  have hWW : ‖k w w‖ ≤ Real.sqrt (p true false*p true true) :=
    (ordinary_coherence C _ _ _ _).trans (Real.sqrt_le_sqrt
      (mul_le_mul hw00 (hwp _ _) (hw0 _ _) (population_nonnegative C _ _)))
  have hcross : Real.sqrt (pW false false*pV true true) ≤
      Real.sqrt (p false true*p true false) := by
    rw [mul_comm (p false true)]
    exact Real.sqrt_le_sqrt (mul_le_mul hw00 hv11 (hv0 _ _) (population_nonnegative C _ _))
  have hVW : ‖k v w‖ ≤ Real.sqrt (p false true*p true false) :=
    (reversed_coherence C v w _ _ hvw).trans hcross
  have hWV : ‖k w v‖ ≤ Real.sqrt (p false true*p true false) :=
    (ordinary_coherence C _ _ _ _).trans hcross
  change ‖k (faisalVectorPower C.anchor) (faisalVectorPower C.anchor)‖ ≤ _
  have hk : k (faisalVectorPower C.anchor) (faisalVectorPower C.anchor) =
      k v v+k w w+k v w+k w v := by
    rw [← hvw]
    exact element_add_split C _ _ _ _
  rw [hk]
  have h1 := norm_add_le (k v v) (k w w)
  have h2 := norm_add_le (k v v+k w w) (k v w)
  have h3 := norm_add_le (k v v+k w w+k v w) (k w v)
  change ‖k v v+k w w+k v w+k w v‖ ≤ Real.sqrt (p false false*p false true)+
    Real.sqrt (p true false*p true true)+2*Real.sqrt (p false true*p true false)
  linarith only [h1,h2,h3,hVV,hWW,hVW,hWV]

/-- Product output probe in the pair-word coordinates of the certificate. -/
def productProbe (a : (κ → ηA) → ℂ) (b : (κ → ηB) → ℂ) : (κ → ηA × ηB) → ℂ :=
  faisalProductVector a b ∘ (faisalWordEquiv (ι := ηA) (η := ηB)).symm

private theorem probe_comp (a : (κ → ηA) → ℂ) (b : (κ → ηB) → ℂ) :
    productProbe a b ∘ faisalWordEquiv = faisalProductVector a b := by
  funext i
  simp [productProbe, Function.comp_apply]

/-- A population or cross-population test pulls back to the tensor
product of the exact Alice and Bob effects. -/
theorem product_population_pairing (x y : (κ → ιA × ιB) → ℂ)
    (a : (κ → ηA) → ℂ) (b : (κ → ηB) → ℂ) :
    outputElement C x y (productProbe a b) (productProbe a b) =
      faisalPairing (faisalRankOneEffect (faisalGroupedTensor C.alice) a ⊗ₖ
        faisalRankOneEffect (faisalGroupedTensor C.bob) b)
        (x ∘ faisalWordEquiv) (y ∘ faisalWordEquiv) := by
  unfold outputElement output
  rw [faisal_rank_one_choi_pairing]
  conv_lhs => rw [← faisal_pairing_reindex _ x y faisalWordEquiv]
  rw [faisal_rank_one_effect_reindex _ _ faisalWordEquiv faisalWordEquiv,
    tensor_choi_product C, probe_comp, faisal_product_choi_rank_one_effect]

/-- Arbitrary local output probes satisfy the weak coherence estimate
at every finite copy count for the product Choi anchor. -/
theorem product_weak_coherence (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) :
    let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
    let probe (i j : Bool) := productProbe (a i) (b j)
    let p (i j : Bool) := population C u (probe i j)
    ‖outputElement C u u (probe false false) (probe true true)‖ ≤
      Real.sqrt (p false false*p false true) +
        Real.sqrt (p true false*p true true) +
        2*Real.sqrt (p false true*p true false) := by
  classical
  dsimp only
  let e := faisalWordEquiv (ι := ιA) (η := ιB) (κ := κ)
  let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
  let probe (i j : Bool) := productProbe (a i) (b j)
  by_cases hNZ : ∃ i, a i ≠ 0
  · let E (i : Bool) := faisalRankOneEffect (faisalGroupedTensor C.alice) (a i)
    let F (j : Bool) := faisalRankOneEffect (faisalGroupedTensor C.bob) (b j)
    have hE (i : Bool) : (E i).PosSemidef :=
      faisal_rank_one_effect_psd
        (faisal_grouped_tensor_posDef C.aliceFloor C.aliceFloor_pos C.alice_floor).posSemidef (a i)
    have hF (j : Bool) : (F j).PosSemidef := faisal_rank_one_effect_psd (faisal_grouped_tensor_psd C.bob_psd) (b j)
    have hEffectPD (i : Bool) (hi : a i ≠ 0) : (E i).PosDef :=
      faisal_rank_one_effect_posDef
        (faisal_grouped_tensor_posDef C.aliceFloor C.aliceFloor_pos C.alice_floor) _ hi
    have hPD : (E false+E true).PosDef := by
      obtain ⟨i, hi⟩ := hNZ
      cases i
      · exact (hEffectPD _ hi).add_posSemidef (hE true)
      · exact (hEffectPD _ hi).posSemidef_add (hE false)
    obtain ⟨v', w', hsum, hcross, horder⟩ :=
      faisal_product_population_split E F hE hF hPD (u ∘ e)
    let v := v' ∘ e.symm
    let w := w' ∘ e.symm
    have hv : v ∘ e=v' := by funext i; simp [v, Function.comp_apply]
    have hw : w ∘ e=w' := by funext i; simp [w, Function.comp_apply]
    have hvw : v+w=u := by
      funext i
      simpa [v,w,Function.comp_apply] using congrFun hsum (e.symm i)
    have hpair (x y : (κ → ιA × ιB) → ℂ) (i j : Bool) :
        outputElement C x y (probe i j) (probe i j) =
          faisalPairing (E i ⊗ₖ F j) (x∘e) (y∘e) :=
      product_population_pairing C x y (a i) (b j)
    have hpop (i j : Bool) :
        population C u (probe i j) =
          population C v (probe i j)+population C w (probe i j) := by
      unfold population
      conv_lhs => rw [← hvw, element_add_split C]
      rw [hpair v w, hpair w v, hv, hw, (hcross i j).1, (hcross i j).2]
      simp [Complex.add_re]
    refine weak_coherence C probe v w hvw hpop ?_ ?_
    · intro j
      unfold population
      rw [hpair,hpair,hv]
      exact (horder j).1
    · intro j
      unfold population
      rw [hpair,hpair,hw]
      exact (horder j).2
  · have ha0 : a false=0 := by
      by_contra hn
      exact hNZ ⟨false,hn⟩
    have hz : probe false false=0 := by
      funext i
      simp [probe, productProbe, faisalProductVector, ha0]
    have hc : outputElement C u u (probe false false) (probe true true)=0 := by
      rw [hz]
      simp [outputElement, faisalPairing]
    change ‖outputElement C u u (probe false false) (probe true true)‖ ≤ _
    rw [hc, norm_zero]
    positivity

/-- The unnormalized single-copy physical output. -/
noncomputable def anchorState : Matrix (ηA × ηB) (ηA × ηB) ℂ :=
  (faisalColumns (star C.anchor))ᴴ * C.choi * faisalColumns (star C.anchor)

theorem anchor_tensor :
    output C (faisalVectorPower (κ := κ) C.anchor) (faisalVectorPower C.anchor) =
      faisalTensor (anchorState C) (Finset.univ : Finset κ) := by
  have hstar : star (faisalVectorPower (κ := κ) C.anchor) =
      faisalVectorPower (star C.anchor) := by
    funext z
    simp [faisalVectorPower, star_prod]
  ext r s
  simp only [output, hstar, faisal_grouped_compression_entry, faisalTensor,
    Matrix.of_apply, anchorState]

private theorem anchor_repeat {ν : Type} [Fintype ν] [DecidableEq ν]
    (a b : (κ → ηA × ηB) → ℂ) :
    outputElement C (faisalVectorPower C.anchor) (faisalVectorPower C.anchor)
        (faisalRepeatVector (ν := ν) a) (faisalRepeatVector (ν := ν) b) =
      (outputElement C (faisalVectorPower C.anchor) (faisalVectorPower C.anchor)
        a b)^Fintype.card ν := by
  simp only [outputElement, anchor_tensor C]
  exact faisal_repeat_pairing (anchorState C) b a

private theorem product_probe_repeat {ν : Type} [Fintype ν]
    (a : (κ → ηA) → ℂ) (b : (κ → ηB) → ℂ) :
    productProbe (faisalRepeatVector (ν := ν) a) (faisalRepeatVector (ν := ν) b) =
      faisalRepeatVector (ν := ν) (productProbe a b) := by
  funext z
  simp [productProbe, faisalProductVector, faisalWordEquiv,
    faisalRepeatVector, Finset.prod_mul_distrib]

private theorem product_probe_smul (a : (κ → ηA) → ℂ) (b : (κ → ηB) → ℂ) (r : ℝ) :
    productProbe (r • a) b = r • productProbe a b := by
  funext z
  simp [productProbe, faisalProductVector, Complex.real_smul, mul_assoc]

private theorem anchor_real_scale (a b : (κ → ηA × ηB) → ℂ) (r s : ℝ) :
    outputElement C (faisalVectorPower C.anchor) (faisalVectorPower C.anchor)
        (r • a) (s • b) =
      ((r*s : ℝ) : ℂ) *
        outputElement C (faisalVectorPower C.anchor) (faisalVectorPower C.anchor) a b := by
  unfold outputElement
  rw [faisal_pairing_real_scale, mul_comm s r]

private theorem repeated_population {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : (κ → ηA) → ℂ) (b : (κ → ηB) → ℂ) (r : ℝ) :
    population C (faisalVectorPower C.anchor)
      (productProbe (r • faisalRepeatVector (ν := ν) a) (faisalRepeatVector (ν := ν) b)) =
      r^2 * (population C (faisalVectorPower C.anchor)
        (productProbe a b))^Fintype.card ν := by
  unfold population
  rw [product_probe_smul, product_probe_repeat, anchor_real_scale C,
    anchor_repeat C, population_as_complex C, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, pow_two]
  rfl

private theorem sqrt_scaled_product_power (p q r : ℝ) (m : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) :
    Real.sqrt ((r*p^m)*(r*q^m)) = r*(Real.sqrt (p*q))^m := by
  rw [show (r*p^m)*(r*q^m) = r^2*(p*q)^m by rw [mul_pow]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr,
    faisal_sqrt_nat_power _ (mul_nonneg hp hq)]

private theorem filter_rescaled_power_bound
    (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) (m : ℕ) (x : ℝ) (hx : 0 < x) :
    let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
    let probe (i j : Bool) := productProbe (a i) (b j)
    let p (i j : Bool) := population C u (probe i j)
    let K := ‖outputElement C u u (probe false false) (probe true true)‖
    K^m ≤ x*(Real.sqrt (p false false*p false true))^m +
      (Real.sqrt (p true false*p true true))^m/x +
      2*(Real.sqrt (p false true*p true false))^m := by
  dsimp only
  let s : ℝ := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hs₂ : s^2=x := Real.sq_sqrt hx.le
  have hsi : (s⁻¹)^2=x⁻¹ := by rw [inv_pow, hs₂]
  let c (i : Bool) : ℝ := if i then s⁻¹ else s
  let a' (i : Bool) := c i • faisalRepeatVector (ν := Fin m) (a i)
  let b' (i : Bool) := faisalRepeatVector (ν := Fin m) (b i)
  let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
  let p (i j : Bool) := population C u (productProbe (a i) (b j))
  let u' : (Fin m × κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
  let p' (i j : Bool) := population C u' (productProbe (a' i) (b' j))
  have hp (i j : Bool) : 0 ≤ p i j := population_nonnegative C _ _
  have hP (i j : Bool) : p' i j=(c i)^2*(p i j)^m := by
    simpa only [Fintype.card_fin] using
      repeated_population C (ν := Fin m) (a i) (b j) (c i)
  have h00 (j : Bool) : p' false j=x*(p false j)^m := by
    rw [hP]
    change s^2*(p false j)^m = _
    rw [hs₂]
  have h11 (j : Bool) : p' true j=x⁻¹*(p true j)^m := by
    rw [hP]
    change (s⁻¹)^2*(p true j)^m = _
    rw [hsi]
  have hC : outputElement C u' u' (productProbe (a' false) (b' false))
        (productProbe (a' true) (b' true)) =
      (outputElement C u u (productProbe (a false) (b false))
        (productProbe (a true) (b true)))^m := by
    dsimp only [a',b',c,u,u']
    simp only [Bool.false_eq_true, ite_false, ite_true, product_probe_smul,
      product_probe_repeat, anchor_real_scale C, anchor_repeat C,
      Fintype.card_fin, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
  have h := product_weak_coherence C a' b'
  change ‖outputElement C u' u' (productProbe (a' false) (b' false))
      (productProbe (a' true) (b' true))‖ ≤ Real.sqrt (p' false false*p' false true) +
      Real.sqrt (p' true false*p' true true) + 2*Real.sqrt (p' false true*p' true false) at h
  rw [hC, norm_pow] at h
  simp only [h00,h11] at h
  rw [sqrt_scaled_product_power _ _ _ _ (hp _ _) (hp _ _) hx.le,
    sqrt_scaled_product_power _ _ _ _ (hp _ _) (hp _ _) (inv_nonneg.mpr hx.le)] at h
  have hmix : (x*(p false true)^m)*(x⁻¹*(p true false)^m) =
      (p false true*p true false)^m := by
    rw [mul_pow]
    calc
      _ = (x*x⁻¹)*((p false true)^m*(p true false)^m) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx.ne', one_mul]
  rw [hmix, faisal_sqrt_nat_power _ (mul_nonneg (hp _ _) (hp _ _))] at h
  simpa only [div_eq_mul_inv, mul_comm x⁻¹] using h

/-- The four-population geometric-mean coherence estimate for
arbitrary product tests, at every finite copy count. -/
theorem product_geometric_coherence (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) :
    let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
    let probe (i j : Bool) := productProbe (a i) (b j)
    let p (i j : Bool) := population C u (probe i j)
    ‖outputElement C u u (probe false false) (probe true true)‖ ≤
      Real.sqrt (Real.sqrt (p false false*p false true) *
        Real.sqrt (p true false*p true true)) := by
  dsimp only
  let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
  let probe (i j : Bool) := productProbe (a i) (b j)
  let p (i j : Bool) := population C u (probe i j)
  let A := Real.sqrt (p false false*p false true)
  let B := Real.sqrt (p true false*p true true)
  let D := Real.sqrt (p false false*p true true)
  let H := Real.sqrt (p false true*p true false)
  let K := ‖outputElement C u u (probe false false) (probe true true)‖
  have hp (i j : Bool) : 0 ≤ p i j := population_nonnegative C _ _
  have hprod : A*B=D*H := by
    dsimp [A,B,D,H]
    rw [← Real.sqrt_mul (mul_nonneg (hp false false) (hp false true)),
      ← Real.sqrt_mul (mul_nonneg (hp false false) (hp true true))]
    congr 1
    ring
  change K ≤ Real.sqrt (A*B)
  exact faisal_coherence_geometric_bound K A B D H (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (ordinary_coherence C u u _ _) hprod
    (filter_rescaled_power_bound C a b)

end WernerNPT.FaisalCertificate
