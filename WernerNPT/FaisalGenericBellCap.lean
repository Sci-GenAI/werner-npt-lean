import WernerNPT.FaisalGenericCoherence
import WernerNPT.FaisalBellCapTransfer

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.FaisalCertificate

variable {ιA ιB ηA ηB : Type} [Fintype ιA] [Fintype ιB] [Fintype ηA] [Fintype ηB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ηA] [DecidableEq ηB]
  (C : ProductCertificate ιA ιB ηA ηB)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private def probeColumns (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) :
    Matrix (κ → ηA × ηB) FaisalQubitPair ℂ :=
  Matrix.of fun p q => productProbe (a q.1) (b q.2) p

/-- An unnormalized two-qubit output of independent local filters. -/
noncomputable def qubitOutput (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) :
    Matrix FaisalQubitPair FaisalQubitPair ℂ :=
  let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
  let P := probeColumns a b
  Pᴴ * output C u u * P

theorem qubit_output_psd (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) :
    (qubitOutput C a b).PosSemidef :=
  (diagonal_output_psd C _).conjTranspose_mul_mul_same _

theorem qubit_output_apply (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) (i j : FaisalQubitPair) :
    let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
    qubitOutput C a b i j =
      outputElement C u u (productProbe (a i.1) (b i.2))
        (productProbe (a j.1) (b j.2)) := by
  dsimp only [qubitOutput, outputElement]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [faisalPairing, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    probeColumns]

/-- For every finite copy count, every product filter output has
Bell weight at most the fixed fraction of its trace. -/
theorem product_output_bell_cap (a : Bool → (κ → ηA) → ℂ) (b : Bool → (κ → ηB) → ℂ) :
    faisalBellWeight (qubitOutput C a b) ≤
      ((1+Real.sqrt 2)/4)*(qubitOutput C a b).trace.re := by
  let u : (κ → ιA × ιB) → ℂ := faisalVectorPower C.anchor
  let probe (i j : Bool) := productProbe (a i) (b j)
  let p (i j : Bool) := population C u (probe i j)
  let z := outputElement C u u (probe false false) (probe true true)
  have hgeom := product_geometric_coherence C a b
  have hz : z.re ≤ Real.sqrt (Real.sqrt (p false false*p false true) *
      Real.sqrt (p true false*p true true)) := (Complex.re_le_norm _).trans hgeom
  have hp (i j : Bool) : 0 ≤ p i j := population_nonnegative C _ _
  have h := faisal_unnormalized_bell_overlap_cap _ _ _ _ _
    (hp false false) (hp false true) (hp true false) (hp true true) hz
  have htrace : (qubitOutput C a b).trace.re =
      p false false+p true true+p false true+p true false := by
    simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      qubit_output_apply, population, p, probe, u]
    ring
  rw [faisal_bell_weight_entries _ (qubit_output_psd C a b).isHermitian, htrace]
  simp only [qubit_output_apply C]
  change (p false false+p true true+2*z.re)/2 ≤ _
  exact h

/-- A finite sum of product-filter outputs obeys the same trace
bound. Each summand can have its own pair of local filters. -/
theorem separable_output_bell_cap {ζ : Type*} [Fintype ζ]
    (A : ζ → Bool → (κ → ηA) → ℂ) (B : ζ → Bool → (κ → ηB) → ℂ) :
    faisalBellWeight (∑ j, qubitOutput C (A j) (B j)) ≤
      ((1+Real.sqrt 2)/4)*(∑ j, qubitOutput C (A j) (B j)).trace.re := by
  classical
  let R j := qubitOutput C (A j) (B j)
  have h (S : Finset ζ) : faisalBellWeight (∑ j ∈ S, R j) ≤
      ((1+Real.sqrt 2)/4)*(∑ j ∈ S, R j).trace.re := by
    induction S using Finset.induction_on with
    | empty =>
        simp [faisalBellWeight, faisalPairing]
    | @insert i S hi ih =>
        rw [Finset.sum_insert hi, faisal_bell_weight_add, Matrix.trace_add, Complex.add_re, mul_add]
        exact add_le_add (product_output_bell_cap C (A i) (B i)) ih
  exact h Finset.univ

theorem anchor_state_psd : (anchorState C).PosSemidef := by
  have h := (diagonal_output_psd C (faisalVectorPower (κ := Unit) C.anchor)).submatrix
    (fun r : ηA × ηB => fun _ : Unit => r)
  convert h using 1
  rw [anchor_tensor C]
  ext i j
  simp [faisalTensor]

/-- The Choi certificate gives a Bell cap for every finite separable
filter on tensor powers of its physical output. -/
theorem anchor_bell_cap : BellCap (anchorState C) := by
  intro R hR
  cases hR with
  | @filter κ ζ _ _ _ A B =>
    let a (i : ζ) (j : Bool) (k : κ → ηA) := A i k j
    let b (i : ζ) (j : Bool) (k : κ → ηB) := B i k j
    have heq : wernerSeparableCompress (grouped (anchorState C) κ) A B =
        ∑ i, qubitOutput C (a i) (b i) := by
      unfold wernerSeparableCompress
      apply Finset.sum_congr rfl
      intro j _
      let e := faisalWordEquiv (ι := ηA) (η := ηB) (κ := κ)
      let P := wernerLocalProduct (A j) (B j)
      change Pᴴ * (faisalTensor (anchorState C) Finset.univ).submatrix e e * P =
        (probeColumns (a j) (b j))ᴴ *
          output C (faisalVectorPower C.anchor) (faisalVectorPower C.anchor) *
          probeColumns (a j) (b j)
      rw [anchor_tensor C]
      have hP : P=(probeColumns (a j) (b j)).submatrix e id := by
        ext i k
        simp [P,probeColumns,productProbe,wernerLocalProduct,faisalProductVector,
          Matrix.submatrix_apply,a,b,e,Function.comp_apply]
      rw [hP,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    rw [heq]
    exact separable_output_bell_cap C a b

/-- The concrete Choi hypotheses imply the rank-two inequality on the
physical bipartition at every finite copy count. -/
theorem anchor_all_copy_rank_two :
    WernerRankTwoNonnegative (wernerBobTranspose (grouped (anchorState C) κ)) :=
  all_copy_rank_two_of_bell_cap (anchor_state_psd C) (anchor_bell_cap C)

end WernerNPT.FaisalCertificate
