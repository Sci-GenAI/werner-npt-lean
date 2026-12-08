import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

/-- An entrywise tensor on a chosen set of word positions. -/
noncomputable def faisalTensor {ι κ : Type*} (M : Matrix ι ι ℂ) (S : Finset κ) :
    Matrix (κ → ι) (κ → ι) ℂ :=
  Matrix.of fun v w => ∏ i ∈ S, M (v i) (w i)

private theorem faisal_tensor_insert {ι κ : Type*} [DecidableEq κ]
    (M : Matrix ι ι ℂ) (i : κ) (S : Finset κ) (hi : i ∉ S) :
    faisalTensor M (insert i S) =
      (M.submatrix (fun v : κ → ι => v i) (fun v : κ → ι => v i)).hadamard
        (faisalTensor M S) := by
  ext v w
  simp [faisalTensor, Finset.prod_insert hi, Matrix.hadamard_apply]

/-- Positive matrices stay positive under entrywise tensor powers. -/
theorem faisal_tensor_psd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι ι ℂ) (hJ : J.PosSemidef) (S : Finset κ) :
    (faisalTensor J S).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      let v : (κ → ι) → ℂ := fun _ => 1
      have heq : faisalTensor J (∅ : Finset κ) = Matrix.vecMulVec v (star v) := by
        ext x y
        simp [faisalTensor, v, Matrix.vecMulVec_apply]
      rw [heq]
      exact Matrix.posSemidef_vecMulVec_self_star _
  | @insert i S hi ih =>
      rw [faisal_tensor_insert _ i S hi]
      exact (hJ.submatrix (fun v : κ → ι => v i)).hadamard ih

/-- A signed Choi comparison survives all tensor powers. -/
theorem faisal_tensor_sandwich {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (J Q : Matrix ι ι ℂ)
    (hplus : (J+Q).PosSemidef) (hminus : (J-Q).PosSemidef) (S : Finset κ) :
    (faisalTensor J S+faisalTensor Q S).PosSemidef ∧
      (faisalTensor J S-faisalTensor Q S).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      let v : (κ → ι) → ℂ := fun _ => 1
      have h0 (M : Matrix ι ι ℂ) :
          faisalTensor M (∅ : Finset κ) = Matrix.vecMulVec v (star v) := by
        ext x y
        simp [faisalTensor, v, Matrix.vecMulVec_apply]
      rw [h0 J, h0 Q, sub_self]
      have h := Matrix.posSemidef_vecMulVec_self_star v
      exact ⟨h.add h, Matrix.PosSemidef.zero⟩
  | @insert i S hi ih =>
      let f (x : κ → ι) := x i
      let A := (J+Q).submatrix f f
      let B := (J-Q).submatrix f f
      let P := faisalTensor J S+faisalTensor Q S
      let N := faisalTensor J S-faisalTensor Q S
      have hA : A.PosSemidef := hplus.submatrix f
      have hB : B.PosSemidef := hminus.submatrix f
      have hp : 0 ≤ (1/2 : ℝ) := by norm_num
      have hPlus : ((1/2 : ℝ) • (A.hadamard P+B.hadamard N)).PosSemidef :=
        ((hA.hadamard ih.1).add (hB.hadamard ih.2)).smul hp
      have hMinus : ((1/2 : ℝ) • (A.hadamard N+B.hadamard P)).PosSemidef :=
        ((hA.hadamard ih.2).add (hB.hadamard ih.1)).smul hp
      have heqPlus : (1/2 : ℝ) • (A.hadamard P+B.hadamard N) =
          faisalTensor J (insert i S)+faisalTensor Q (insert i S) := by
        ext v w
        rw [faisal_tensor_insert J i S hi, faisal_tensor_insert Q i S hi]
        simp [A, B, P, N, f, Matrix.hadamard_apply, Complex.real_smul]
        ring
      have heqMinus : (1/2 : ℝ) • (A.hadamard N+B.hadamard P) =
          faisalTensor J (insert i S)-faisalTensor Q (insert i S) := by
        ext v w
        rw [faisal_tensor_insert J i S hi, faisal_tensor_insert Q i S hi]
        simp [A, B, P, N, f, Matrix.hadamard_apply, Complex.real_smul]
        ring
      exact ⟨heqPlus ▸ hPlus, heqMinus ▸ hMinus⟩

/-- Input transpose on a Choi matrix, with the output indices kept in place. -/
def faisalChoiInputTranspose {ι η : Type*} (Q : Matrix (ι × η) (ι × η) ℂ) :
    Matrix (ι × η) (ι × η) ℂ :=
  Matrix.of fun v w => Q (w.1, v.2) (v.1, w.2)

/-- Complete copositivity in the Choi condition survives a tensor power. -/
theorem faisal_tensor_input_transpose_psd {ι η κ : Type*}
    [Fintype ι] [Fintype η] [Fintype κ] [DecidableEq κ]
    (Q : Matrix (ι × η) (ι × η) ℂ)
    (hQ : (faisalChoiInputTranspose Q).PosSemidef) (S : Finset κ) :
    (Matrix.of (fun v w : κ → ι × η =>
      faisalTensor Q S (fun i => ((w i).1, (v i).2))
        (fun i => ((v i).1, (w i).2)))).PosSemidef := by
  exact faisal_tensor_psd _ hQ S


/-- Multiplying two entrywise tensor powers contracts each word position separately. -/
theorem faisal_tensor_column_contract {ι η κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι ι ℂ) (U : Matrix ι η ℂ) (v : κ → ι) (w : κ → η) :
    ∑ z : κ → ι, faisalTensor J Finset.univ v z * (∏ i, U (z i) (w i)) =
      ∏ i, (J*U) (v i) (w i) := by
  classical
  simp only [faisalTensor, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => J (v i) a * U a (w i))).symm

/-- Agreement on an anchor column space survives every copy count. -/
theorem faisal_tensor_anchor_agreement {ι η κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J Q : Matrix ι ι ℂ) (U : Matrix ι η ℂ) (h : J*U = Q*U) :
    (faisalTensor J (Finset.univ : Finset κ) -
      faisalTensor Q (Finset.univ : Finset κ)) *
      (Matrix.of (fun (z : κ → ι) (w : κ → η) => ∏ i, U (z i) (w i))) = 0 := by
  classical
  ext v w
  rw [Matrix.sub_mul]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [faisal_tensor_column_contract J U, faisal_tensor_column_contract Q U, h, sub_self]


/-- One column for each output coordinate, scaled by an input test vector. -/
def faisalColumns {ι η : Type*} [DecidableEq η] (x : ι → ℂ) :
    Matrix (ι × η) η ℂ :=
  Matrix.of fun p r => if p.2 = r then x p.1 else 0

private def faisalPairedColumns {ι η : Type*} [DecidableEq η]
    (x : Bool → ι → ℂ) : Matrix (ι × η) (Bool × η) ℂ :=
  Matrix.of fun p r => (faisalColumns (x r.1)) p r.2

def faisalCompression {ι η β γ : Type*} [Fintype ι] [Fintype η]
    (J : Matrix (ι × η) (ι × η) ℂ)
    (U : Matrix (ι × η) β ℂ) (V : Matrix (ι × η) γ ℂ) : Matrix β γ ℂ :=
  Uᴴ * J * V

theorem faisal_column_entry {ι η : Type*}
    [Fintype ι] [Fintype η] [DecidableEq η] (J : Matrix (ι × η) (ι × η) ℂ)
    (x y : ι → ℂ) (r s : η) :
    faisalCompression J (faisalColumns x) (faisalColumns y) r s =
      ∑ a, ∑ b, star (x a) * (J (a,r) (b,s) * y b) := by
  classical
  rw [faisalCompression, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    faisalColumns, apply_ite, ite_mul, Finset.sum_ite_eq', Finset.mul_sum]

private theorem faisal_pair_entry {ι η : Type*}
    [Fintype ι] [Fintype η] [DecidableEq η] (J : Matrix (ι × η) (ι × η) ℂ)
    (x : Bool → ι → ℂ) (r s : Bool × η) :
    faisalCompression J (faisalPairedColumns x) (faisalPairedColumns x) r s =
      faisalCompression J (faisalColumns (x r.1)) (faisalColumns (x s.1)) r.2 s.2 := by
  simp [faisalCompression, Matrix.mul_apply, Matrix.conjTranspose_apply, faisalPairedColumns]

/-- The ordinary two-by-two block is a Choi congruence. -/
theorem faisal_ordinary_choi_block_psd {ι η : Type*}
    [Fintype ι] [Fintype η] [DecidableEq η] (J : Matrix (ι × η) (ι × η) ℂ)
    (hJ : J.PosSemidef) (z : Bool → ι → ℂ) :
    (Matrix.of fun r s : Bool × η =>
      faisalCompression J (faisalColumns (z r.1)) (faisalColumns (z s.1)) r.2 s.2).PosSemidef := by
  convert hJ.conjTranspose_mul_mul_same (faisalPairedColumns z) using 1
  ext r s
  exact (faisal_pair_entry J z r s).symm

/-- Input partial transpose reverses the order of the input test vectors
in a Choi compression and conjugates both. -/
theorem faisal_input_transpose_compression {ι η : Type*}
    [Fintype ι] [Fintype η] [DecidableEq η] (Q : Matrix (ι × η) (ι × η) ℂ)
    (x y : ι → ℂ) :
    faisalCompression (faisalChoiInputTranspose Q) (faisalColumns x) (faisalColumns y) =
      faisalCompression Q (faisalColumns (star y)) (faisalColumns (star x)) := by
  classical
  ext r s
  rw [faisal_column_entry, faisal_column_entry, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [faisalChoiInputTranspose]
  ring

/-- The anchored block from Faisal's Lemma 4 before replacing u by u - z. -/
theorem faisal_anchored_choi_block {ι η : Type*}
    [Fintype ι] [Fintype η] [DecidableEq η] (J Q : Matrix (ι × η) (ι × η) ℂ)
    (u z : ι → ℂ)
    (hminus : (J-Q).PosSemidef) (hQ : (faisalChoiInputTranspose Q).PosSemidef)
    (hAnchor : J * faisalColumns (star u) = Q * faisalColumns (star u)) :
    (Matrix.of (fun r s : Bool × η =>
      faisalCompression J (faisalColumns (star (if s.1 then z else u)))
        (faisalColumns (star (if r.1 then z else u))) r.2 s.2)).PosSemidef := by
  classical
  let x : Bool → ι → ℂ := fun b => if b then z else u
  let y : Bool → ι → ℂ := fun b => if b then star z else 0
  let R : Matrix (ι × η) (Bool × η) ℂ := faisalPairedColumns x
  let S : Matrix (ι × η) (Bool × η) ℂ := faisalPairedColumns y
  have hp : (faisalCompression (faisalChoiInputTranspose Q) R R +
      faisalCompression (J-Q) S S).PosSemidef :=
    (hQ.conjTranspose_mul_mul_same R).add (hminus.conjTranspose_mul_mul_same S)
  have hRight : (J-Q) * faisalColumns (η := η) (star u) = 0 := by
    rw [Matrix.sub_mul, hAnchor, sub_self]
  have hLeft : (faisalColumns (η := η) (star u))ᴴ * (J-Q) = 0 := by
    have h := congrArg Matrix.conjTranspose hRight
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hminus.isHermitian.eq] using h
  have hZero : faisalColumns (0 : ι → ℂ) = (0 : Matrix (ι × η) η ℂ) := by
    ext r s
    simp [faisalColumns]
  have hsum :
      faisalCompression (faisalChoiInputTranspose Q) R R + faisalCompression (J-Q) S S =
        Matrix.of (fun r s : Bool × η =>
          faisalCompression J (faisalColumns (star (x s.1))) (faisalColumns (star (x r.1))) r.2 s.2) := by
    ext r s
    rcases r with ⟨rb,r⟩
    rcases s with ⟨sb,s⟩
    simp only [R, S, Matrix.add_apply, Matrix.of_apply, faisal_pair_entry,
      faisal_input_transpose_compression]
    cases rb <;> cases sb <;> simp [x, y, hZero, faisalCompression]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hAnchor]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hAnchor]
    · rw [Matrix.mul_sub, sub_eq_zero] at hLeft
      rw [hLeft]
    · simp [Matrix.mul_sub, Matrix.sub_mul]
  exact hsum ▸ hp


/-- Collect the input and output word coordinates of a tensor Choi matrix. -/
noncomputable def faisalGroupedTensor {ι η κ : Type*} [Fintype κ]
    (J : Matrix (ι × η) (ι × η) ℂ) :
    Matrix ((κ → ι) × (κ → η)) ((κ → ι) × (κ → η)) ℂ :=
  (faisalTensor J (Finset.univ : Finset κ)).submatrix
    (fun p i => (p.1 i, p.2 i)) (fun p i => (p.1 i, p.2 i))

/-- The tensor power of an input vector. -/
noncomputable def faisalVectorPower {ι κ : Type*} [Fintype κ]
    (u : ι → ℂ) (z : κ → ι) : ℂ :=
  ∏ i, u (z i)

def faisalWordEquiv {ι η κ : Type*} :
    ((κ → ι) × (κ → η)) ≃ (κ → ι × η) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv z := funext fun i => Prod.eta (z i)

private theorem faisal_power_column_entry {ι η κ : Type*}
    [Fintype κ] [DecidableEq η] (u : ι → ℂ) (z : κ → ι × η) (w : κ → η) :
    faisalColumns (faisalVectorPower u) (faisalWordEquiv.symm z) w =
        ∏ i, faisalColumns u (z i) (w i) := by
  classical
  by_cases h : (fun i => (z i).2) = w
  · have hi (i : κ) : (z i).2 = w i := congrFun h i
    simp [faisalColumns, faisalWordEquiv, faisalVectorPower, hi]
  · have hn : ∃ i, (z i).2 ≠ w i := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i, hi⟩ := hn
    have hz : faisalColumns u (z i) (w i) = 0 := by simp [faisalColumns, hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [faisalColumns, faisalWordEquiv, h]

private theorem faisal_grouped_column_entry {ι η κ : Type*}
    [Fintype ι] [Fintype η] [Fintype κ] [DecidableEq κ] [DecidableEq η]
    (J : Matrix (ι × η) (ι × η) ℂ) (u : ι → ℂ)
    (p : (κ → ι) × (κ → η)) (w : κ → η) :
    (faisalGroupedTensor J * faisalColumns (faisalVectorPower u) :
      Matrix ((κ → ι) × (κ → η)) (κ → η) ℂ) p w =
        ∏ i, (J*faisalColumns u : Matrix (ι × η) η ℂ) (p.1 i,p.2 i) (w i) := by
  classical
  rw [Matrix.mul_apply]
  rw [Fintype.sum_equiv (faisalWordEquiv (ι := ι) (η := η) (κ := κ)) _
    (fun z => faisalTensor J Finset.univ (faisalWordEquiv p) z *
      ∏ i, faisalColumns u (z i) (w i)) (by
        intro z
        change faisalTensor J Finset.univ (faisalWordEquiv p) (faisalWordEquiv z) * _ = _
        rw [← faisal_power_column_entry u (faisalWordEquiv z) w, Equiv.symm_apply_apply])]
  exact faisal_tensor_column_contract J (faisalColumns u) (faisalWordEquiv p) w

/-- Compressing a tensor Choi matrix on two product input vectors
gives the product of the single-site compressed matrix entries. -/
theorem faisal_grouped_compression_entry {ι η κ : Type*}
    [Fintype ι] [Fintype η] [Fintype κ] [DecidableEq κ] [DecidableEq η]
    (J : Matrix (ι × η) (ι × η) ℂ) (x y : ι → ℂ) (r c : κ → η) :
    ((faisalColumns (faisalVectorPower (κ := κ) x))ᴴ * faisalGroupedTensor (κ := κ) J *
      faisalColumns (faisalVectorPower (κ := κ) y) : Matrix (κ → η) (κ → η) ℂ) r c =
      ∏ i, ((faisalColumns x)ᴴ * J * faisalColumns y : Matrix η η ℂ) (r i) (c i) := by
  classical
  calc
    _ = ∑ z : ((κ → ι) × (κ → η)),
          star (faisalColumns (faisalVectorPower (κ := κ) x) z r) *
            (faisalGroupedTensor (κ := κ) J * faisalColumns (faisalVectorPower (κ := κ) y) :
              Matrix ((κ → ι) × (κ → η)) (κ → η) ℂ) z c := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    _ = ∑ z : κ → ι × η, ∏ i,
          star (faisalColumns x (z i) (r i)) *
            (J * faisalColumns y : Matrix (ι × η) η ℂ) (z i) (c i) := by
      apply Fintype.sum_equiv (faisalWordEquiv (ι := ι) (η := η) (κ := κ))
      intro z
      have hx := faisal_power_column_entry x (faisalWordEquiv z) r
      rw [Equiv.symm_apply_apply] at hx
      rw [hx, faisal_grouped_column_entry J y, star_prod, ← Finset.prod_mul_distrib]
      rfl
    _ = ∏ i : κ, ∑ p : ι × η, star (faisalColumns x p (r i)) *
          (J * faisalColumns y : Matrix (ι × η) η ℂ) p (c i) :=
      (Fintype.prod_sum (fun (i : κ) (p : ι × η) => star (faisalColumns x p (r i)) *
        (J * faisalColumns y : Matrix (ι × η) η ℂ) p (c i))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rfl

/-- The sign-reversed anchored Choi block is positive for every copy count
when the four single-copy certificate conditions hold. -/
theorem faisal_all_copy_anchored_choi_block {ι η κ : Type*}
    [Fintype ι] [Fintype η] [Fintype κ] [DecidableEq κ] [DecidableEq η]
    (J Q : Matrix (ι × η) (ι × η) ℂ) (u : ι → ℂ) (z : (κ → ι) → ℂ)
    (hplus : (J+Q).PosSemidef) (hminus : (J-Q).PosSemidef)
    (hQ : (faisalChoiInputTranspose Q).PosSemidef)
    (hAnchor : J * faisalColumns (star u) = Q * faisalColumns (star u)) :
    (Matrix.of (fun r s : Bool × (κ → η) =>
      faisalCompression (faisalGroupedTensor J)
        (faisalColumns (star (if s.1 then z else faisalVectorPower u)))
        (faisalColumns (star (if r.1 then z else faisalVectorPower u))) r.2 s.2)).PosSemidef := by
  classical
  let f (p : (κ → ι) × (κ → η)) (i : κ) := (p.1 i, p.2 i)
  have h₁ : (faisalGroupedTensor J - faisalGroupedTensor Q :
      Matrix ((κ → ι) × (κ → η)) _ ℂ).PosSemidef := by
    have hd := ((faisal_tensor_sandwich J Q hplus hminus
      (Finset.univ : Finset κ)).2).submatrix f
    simpa [faisalGroupedTensor, f, Matrix.submatrix_sub] using hd
  have h₂ : (faisalChoiInputTranspose (faisalGroupedTensor Q) :
      Matrix ((κ → ι) × (κ → η)) _ ℂ).PosSemidef := by
    exact (faisal_tensor_input_transpose_psd Q hQ (Finset.univ : Finset κ)).submatrix f
  have hu : (star (faisalVectorPower (κ := κ) u)) = faisalVectorPower (star u) := by
    funext p
    simp [faisalVectorPower, star_prod]
  refine faisal_anchored_choi_block _ _ _ _ h₁ h₂ ?_
  rw [hu]
  ext p w
  rw [faisal_grouped_column_entry, faisal_grouped_column_entry, hAnchor]


private def faisalSpectatorIndex {ι η α β : Type*} (b : β)
    (p : α × (ι × η)) : (ι × α) × (η × β) :=
  ((p.2.1, p.1), (p.2.2, b))

/-- Contract a spectator input against a vector and trace its output. -/
def faisalSpectatorCut {ι η α β : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
    (M : Matrix ((ι × α) × (η × β)) ((ι × α) × (η × β)) ℂ)
    (v : α → ℂ) : Matrix (ι × η) (ι × η) ℂ :=
  ∑ b, faisalCompression
    (M.submatrix (faisalSpectatorIndex b) (faisalSpectatorIndex b))
    (faisalColumns v) (faisalColumns v)

theorem faisal_spectator_entry {ι η α β : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
    (M : Matrix ((ι × α) × (η × β)) ((ι × α) × (η × β)) ℂ)
    (v : α → ℂ) (r s : ι × η) :
    faisalSpectatorCut M v r s =
      ∑ b, ∑ a, ∑ c, star (v a) * (M ((r.1,a),(r.2,b)) ((s.1,c),(s.2,b)) * v c) := by
  simp [faisalSpectatorCut, Matrix.sum_apply, faisal_column_entry, faisalSpectatorIndex]

private theorem faisal_spectator_psd {ι η α β : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
    (M : Matrix ((ι × α) × (η × β)) ((ι × α) × (η × β)) ℂ)
    (v : α → ℂ) (h : M.PosSemidef) : (faisalSpectatorCut M v).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro b _
  exact (h.submatrix (faisalSpectatorIndex b)).conjTranspose_mul_mul_same (faisalColumns v)

/-- The spectator input vector is conjugated when the input indices are transposed. -/
theorem faisal_spectator_input_transpose {ι η α β : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
    (M : Matrix ((ι × α) × (η × β)) ((ι × α) × (η × β)) ℂ)
    (v : α → ℂ) :
    faisalChoiInputTranspose (faisalSpectatorCut M v) =
      faisalSpectatorCut (faisalChoiInputTranspose M) (star v) := by
  classical
  ext r s
  simp only [faisalChoiInputTranspose, Matrix.of_apply, faisal_spectator_entry]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  simp
  ring

private theorem faisal_spectator_anchor_zero {ι η α β : Type*} [Fintype α]
    [Fintype β] [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
    [DecidableEq β]
    (D : Matrix ((ι × α) × (η × β)) ((ι × α) × (η × β)) ℂ)
    (u : ι → ℂ) (v : α → ℂ)
    (h : D * faisalColumns (η := η × β) (fun x : ι × α => u x.1 * v x.2) = 0) :
    faisalSpectatorCut D v * faisalColumns (η := η) u = 0 := by
  classical
  ext p s
  have hrow (b : β) (a : α) :
      ∑ j : ι, ∑ c : α, D ((p.1,a),(p.2,b)) ((j,c),(s,b)) * (u j * v c) = 0 := by
    have he := congrArg
      (fun M : Matrix ((ι × α) × (η × β)) (η × β) ℂ => M ((p.1,a),(p.2,b)) (s,b)) h
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, faisalColumns, mul_ite,
      Finset.sum_ite_eq'] using he
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, faisalColumns, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_apply]
  calc
    _ = ∑ j : ι, ∑ b : β, ∑ a : α, ∑ c : α,
        star (v a) * (D ((p.1,a),(p.2,b)) ((j,c),(s,b)) * (u j * v c)) := by
      simp only [faisal_spectator_entry, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = ∑ b : β, ∑ a : α, star (v a) *
        (∑ j : ι, ∑ c : α, D ((p.1,a),(p.2,b)) ((j,c),(s,b)) * (u j * v c)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = 0 := by simp [hrow]

/-- All four Choi certificate conditions pass to a spectator contraction
whenever the anchor factors across the retained and spectator inputs. -/
theorem faisal_spectator_certificate {ι η α β : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] [DecidableEq β]
    (J Q : Matrix ((ι × α) × (η × β)) ((ι × α) × (η × β)) ℂ) (u : ι → ℂ) (v : α → ℂ)
    (hplus : (J+Q).PosSemidef) (hminus : (J-Q).PosSemidef)
    (hQ : (faisalChoiInputTranspose Q).PosSemidef)
    (hAnchor : J * faisalColumns (fun x : ι × α => u x.1 * v x.2) =
      Q * faisalColumns (fun x : ι × α => u x.1 * v x.2)) :
    (faisalSpectatorCut J v + faisalSpectatorCut Q v).PosSemidef ∧
      (faisalSpectatorCut J v - faisalSpectatorCut Q v).PosSemidef ∧
      (faisalChoiInputTranspose (faisalSpectatorCut Q v)).PosSemidef ∧
      faisalSpectatorCut J v * faisalColumns u = faisalSpectatorCut Q v * faisalColumns u := by
  have hAdd : faisalSpectatorCut (J+Q) v =
      faisalSpectatorCut J v + faisalSpectatorCut Q v := by
    ext r s
    simp only [faisal_spectator_entry, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  have hSub : faisalSpectatorCut (J-Q) v =
      faisalSpectatorCut J v - faisalSpectatorCut Q v := by
    ext r s
    simp only [faisal_spectator_entry, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  refine ⟨hAdd ▸ faisal_spectator_psd _ _ hplus, hSub ▸ faisal_spectator_psd _ _ hminus,
    ?_, ?_⟩
  · rw [faisal_spectator_input_transpose]
    exact faisal_spectator_psd _ _ hQ
  · apply sub_eq_zero.mp
    rw [← Matrix.sub_mul, ← hSub]
    apply faisal_spectator_anchor_zero
    rw [Matrix.sub_mul, hAnchor, sub_self]

end WernerNPT
