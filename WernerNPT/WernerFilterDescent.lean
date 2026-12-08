import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix BigOperators
open scoped ComplexOrder

namespace WernerNPT

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- The matrix of a pair of local linear maps in paired coordinates. -/
def wernerLocalProduct (A : Matrix α γ ℂ) (B : Matrix β δ ℂ) :
    Matrix (α × β) (γ × δ) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

/-- Partial transpose on the second register in its computational basis. -/
def wernerBobTranspose (K : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun i j => K (i.1,j.2) (j.1,i.2)

omit [Fintype α] [Fintype β] in
/-- This involution exchanges the two Bob summation indices in a
congruence while retaining the order of Alice's indices. -/
private def swapBobIndices : ((α × β) × (α × β)) ≃ ((α × β) × (α × β)) where
  toFun ij := ((ij.1.1,ij.2.2),(ij.2.1,ij.1.2))
  invFun ij := ((ij.1.1,ij.2.2),(ij.2.1,ij.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype γ] [Fintype δ] in
/-- Pulling back a partial transpose through a product filter conjugates
the filter on Bob's register. -/
theorem werner_bob_transpose_local_compress (K : Matrix (α × β) (α × β) ℂ)
    (A : Matrix α γ ℂ) (B : Matrix β δ ℂ) :
    wernerBobTranspose ((wernerLocalProduct A (B.map (starRingEnd ℂ)))ᴴ *
      K * wernerLocalProduct A (B.map (starRingEnd ℂ))) =
      (wernerLocalProduct A B)ᴴ * wernerBobTranspose K * wernerLocalProduct A B := by
  classical
  ext i j
  simp only [wernerBobTranspose, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  let f (p : (α × β) × (α × β)) :=
    (wernerLocalProduct A (B.map (starRingEnd ℂ)))ᴴ (i.1,j.2) p.2 *
      K p.2 p.1 * wernerLocalProduct A (B.map (starRingEnd ℂ)) p.1 (j.1,i.2)
  let g (p : (α × β) × (α × β)) :=
    (wernerLocalProduct A B)ᴴ i p.2 * K (p.2.1,p.1.2) (p.1.1,p.2.2) *
      wernerLocalProduct A B p.1 j
  change (∑ a, ∑ b, f (a,b)) = ∑ a, ∑ b, g (a,b)
  calc
    _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
    _ = ∑ p, g p := by
      apply Fintype.sum_equiv swapBobIndices
      intro p
      simp [f, g, swapBobIndices, wernerLocalProduct, Matrix.conjTranspose_apply,
        Matrix.map_apply, star_mul]
      ring
    _ = _ := Fintype.sum_prod_type g

variable [DecidableEq γ]

/-- Unnormalized Bell vector in the compressed registers. -/
def wernerFilterBell (i : γ × γ) : ℂ := if i.1 = i.2 then 1 else 0

/-- The flip reverses the order of the two equal-dimensional factors. -/
def wernerFilterFlip : Matrix (γ × γ) (γ × γ) ℂ :=
  Matrix.of fun i j => if i = (j.2,j.1) then 1 else 0

omit [Fintype α] [Fintype β] in
/-- The image of the unnormalized Bell vector is the coefficient
vector with Schmidt factors given by the columns of the two maps. -/
theorem werner_local_product_bell (A : Matrix α γ ℂ) (B : Matrix β γ ℂ) :
    (wernerLocalProduct A B) *ᵥ (wernerFilterBell : γ × γ → ℂ) =
      fun a => ∑ k, A a.1 k * B a.2 k := by
  funext a
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, wernerLocalProduct,
    wernerFilterBell, mul_ite]

/-- The flip trace is the Bell expectation after partial transposition. -/
theorem werner_filter_flip_trace (R : Matrix (γ × γ) (γ × γ) ℂ) :
    (wernerFilterFlip * R).trace =
      dotProduct (star wernerFilterBell) ((wernerBobTranspose R) *ᵥ wernerFilterBell) := by
  classical
  have hflip (i : γ × γ) : ∀ j : γ × γ, i = (j.2,j.1) ↔ j = (i.2,i.1) := by
    rintro ⟨a,b⟩
    rcases i with ⟨c,d⟩
    simp only [Prod.mk.injEq]
    tauto
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, wernerFilterFlip,
    Matrix.of_apply, hflip, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp [Matrix.mulVec, dotProduct, wernerFilterBell, wernerBobTranspose,
    Fintype.sum_prod_type, Finset.mul_sum, mul_ite, ite_mul]
  exact Finset.sum_comm

/-- A complex Schmidt-factorized test can be encoded as the swap
expectation of a physical local compression of the original matrix. -/
theorem werner_filter_swap_eq_rank_test (K : Matrix (α × β) (α × β) ℂ)
    (A : Matrix α γ ℂ) (B : Matrix β γ ℂ) :
    let L := wernerLocalProduct A (B.map (starRingEnd ℂ))
    let ψ : α × β → ℂ := fun a => ∑ k, A a.1 k * B a.2 k
    (wernerFilterFlip * (Lᴴ * K * L)).trace =
      dotProduct (star ψ) ((wernerBobTranspose K) *ᵥ ψ) := by
  dsimp only
  rw [werner_filter_flip_trace, werner_bob_transpose_local_compress,
    ← werner_local_product_bell A B]
  let P := wernerLocalProduct A B
  change dotProduct (star wernerFilterBell) ((Pᴴ * wernerBobTranspose K * P) *ᵥ
      wernerFilterBell) =
    dotProduct (star (P *ᵥ wernerFilterBell)) (wernerBobTranspose K *ᵥ (P *ᵥ wernerFilterBell))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  funext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
    star_mul, mul_comm]

omit [DecidableEq γ] in
/-- A local compression of a positive state is positive, including the
compression that encodes the swap expectation of a rank-three test. -/
theorem werner_filter_compress_positive (K : Matrix (α × β) (α × β) ℂ)
    (hK : K.PosSemidef) (A : Matrix α γ ℂ) (B : Matrix β γ ℂ) :
    let L := wernerLocalProduct A (B.map (starRingEnd ℂ))
    (Lᴴ * K * L).PosSemidef :=
  hK.conjTranspose_mul_mul_same _

/-- A negative Schmidt-factorized test gives a nonzero positive
compression with strictly negative flip expectation. -/
theorem werner_filter_of_negative_rank_test
    (K : Matrix (α × β) (α × β) ℂ) (hK : K.PosSemidef)
    (A : Matrix α γ ℂ) (B : Matrix β γ ℂ)
    (hneg : let ψ : α × β → ℂ := fun a => ∑ k, A a.1 k * B a.2 k
      (dotProduct (star ψ) (wernerBobTranspose K *ᵥ ψ)).re < 0) :
    ∃ R : Matrix (γ × γ) (γ × γ) ℂ,
      R.PosSemidef ∧ 0 < R.trace.re ∧ (wernerFilterFlip * R).trace.re < 0 := by
  classical
  let L := wernerLocalProduct A (B.map (starRingEnd ℂ))
  let R := Lᴴ * K * L
  have hR : R.PosSemidef := werner_filter_compress_positive K hK A B
  have hflip : (wernerFilterFlip * R).trace.re < 0 := by
    dsimp only [R, L]
    rw [werner_filter_swap_eq_rank_test]
    exact hneg
  have hnonzero : R ≠ 0 := by
    intro h
    simp [h] at hflip
  have htrace : 0 < R.trace := lt_of_le_of_ne hR.trace_nonneg
    (Ne.symm (fun h => hnonzero (hR.trace_eq_zero_iff.mp h)))
  exact ⟨R, hR, (Complex.pos_iff.mp htrace).1, hflip⟩

/-- If a three-dimensional filter succeeds, the normalized negative
flip expectation required for the fixed qutrit parameter is explicit.
Here `(1+3*η)/(3+η)` is the Werner parameter after twirling. -/
theorem werner_filter_parameter_threshold (η ε : ℝ) (hη : 0 ≤ η)
    (hε : ε < 8) :
    (1+ε)/3 ≤ (1+3*η)/(3+η) ↔ (3*ε)/(8-ε) ≤ η := by
  have hden : 0 < 3+η := by linarith
  have hden' : 0 < 8-ε := by linarith
  rw [le_div_iff₀ hden, div_le_iff₀ hden']
  have hscale : ((1+ε)/3*(3+η) - (1+3*η))*3 = 3*ε-η*(8-ε) := by ring
  constructor
  · intro h
    have h' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num : (0 : ℝ) ≤ 3)
    rw [hscale] at h'
    exact sub_nonpos.mp h'
  · intro h
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ (by norm_num : (0 : ℝ) < 3)
    rw [hscale]
    exact sub_nonpos.mpr h

/-- Unnormalized antisymmetric Bell vector in the two-qubit register. -/
def wernerFilterSinglet : Fin 2 × Fin 2 → ℂ :=
  fun i => if i = (0,1) then 1 else if i = (1,0) then -1 else 0

/-- The swap equals the identity minus twice the singlet projector.
Taking its trace against a state gives the singlet fidelity test. -/
theorem werner_qubit_flip_singlet (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (wernerFilterFlip * R).trace =
      R.trace - dotProduct (star wernerFilterSinglet) (R *ᵥ wernerFilterSinglet) := by
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, wernerFilterFlip, wernerFilterSinglet]
  ring

/-- A negative Schmidt-rank-two test supplies a positive two-qubit
compression whose normalized singlet fidelity exceeds one half. -/
theorem werner_filter_singlet_of_negative_rank_two
    (K : Matrix (α × β) (α × β) ℂ) (hK : K.PosSemidef)
    (A : Matrix α (Fin 2) ℂ) (B : Matrix β (Fin 2) ℂ)
    (hneg : let ψ : α × β → ℂ := fun a => ∑ k, A a.1 k * B a.2 k
      (dotProduct (star ψ) (wernerBobTranspose K *ᵥ ψ)).re < 0) :
    ∃ R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      R.PosSemidef ∧ 0 < R.trace.re ∧
        1/2 < (dotProduct (star wernerFilterSinglet) (R *ᵥ wernerFilterSinglet)).re /
          (2*R.trace.re) := by
  obtain ⟨R,hR,htrace,hflip⟩ := werner_filter_of_negative_rank_test K hK A B hneg
  refine ⟨R,hR,htrace,?_⟩
  have htwo : 0 < 2 * R.trace.re := mul_pos (by norm_num) htrace
  apply (lt_div_iff₀ htwo).mpr
  rw [werner_qubit_flip_singlet, Complex.sub_re] at hflip
  linarith only [hflip]

end WernerNPT
