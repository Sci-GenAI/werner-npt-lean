import WernerNPT.PhysicalBridge
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT

variable {ι α β γ δ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Boundary entries of one arm, viewed as physical word vectors. -/
def wernerCutSingleWord (U : α → NPT.Idx ι 3 → ℂ) : Prop :=
  ∃ f : NPT.Idx ι 3 → ℂ, ∃ c : α → ℂ, ∀ i a, U i a = c i * f a

omit [Fintype α] in
/-- Scalar bonds at the two endpoints give a single boundary word. -/
theorem werner_cut_scalar_word [Unique α] (U : α → NPT.Idx ι 3 → ℂ) :
    wernerCutSingleWord U := by
  refine ⟨U default, fun _ => 1, ?_⟩
  intro i a
  rw [Subsingleton.elim i (default : α), one_mul]

/-- Two arms can share a physical space spanned by two word vectors. -/
def wernerCutSharedWords (U : α → NPT.Idx ι 3 → ℂ)
    (W : γ → NPT.Idx ι 3 → ℂ) : Prop :=
  ∃ f : Fin 2 → NPT.Idx ι 3 → ℂ, ∃ c : α → Fin 2 → ℂ, ∃ d : γ → Fin 2 → ℂ,
    (∀ i a, U i a = ∑ k, c i k * f k a) ∧
    (∀ j a, W j a = ∑ k, d j k * f k a)

/-- A Choi test coefficient contracts both boundary-entry families. -/
noncomputable def wernerCutContract (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (z : α → β → ℂ) (a b : NPT.Idx ι 3) : ℂ :=
  ∑ i, ∑ j, U i a * z i j * V j b

private theorem werner_cut_contract_swap (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (z : α → β → ℂ) (a b : NPT.Idx ι 3) :
    wernerCutContract U V z a b =
      wernerCutContract V U (fun j i => z i j) b a := by
  unfold wernerCutContract
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem werner_cut_one_factor (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (z : α → β → ℂ)
    (h : wernerCutSingleWord U ∨ wernerCutSingleWord V) :
    ∃ f g : NPT.Idx ι 3 → ℂ, ∀ a b, wernerCutContract U V z a b = f a * g b := by
  rcases h with ⟨f, c, hc⟩ | ⟨g, c, hc⟩
  · refine ⟨f, fun b => ∑ i, ∑ j, c i * z i j * V j b, ?_⟩
    intro a b
    simp only [wernerCutContract, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine ⟨fun a => ∑ i, ∑ j, U i a * z i j * c j, g, ?_⟩
    intro a b
    simp only [wernerCutContract, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem werner_cut_factor_shared (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (z : α → β → ℂ)
    (f : Fin 2 → NPT.Idx ι 3 → ℂ) (c : α → Fin 2 → ℂ)
    (h : ∀ i a, U i a = ∑ k, c i k * f k a) (a b : NPT.Idx ι 3) :
    wernerCutContract U V z a b =
      ∑ k, f k a * ∑ i, ∑ j, c i k * z i j * V j b := by
  calc
    _ = ∑ i, ∑ j, ∑ k, f k a * (c i k * z i j * V j b) := by
      simp only [wernerCutContract, h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ i, ∑ k, ∑ j, f k a * (c i k * z i j * V j b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, f k a * (c i k * z i j * V j b) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- The coupled boundary test has Schmidt rank at most two. This
includes either one word vector per dyad or one shared two-word space. -/
theorem werner_cut_two_product_terms (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (W : γ → NPT.Idx ι 3 → ℂ)
    (X : δ → NPT.Idx ι 3 → ℂ) (z : α → β → ℂ) (w : γ → δ → ℂ)
    (h : ((wernerCutSingleWord U ∨ wernerCutSingleWord V) ∧
          (wernerCutSingleWord W ∨ wernerCutSingleWord X)) ∨
        wernerCutSharedWords U W ∨ wernerCutSharedWords V X) :
    HasTwoProductTerms (fun a =>
      wernerCutContract U V z a.1 a.2 + wernerCutContract W X w a.1 a.2) := by
  rcases h with ⟨h₁,h₂⟩ | h | h
  · obtain ⟨f₁,g₁,e₁⟩ := werner_cut_one_factor U V z h₁
    obtain ⟨f₂,g₂,e₂⟩ := werner_cut_one_factor W X w h₂
    refine ⟨fun a => ![f₁ a,f₂ a], fun b => ![g₁ b,g₂ b], ?_⟩
    intro a b
    simp [e₁, e₂, Fin.sum_univ_two]
  · obtain ⟨f,c,d,h₁,h₂⟩ := h
    refine ⟨fun a k => f k a, fun b k =>
      (∑ i, ∑ j, c i k * z i j * V j b) + ∑ i, ∑ j, d i k * w i j * X j b, ?_⟩
    intro a b
    change wernerCutContract U V z a b + wernerCutContract W X w a b = _
    rw [werner_cut_factor_shared U V z f c h₁, werner_cut_factor_shared W X w f d h₂]
    simp only [mul_add, Finset.sum_add_distrib]
  · obtain ⟨f,c,d,h₁,h₂⟩ := h
    refine ⟨fun a k =>
      (∑ j, ∑ i, c j k * z i j * U i a) + ∑ j, ∑ i, d j k * w i j * W i a,
      fun b k => f k b, ?_⟩
    intro a b
    change wernerCutContract U V z a b + wernerCutContract W X w a b = _
    rw [werner_cut_contract_swap U V, werner_cut_contract_swap W X,
      werner_cut_factor_shared V U (fun j i => z i j) f c h₁,
      werner_cut_factor_shared X W (fun j i => w i j) f d h₂]
    simp only [add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (·+·) ?_ ?_
    all_goals
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _

/-- Columns of the pullback from the block-diagonal virtual Choi space. -/
def wernerCutJointColumns (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (W : γ → NPT.Idx ι 3 → ℂ)
    (X : δ → NPT.Idx ι 3 → ℂ) :
    Matrix (QutritBipartiteIndex ι) ((α × β) ⊕ (γ × δ)) ℂ :=
  Matrix.of fun a c => match c with
    | .inl (i,j) => U i a.1 * V j a.2
    | .inr (i,j) => W i a.1 * X j a.2

private theorem werner_cut_columns_apply (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (W : γ → NPT.Idx ι 3 → ℂ)
    (X : δ → NPT.Idx ι 3 → ℂ) (z : (α × β) ⊕ (γ × δ) → ℂ) :
    wernerCutJointColumns U V W X *ᵥ z = fun a =>
      wernerCutContract U V (fun i j => z (.inl (i,j))) a.1 a.2 +
      wernerCutContract W X (fun i j => z (.inr (i,j))) a.1 a.2 := by
  funext a
  simp [Matrix.mulVec, dotProduct, wernerCutJointColumns, wernerCutContract,
    Fintype.sum_sum_type, Fintype.sum_prod_type, mul_right_comm]

variable [Fintype ι]

theorem werner_cut_congruence_expectation {κ : Type*} [Fintype κ]
    [DecidableEq ι]
    (K : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℝ)
    (P : Matrix (QutritBipartiteIndex ι) κ ℂ) (z : κ → ℂ) :
    (star z ⬝ᵥ ((Pᴴ * K.map ((↑) : ℝ → ℂ) * P) *ᵥ z)).re =
      wernerPhysicalExpectation K (P *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    ← Matrix.star_mulVec]
  unfold wernerPhysicalExpectation
  rw [dot_mulVec_eq_sum_sum]
  simp only [Complex.re_sum, Pi.star_apply, Matrix.map_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  let u : ℂ := (P *ᵥ z) a
  let v : ℂ := (P *ᵥ z) b
  change (star u * (K a b : ℂ) * v).re = K a b * (star u * v).re
  calc
    _ = ((K a b : ℂ) * (star u * v)).re := congrArg Complex.re (by ring)
    _ = _ := by simp [Complex.mul_re]

/-- This finite-copy physical rank-two premise makes every quadratic
test of the rectangular joint Choi compression nonnegative. -/
theorem werner_cut_joint_choi_nonneg [DecidableEq ι] (t : ℝ) (ht : 0 < 9-3*t)
    (hEP : NPT.EP ι 3 t) (U : α → NPT.Idx ι 3 → ℂ)
    (V : β → NPT.Idx ι 3 → ℂ) (W : γ → NPT.Idx ι 3 → ℂ)
    (X : δ → NPT.Idx ι 3 → ℂ)
    (h : ((wernerCutSingleWord U ∨ wernerCutSingleWord V) ∧
          (wernerCutSingleWord W ∨ wernerCutSingleWord X)) ∨
          wernerCutSharedWords U W ∨ wernerCutSharedWords V X)
    (z : (α × β) ⊕ (γ × δ) → ℂ) :
    let P := wernerCutJointColumns U V W X
    let K := tensorWernerPartialTranspose (tensorQutritWerner (ι := ι) t)
    0 ≤ (star z ⬝ᵥ ((Pᴴ * K.map ((↑) : ℝ → ℂ) * P) *ᵥ z)).re := by
  dsimp
  rw [werner_cut_congruence_expectation, werner_cut_columns_apply]
  let C : NPT.Op ι 3 := Matrix.of fun a b =>
    wernerCutContract U V (fun i j => z (.inl (i,j))) a b +
    wernerCutContract W X (fun i j => z (.inr (i,j))) a b
  change 0 ≤ wernerPhysicalExpectation _ (fun a => C a.1 a.2)
  rw [tensor_werner_expectation_eq_q]
  have hr : NPT.RankLE2 C := (vectorized_two_product_terms_iff C).mp
    (werner_cut_two_product_terms U V W X _ _ h)
  exact div_nonneg (hEP C hr) (pow_nonneg ht.le _)

/-- Adjacent rectangular intervals compose with a common paired
Kraus label, independent of all six virtual dimensions. -/
theorem werner_cut_rectangular_kraus_comp
    {σ τ ℓ₀ ℓ₁ ℓ₂ r₀ r₁ r₂ : Type*}
    [Fintype σ] [Fintype τ] [Fintype ℓ₁] [Fintype r₁]
    (L₁ : σ → Matrix ℓ₁ ℓ₀ ℂ) (R₁ : σ → Matrix r₁ r₀ ℂ)
    (L₂ : τ → Matrix ℓ₂ ℓ₁ ℂ) (R₂ : τ → Matrix r₂ r₁ ℂ) :
    (∑ i, (L₂ i).map (starRingEnd ℂ) ⊗ₖ R₂ i) *
        (∑ j, (L₁ j).map (starRingEnd ℂ) ⊗ₖ R₁ j) =
      ∑ p : τ × σ, (L₂ p.1 * L₁ p.2).map (starRingEnd ℂ) ⊗ₖ (R₂ p.1 * R₁ p.2) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul,
    ← Matrix.map_mul, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- There is a common cut for two selected arms even if the other
two are nonscalar throughout the window. -/
theorem werner_cut_two_windows {κ : Type*} [DecidableEq κ]
    (window bad₁ bad₂ : Finset κ) (h : bad₁.card+bad₂.card < window.card) :
    ∃ i ∈ window, i ∉ bad₁ ∧ i ∉ bad₂ := by
  have hc := (Finset.card_union_le bad₁ bad₂).trans_lt h
  have hn : ¬ window ⊆ bad₁ ∪ bad₂ := fun hh =>
    (not_lt_of_ge (Finset.card_le_card hh)) hc
  obtain ⟨i, hi, hb⟩ := Finset.not_subset.mp hn
  exact ⟨i, hi, by simpa only [Finset.mem_union, not_or] using hb⟩

/-- Moving the first cut around a rectangular cycle preserves all
positive-power traces, even when the endpoint dimensions differ. -/
theorem werner_cut_rectangular_trace {κ ξ R : Type*} [Fintype κ] [Fintype ξ]
    [DecidableEq κ] [DecidableEq ξ] [CommSemiring R]
    (A : Matrix κ ξ R) (B : Matrix ξ κ R) (n : ℕ) :
    ((A*B)^(n+1)).trace = ((B*A)^(n+1)).trace := by
  have hp (k : ℕ) : (A*B)^k*A = A*(B*A)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc (A*B), ih]
      simp only [Matrix.mul_assoc]
  calc
    _ = (((A*B)^n*A)*B).trace := by rw [pow_succ, Matrix.mul_assoc]
    _ = (B*(A*(B*A)^n)).trace := by rw [hp, Matrix.trace_mul_comm]
    _ = _ := by rw [← Matrix.mul_assoc, ← pow_succ']

end WernerNPT
