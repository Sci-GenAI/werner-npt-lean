import WernerNPT.WernerFilterDescent
import WernerNPT.FaisalRankOneBlocks

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Positivity against every complex vector with two Schmidt terms.
The two local matrices are arbitrary two-column factors. -/
def WernerRankTwoNonnegative (M : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∀ (A : Matrix α (Fin 2) ℂ) (B : Matrix β (Fin 2) ℂ),
    let ψ := wernerLocalProduct A B *ᵥ wernerFilterBell
    0 ≤ (faisalPairing M ψ ψ).re

theorem werner_local_product_mul {ε ζ : Type*}
    (A : Matrix α γ ℂ) (B : Matrix β δ ℂ) (X : Matrix γ ε ℂ) (Y : Matrix δ ζ ℂ) :
    wernerLocalProduct A B * wernerLocalProduct X Y = wernerLocalProduct (A*X) (B*Y) := by
  change (A⊗ₖB)*(X⊗ₖY) = (A*X)⊗ₖ(B*Y)
  rw [← Matrix.mul_kronecker_mul]

/-- Local congruence preserves rank-two nonnegativity. -/
theorem werner_rank_two_nonnegative_local {M : Matrix (α × β) (α × β) ℂ}
    (hM : WernerRankTwoNonnegative M) (A : Matrix α γ ℂ) (B : Matrix β δ ℂ) :
    WernerRankTwoNonnegative ((wernerLocalProduct A B)ᴴ*M*wernerLocalProduct A B) := by
  intro X Y
  dsimp only
  unfold faisalPairing
  rw [faisal_pairing_congruence, Matrix.mulVec_mulVec, werner_local_product_mul]
  exact hM (A*X) (B*Y)

/-- A product filter on the physical state preserves nonnegativity
of the partial transpose on the entire genuine rank-two class. -/
theorem werner_rank_two_nonnegative_physical_filter
    {M : Matrix (α × β) (α × β) ℂ}
    (hM : WernerRankTwoNonnegative (wernerBobTranspose M))
    (A : Matrix α γ ℂ) (B : Matrix β δ ℂ) :
    WernerRankTwoNonnegative
      (wernerBobTranspose ((wernerLocalProduct A B)ᴴ*M*wernerLocalProduct A B)) := by
  have hB : (B.map (starRingEnd ℂ)).map (starRingEnd ℂ) = B := by
    ext i j
    simp only [Matrix.map_apply, starRingEnd_apply, star_star]
  have h := werner_bob_transpose_local_compress M A (B.map (starRingEnd ℂ))
  rw [hB] at h
  rw [h]
  exact werner_rank_two_nonnegative_local hM A (B.map (starRingEnd ℂ))

theorem werner_rank_two_nonnegative_add {M N : Matrix (α × β) (α × β) ℂ}
    (hM : WernerRankTwoNonnegative M) (hN : WernerRankTwoNonnegative N) :
    WernerRankTwoNonnegative (M+N) := by
  intro A B
  dsimp only
  simpa only [faisalPairing, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    using add_nonneg (hM A B) (hN A B)

/-- A finite sum of physical product-filter branches retains the
partial-transpose constraint tested by every rank-two vector. -/
theorem werner_rank_two_nonnegative_separable_filter {ζ : Type*} [Fintype ζ]
    {M : Matrix (α × β) (α × β) ℂ}
    (hM : WernerRankTwoNonnegative (wernerBobTranspose M))
    (A : ζ → Matrix α γ ℂ) (B : ζ → Matrix β δ ℂ) :
    WernerRankTwoNonnegative (wernerBobTranspose
      (∑ i, (wernerLocalProduct (A i) (B i))ᴴ*M*wernerLocalProduct (A i) (B i))) := by
  classical
  let R i := (wernerLocalProduct (A i) (B i))ᴴ*M*wernerLocalProduct (A i) (B i)
  have h (S : Finset ζ) : WernerRankTwoNonnegative (wernerBobTranspose (∑ i ∈ S, R i)) := by
    induction S using Finset.induction_on with
    | empty =>
        have hz : wernerBobTranspose (0 : Matrix (γ × δ) (γ × δ) ℂ)=0 := by rfl
        rw [Finset.sum_empty, hz]
        intro X Y
        simp [faisalPairing]
    | @insert i S hi ih =>
        rw [Finset.sum_insert hi, show wernerBobTranspose (R i + ∑ j ∈ S, R j) =
          wernerBobTranspose (R i) + wernerBobTranspose (∑ j ∈ S, R j) from rfl]
        exact werner_rank_two_nonnegative_add
          (werner_rank_two_nonnegative_physical_filter hM (A i) (B i)) ih
  exact h Finset.univ

end WernerNPT
