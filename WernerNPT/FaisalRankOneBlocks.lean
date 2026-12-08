import WernerNPT.FaisalRankOneEffects
import WernerNPT.FaisalPopulationSplit
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT

variable {ι η α β : Type*}
variable [Fintype ι] [Fintype η] [Fintype α] [Fintype β]

/-- A matrix element under two independent linear maps is a
matrix element of the corresponding rectangular congruence. -/
theorem faisal_pairing_congruence (M : Matrix ι ι ℂ)
    (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (x : β → ℂ) (y : α → ℂ) :
    dotProduct (star y) ((Aᴴ * M * B) *ᵥ x) =
      faisalPairing M (B *ᵥ x) (A *ᵥ y) := by
  unfold faisalPairing
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  funext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
    Matrix.conjTranspose_apply, star_mul, mul_comm]

theorem faisal_pairing_sub (A B : Matrix ι ι ℂ) (x y : ι → ℂ) :
    faisalPairing (A-B) x y = faisalPairing A x y - faisalPairing B x y := by
  simp [faisalPairing, Matrix.sub_mulVec, dotProduct_sub]

/-- The test of a positive two-by-two block on one vector per block
has squared off-diagonal magnitude bounded by its two populations. -/
theorem faisal_rank_one_block_bound (M : Matrix (Bool × η) (Bool × η) ℂ)
    (hM : M.PosSemidef) (a b : η → ℂ) :
    Complex.normSq (faisalPairing (M.submatrix (fun r => (false,r)) (fun s => (true,s))) b a)
      ≤ (faisalPairing (M.submatrix (fun r => (false,r)) (fun s => (false,s))) a a).re *
        (faisalPairing (M.submatrix (fun r => (true,r)) (fun s => (true,s))) b b).re := by
  let z (i : Fin 2) : η → ℂ := if i=0 then a else b
  let side (i : Fin 2) : Bool := decide (i=1)
  let C : Matrix (Bool × η) (Fin 2) ℂ :=
    Matrix.of fun p i => if p.1=side i then z i p.2 else 0
  have h := faisal_two_by_two_coherence _ (hM.conjTranspose_mul_mul_same C)
  have hentry (i j : Fin 2) :
      (Cᴴ*M*C : Matrix (Fin 2) (Fin 2) ℂ) i j =
        faisalPairing (M.submatrix (fun r => (side i,r)) (fun s => (side j,s))) (z j) (z i) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp [C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      faisalPairing, Matrix.mulVec, dotProduct, apply_ite (starRingEnd ℂ), ite_mul, mul_ite]
  rw [hentry, hentry, hentry] at h
  simpa [z, side] using h

private theorem faisal_kronecker_congruence [DecidableEq β]
    (V W E : Matrix α α ℂ) (F : Matrix β β ℂ) :
    (V ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (E ⊗ₖ F) * (W ⊗ₖ (1 : Matrix β β ℂ)) =
      (Vᴴ*E*W) ⊗ₖ F := by
  simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- Complementary filters split all four product populations. The
cross matrix elements vanish and the two diagonal parts have opposite
population order on Alice's side. -/
theorem faisal_product_population_split [DecidableEq α] [DecidableEq β]
    (E : Bool → Matrix α α ℂ) (F : Bool → Matrix β β ℂ)
    (hE : ∀ i, (E i).PosSemidef) (hF : ∀ j, (F j).PosSemidef)
    (hPD : (E false + E true).PosDef) (u : α × β → ℂ) :
    ∃ v w : α × β → ℂ, v+w=u ∧
      (∀ i j, faisalPairing (E i ⊗ₖ F j) v w=0 ∧
        faisalPairing (E i ⊗ₖ F j) w v=0) ∧
      (∀ j, (faisalPairing (E true ⊗ₖ F j) v v).re ≤
          (faisalPairing (E false ⊗ₖ F j) v v).re ∧
        (faisalPairing (E false ⊗ₖ F j) w w).re ≤
          (faisalPairing (E true ⊗ₖ F j) w w).re) := by
  obtain ⟨V,W,hVW,hE₀,hE₁,hV,hW⟩ := faisal_population_split
    (E false) (E true) (hE false) hPD
  let L : Matrix α α ℂ → Matrix (α × β) (α × β) ℂ :=
    fun U => U ⊗ₖ (1 : Matrix β β ℂ)
  let v := (L V) *ᵥ u
  let w := (L W) *ᵥ u
  have hL : L V+L W=1 := by
    have hsum : L V+L W = L (V+W) := by
      ext i j
      simp [L, Matrix.kronecker_apply, add_mul]
    rw [hsum, hVW]
    simp [L]
  have hcong (A B D : Matrix α α ℂ) (G : Matrix β β ℂ) :
      faisalPairing (D ⊗ₖ G) ((L B)*ᵥ u) ((L A)*ᵥ u) =
        faisalPairing ((Aᴴ*D*B) ⊗ₖ G) u u := by
    rw [← faisal_kronecker_congruence]
    exact (faisal_pairing_congruence _ _ _ u u).symm
  have hcross (i : Bool) : Wᴴ*E i*V=0 := by
    cases i
    · exact hE₀
    · exact hE₁
  have hcross' (i : Bool) : Vᴴ*E i*W=0 := by
    have h := congrArg Matrix.conjTranspose (hcross i)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hE i).isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using h
  refine ⟨v,w,?_,?_,?_⟩
  · change (L V)*ᵥ u+(L W)*ᵥ u = u
    rw [← Matrix.add_mulVec, hL, Matrix.one_mulVec]
  · intro i j
    change faisalPairing _ ((L V)*ᵥ u) ((L W)*ᵥ u)=0 ∧
      faisalPairing _ ((L W)*ᵥ u) ((L V)*ᵥ u)=0
    rw [hcong, hcong, hcross, hcross']
    simp [faisalPairing]
  · intro j
    change (faisalPairing _ ((L V)*ᵥ u) ((L V)*ᵥ u)).re ≤
        (faisalPairing _ ((L V)*ᵥ u) ((L V)*ᵥ u)).re ∧
      (faisalPairing _ ((L W)*ᵥ u) ((L W)*ᵥ u)).re ≤
        (faisalPairing _ ((L W)*ᵥ u) ((L W)*ᵥ u)).re
    simp only [hcong]
    have hreal (A B : Matrix α α ℂ) (G : Matrix β β ℂ)
        (h : (A-B).PosSemidef) (hG : G.PosSemidef) :
        (faisalPairing (B⊗ₖG) u u).re ≤ (faisalPairing (A⊗ₖG) u u).re := by
      have hpos := (Complex.nonneg_iff.mp ((h.kronecker hG).dotProduct_mulVec_nonneg u)).1
      change 0 ≤ (faisalPairing ((A-B)⊗ₖG) u u).re at hpos
      have heq : (A-B)⊗ₖG = (A⊗ₖG)-(B⊗ₖG) := by
        ext i k
        simp [Matrix.kronecker_apply, sub_mul]
      simpa only [heq, faisal_pairing_sub, Complex.sub_re, sub_nonneg] using hpos
    refine ⟨hreal _ _ _ ?_ (hF j), hreal _ _ _ ?_ (hF j)⟩
    · simpa only [Matrix.mul_sub, Matrix.sub_mul] using hV
    · simpa only [Matrix.mul_sub, Matrix.sub_mul] using hW

end WernerNPT
