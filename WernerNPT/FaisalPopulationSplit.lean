import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

private theorem faisal_congruence_factor {ι : Type*} [Fintype ι]
    (B C D E F : Matrix ι ι ℂ) :
    (B*D*C)ᴴ * E * (B*F*C) = Cᴴ * (Dᴴ * (Bᴴ * E * B) * F) * C := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Simultaneous diagonal congruence gives complementary filters for
two Alice effects. The off-diagonal population pairings vanish, and
each retained subspace is dominated by its designated effect. -/
theorem faisal_diagonal_population_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E₀ E₁ B C : Matrix ι ι ℂ) (a b : ι → ℝ)
    (hBC : B*C=1)
    (ha : Bᴴ*E₀*B = Matrix.diagonal fun i => (a i : ℂ))
    (hb : Bᴴ*E₁*B = Matrix.diagonal fun i => (b i : ℂ)) :
    ∃ V W : Matrix ι ι ℂ, V+W=1 ∧
      Wᴴ*E₀*V=0 ∧ Wᴴ*E₁*V=0 ∧
      (Vᴴ*(E₀-E₁)*V).PosSemidef ∧ (Wᴴ*(E₁-E₀)*W).PosSemidef := by
  classical
  let p (i : ι) : ℂ := if b i ≤ a i then 1 else 0
  let q (i : ι) : ℂ := if b i ≤ a i then 0 else 1
  let P := Matrix.diagonal p
  let Q := Matrix.diagonal q
  have hsum : P+Q=1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases h : b i ≤ a i <;> simp [P,Q,p,q,h]
    · simp [P,Q,hij]
  have hP : Pᴴ=P := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : b i ≤ a i <;> simp [p,h]
  have hQ : Qᴴ=Q := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : b i ≤ a i <;> simp [q,h]
  have hcross (D : ι → ℂ) : Qᴴ*Matrix.diagonal D*P=0 := by
    rw [hQ]
    change Matrix.diagonal q * Matrix.diagonal D * Matrix.diagonal p = 0
    simp only [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases h : b i ≤ a i <;> simp [p,q,h]
  have hdiff (X Y : Matrix ι ι ℂ) (x y : ι → ℝ)
      (hx : Bᴴ*X*B = Matrix.diagonal fun i => (x i : ℂ))
      (hy : Bᴴ*Y*B = Matrix.diagonal fun i => (y i : ℂ)) :
      Bᴴ*(X-Y)*B = Matrix.diagonal fun i => ((x i-y i : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hx, hy]
    ext i j
    by_cases hij : i=j <;> simp [hij]
  refine ⟨B*P*C,B*Q*C,?_,?_,?_,?_,?_⟩
  · rw [← Matrix.add_mul, ← Matrix.mul_add, hsum, mul_one, hBC]
  · rw [faisal_congruence_factor, ha, hcross, mul_zero, zero_mul]
  · rw [faisal_congruence_factor, hb, hcross, mul_zero, zero_mul]
  · rw [faisal_congruence_factor, hdiff E₀ E₁ a b ha hb, hP]
    apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    change (Matrix.diagonal p * Matrix.diagonal (fun i => ((a i-b i : ℝ) : ℂ)) *
      Matrix.diagonal p).PosSemidef
    simp only [Matrix.diagonal_mul_diagonal]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    by_cases h : b i ≤ a i
    · simp [p,h]
    · simp [p,h]
  · rw [faisal_congruence_factor, hdiff E₁ E₀ b a hb ha, hQ]
    apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    change (Matrix.diagonal q * Matrix.diagonal (fun i => ((b i-a i : ℝ) : ℂ)) *
      Matrix.diagonal q).PosSemidef
    simp only [Matrix.diagonal_mul_diagonal]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    by_cases h : b i ≤ a i
    · simp [q,h]
    · simpa [q,h] using Complex.zero_le_real.mpr (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))



open scoped MatrixOrder in
/-- Two positive effects whose sum is positive definite admit the
complementary split used for the rank-one population estimates. -/
theorem faisal_population_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E₀ E₁ : Matrix ι ι ℂ) (hE₀ : E₀.PosSemidef) (hE : (E₀+E₁).PosDef) :
    ∃ V W : Matrix ι ι ℂ, V+W=1 ∧
      Wᴴ*E₀*V=0 ∧ Wᴴ*E₁*V=0 ∧
      (Vᴴ*(E₀-E₁)*V).PosSemidef ∧ (Wᴴ*(E₁-E₀)*W).PosSemidef := by
  classical
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.posSemidef.nonneg
  let X := S⁻¹
  have hSunit : IsUnit S := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y hxy
    apply hE.mulVec_injective
    rw [hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy])
  have hSX : S*X=1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSunit)
  have hXS : X*S=1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hSunit)
  have hXH : Xᴴ*(E₀+E₁)*X=1 := by
    rw [hS, Matrix.star_eq_conjTranspose]
    calc
      _ = (S*X)ᴴ*(S*X) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hSX, Matrix.conjTranspose_one, one_mul]
  let T := Xᴴ*E₀*X
  have hT : T.IsHermitian := (hE₀.conjTranspose_mul_mul_same X).isHermitian
  let U : Matrix ι ι ℂ := hT.eigenvectorUnitary
  have hUU : U*Uᴴ=1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hUU' : Uᴴ*U=1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hdiag : Uᴴ*T*U = Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) := by
    change Uᴴ*T*U = Matrix.diagonal (Complex.ofReal ∘ hT.eigenvalues)
    simpa only [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hT.conjStarAlgAut_star_eigenvectorUnitary
  let B := X*U
  let C := Uᴴ*S
  have hBC : B*C=1 := by
    change (X*U)*(Uᴴ*S)=1
    rw [Matrix.mul_assoc X U, ← Matrix.mul_assoc U, hUU, one_mul, hXS]
  have hB (M : Matrix ι ι ℂ) : Bᴴ*M*B = Uᴴ*(Xᴴ*M*X)*U := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h₀ : Bᴴ*E₀*B = Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) := by
    rw [hB]
    exact hdiag
  have hsum : Bᴴ*(E₀+E₁)*B=1 := by rw [hB, hXH, mul_one, hUU']
  rw [Matrix.mul_add, Matrix.add_mul, h₀] at hsum
  have h₁ : Bᴴ*E₁*B = Matrix.diagonal (fun i => ((1-hT.eigenvalues i : ℝ) : ℂ)) := by
    calc
      _ = 1-Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) := by rw [← hsum]; abel
      _ = _ := by
        ext i j
        by_cases hij : i=j <;> simp [hij]
  exact faisal_diagonal_population_split E₀ E₁ B C _ _ hBC h₀ h₁

/-- The off-diagonal rank-one pairing in a positive two-by-two
compression is bounded by the product of the diagonal pairings. -/
theorem faisal_two_by_two_coherence (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.PosSemidef) :
    Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
  have hdet := (Complex.nonneg_iff.mp hM.det_nonneg).1
  have h00 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))).2.symm
  have h11 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))).2.symm
  rw [Matrix.det_fin_two, ← hM.isHermitian.apply 1 0] at hdet
  change 0 ≤ (M 0 0 * M 1 1 - M 0 1 * (starRingEnd ℂ) (M 0 1)).re at hdet
  rw [Complex.mul_conj] at hdet
  simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, h00, h11, zero_mul, sub_zero, sub_nonneg] using hdet

end WernerNPT
