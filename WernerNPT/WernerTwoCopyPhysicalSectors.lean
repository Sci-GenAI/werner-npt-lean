import WernerNPT.WernerTwoCopySymmetricProjection
import WernerNPT.WernerPairEvenFrame
import WernerNPT.WernerFiniteDescent

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace WernerNPT

/-- Real expectation of a complex kernel on a coefficient vector. -/
noncomputable def wernerKernelValue {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ :=
  (star z ⬝ᵥ (K *ᵥ z)).re

private theorem kernelValue_entries {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℂ) (z : ι → ℂ) :
    wernerKernelValue K z = (∑ p, ∑ q, star (z p) * (K p q * z q)).re := by
  simp only [wernerKernelValue, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]

private theorem kernelValue_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) : wernerKernelValue 1 z = ∑ p, Complex.normSq (z p) := by
  simp [wernerKernelValue, dotProduct, Complex.re_sum, Complex.mul_conj, mul_comm]

private theorem kernelValue_sub {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (z : ι → ℂ) :
    wernerKernelValue (A-B) z = wernerKernelValue A z-wernerKernelValue B z := by
  simp [wernerKernelValue, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem kernelValue_smul {ι : Type*} [Fintype ι]
    (c : ℝ) (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    wernerKernelValue (c • A) z = c*wernerKernelValue A z := by
  simp [wernerKernelValue, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]

private theorem kernelValue_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix κ κ ℂ) (L : Matrix κ ι ℂ) (z : ι → ℂ) :
    wernerKernelValue (Lᴴ*K*L) z = wernerKernelValue K (L *ᵥ z) := by
  simp only [wernerKernelValue]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec]

private theorem kernelValue_dyad {ι : Type*} [Fintype ι] (u z : ι → ℂ) :
    wernerKernelValue (vecMulVec u (star u)) z = Complex.normSq (star u ⬝ᵥ z) := by
  have h : vecMulVec u (star u) *ᵥ z = (star u ⬝ᵥ z) • u := by
    funext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hstar : star z ⬝ᵥ u = star (star u ⬝ᵥ z) := by
    simp [dotProduct, star_sum, star_mul, mul_comm]
  rw [wernerKernelValue, h, dotProduct_smul, hstar]
  simp [smul_eq_mul, Complex.mul_conj]

section Grouped

variable {α β γ δ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

private def groupedVector (C : Matrix (α × γ) (β × δ) ℂ) :
    (α × β) × (γ × δ) → ℂ :=
  fun p => C (p.1.1,p.2.1) (p.1.2,p.2.2)

/-- Physical tensor expectation in site order, with the coefficient
matrix still using the original Alice--Bob grouping. -/
noncomputable def wernerGroupedTensorValue
    (K : Matrix (α × β) (α × β) ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix (α × γ) (β × δ) ℂ) : ℝ :=
  wernerKernelValue (K⊗ₖL) (groupedVector C)

private theorem tensorValue_sub_left
    (K M : Matrix (α × β) (α × β) ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue (K-M) L C =
      wernerGroupedTensorValue K L C-wernerGroupedTensorValue M L C := by
  have h : (K-M)⊗ₖL = (K⊗ₖL)-(M⊗ₖL) := by
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  simp only [wernerGroupedTensorValue, h, kernelValue_sub]

private theorem tensorValue_sub_right
    (K : Matrix (α × β) (α × β) ℂ) (L M : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue K (L-M) C =
      wernerGroupedTensorValue K L C-wernerGroupedTensorValue K M C := by
  have h : K⊗ₖ(L-M) = (K⊗ₖL)-(K⊗ₖM) := by
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  simp only [wernerGroupedTensorValue, h, kernelValue_sub]

private theorem tensorValue_smul_left (c : ℝ)
    (K : Matrix (α × β) (α × β) ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue (c • K) L C = c*wernerGroupedTensorValue K L C := by
  have h : (c • K)⊗ₖL = c • (K⊗ₖL) := by
    ext p q
    simp [Matrix.kroneckerMap_apply, Complex.real_smul, mul_assoc]
  simp only [wernerGroupedTensorValue, h, kernelValue_smul]

private theorem tensorValue_smul_right (c : ℝ)
    (K : Matrix (α × β) (α × β) ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue K (c • L) C = c*wernerGroupedTensorValue K L C := by
  have h : K⊗ₖ(c • L) = c • (K⊗ₖL) := by
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul]
    ring
  simp only [wernerGroupedTensorValue, h, kernelValue_smul]

/-- Interchanging the two retained registers in each party gives the
same expectation after interchanging the kernel factors. -/
theorem werner_grouped_tensor_swap
    (K : Matrix (α × β) (α × β) ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue K L C =
      wernerGroupedTensorValue L K (C.submatrix Prod.swap Prod.swap) := by
  simp only [wernerGroupedTensorValue, kernelValue_entries, groupedVector,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
  let e := Equiv.prodComm (α × β) (γ × δ)
  congr 1
  refine Fintype.sum_equiv e _ _ fun p => ?_
  refine Fintype.sum_equiv e _ _ fun q => ?_
  change star (C (p.1.1,p.2.1) (p.1.2,p.2.2)) *
      ((K p.1 q.1*L p.2 q.2)*C (q.1.1,q.2.1) (q.1.2,q.2.2)) =
    star (C (p.1.1,p.2.1) (p.1.2,p.2.2)) *
      ((L p.2 q.2*K p.1 q.1)*C (q.1.1,q.2.1) (q.1.2,q.2.2))
  rw [mul_comm (L p.2 q.2)]

/-- An outer product on the measured register contracts that register
against its defining vector. The identity holds for every retained kernel. -/
theorem werner_grouped_tensor_dyad
    [DecidableEq γ] [DecidableEq δ]
    (v : α × β → ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue (vecMulVec v (star v)) L C =
      wernerKernelValue L (fun p => ∑ r : α × β, star (v r)*C (r.1,p.1) (r.2,p.2)) := by
  let W : Matrix (γ × δ) ((α × β) × (γ × δ)) ℂ :=
    Matrix.of fun p q => if p = q.2 then star (v q.1) else 0
  have hW : Wᴴ*L*W = (vecMulVec v (star v))⊗ₖL := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W,
      Matrix.of_apply, apply_ite star, star_star, star_zero, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  have hz : W *ᵥ groupedVector C = fun p => ∑ r : α × β, star (v r)*C (r.1,p.1) (r.2,p.2) := by
    funext p
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_prod_type]
    simp only [W, Matrix.of_apply, groupedVector, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [wernerGroupedTensorValue, ← hW, kernelValue_congruence, hz]

end Grouped

/-- The normalized Bell projector and its orthogonal complement. -/
noncomputable def wernerQutritBellProjector : Matrix FixedWernerPair FixedWernerPair ℂ :=
  (1/3 : ℝ) • wernerBellRaw

noncomputable def wernerQutritBellComplement : Matrix FixedWernerPair FixedWernerPair ℂ :=
  1-wernerQutritBellProjector

local notation "P" => wernerQutritBellProjector
local notation "Q" => wernerQutritBellComplement
local notation "PairMat" => Matrix FixedWernerPair FixedWernerPair ℂ

private theorem qutrit_bell_contract (C : PairMat) (p : FixedWernerPair) :
    (∑ r : FixedWernerPair, star (wernerBellVector r)*C (r.1,p.1) (r.2,p.2)) =
      wernerTritTwoCopyTraceFirst C p.1 p.2 := by
  simp [Fintype.sum_prod_type, wernerBellVector, wernerTritTwoCopyTraceFirst,
    apply_ite star, ite_mul]

private theorem qutrit_trace_bell_contract (C : PairMat) :
    (star wernerBellVector ⬝ᵥ (fun p => wernerTritTwoCopyTraceFirst C p.1 p.2)) = C.trace := by
  simp only [dotProduct, Pi.star_apply, wernerBellVector, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, wernerTritTwoCopyTraceFirst, Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type (fun p : FixedWernerPair =>
      if p.1 = p.2 then ∑ i, C (i,p.1) (i,p.2) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type (fun p : FixedWernerPair => C p p)]
  exact Finset.sum_comm

private def twoCopyRegroup : (FixedWernerPair × FixedWernerPair) ≃
    (FixedWernerPair × FixedWernerPair) :=
  ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
    fun _ => rfl, fun _ => rfl⟩

private theorem pair_value_ii (C : PairMat) : wernerGroupedTensorValue (1 : PairMat) (1 : PairMat) C =
    wernerPairMass C := by
  simp only [wernerGroupedTensorValue, Matrix.one_kronecker_one, kernelValue_one, wernerPairMass,
    wernerPairGram, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  simp only [Complex.star_def, Complex.mul_conj]
  let f (p : FixedWernerPair × FixedWernerPair) := Complex.normSq (C p.1 p.2)
  change (∑ p, f (twoCopyRegroup p)) = ∑ r, ∑ c, Complex.normSq (C r c)
  rw [Equiv.sum_comp twoCopyRegroup f, Fintype.sum_prod_type f]

private theorem pair_value_pi (C : PairMat) :
    wernerGroupedTensorValue P (1 : PairMat) C =
      (∑ j, ∑ k, Complex.normSq (wernerTritTwoCopyTraceFirst C j k))/3 := by
  rw [wernerQutritBellProjector, tensorValue_smul_left, wernerBellRaw,
    werner_grouped_tensor_dyad, kernelValue_one]
  simp only [qutrit_bell_contract]
  rw [Fintype.sum_prod_type (fun p : FixedWernerPair =>
    Complex.normSq (wernerTritTwoCopyTraceFirst C p.1 p.2))]
  ring

private theorem pair_value_ip (C : PairMat) :
    wernerGroupedTensorValue (1 : PairMat) P C =
      (∑ i, ∑ k, Complex.normSq (wernerTritTwoCopyTraceSecond C i k))/3 := by
  rw [werner_grouped_tensor_swap, pair_value_pi]
  rfl

private theorem pair_value_pp (C : PairMat) :
    wernerGroupedTensorValue P P C = Complex.normSq C.trace/9 := by
  rw [wernerQutritBellProjector, tensorValue_smul_left, tensorValue_smul_right, wernerBellRaw,
    werner_grouped_tensor_dyad]
  simp only [qutrit_bell_contract]
  rw [kernelValue_dyad, qutrit_trace_bell_contract]
  ring

/-- Identifies each actual physical two-site sector with the trace
expression used by the finite-copy reserve. -/
theorem werner_two_copy_physical_sector_values (C : PairMat) :
    let f := wernerPairMass C
    let a := ∑ j, ∑ k, Complex.normSq (wernerTritTwoCopyTraceFirst C j k)
    let b := ∑ i, ∑ k, Complex.normSq (wernerTritTwoCopyTraceSecond C i k)
    let c := Complex.normSq C.trace
    wernerGroupedTensorValue Q Q C = f-(a+b)/3+c/9 ∧
    wernerGroupedTensorValue P P C = c/9 ∧
    wernerGroupedTensorValue P Q C+wernerGroupedTensorValue Q P C = (a+b)/3-2*(c/9) := by
  dsimp only
  refine ⟨?_,pair_value_pp C,?_⟩
  · simp only [wernerQutritBellComplement, tensorValue_sub_left, tensorValue_sub_right,
      pair_value_ii, pair_value_pi, pair_value_ip, pair_value_pp]
    ring
  · simp only [wernerQutritBellComplement, tensorValue_sub_left, tensorValue_sub_right,
      pair_value_pi, pair_value_ip, pair_value_pp]
    ring

/-- The unconditional two-copy no-hit floor and the coupling of the
single-hit and double-hit masses for a rank-at-most-two physical test. -/
theorem werner_two_copy_physical_sector_comparison (C : PairMat)
    (h : ∃ A B : Matrix FixedWernerPair (Fin 2) ℂ, C = A*Bᴴ) :
    let p₀ := wernerGroupedTensorValue Q Q C
    let p₁ := wernerGroupedTensorValue P Q C+wernerGroupedTensorValue Q P C
    let p₂ := wernerGroupedTensorValue P P C
    (2/9)*wernerPairMass C ≤ p₀ ∧ p₂ ≤ p₀ ∧ p₁ ≤ 2*p₀+p₂/2 := by
  dsimp only
  obtain ⟨h₀,h₂,h₁⟩ := werner_two_copy_physical_sector_values C
  rw [h₀,h₁,h₂]
  exact werner_two_copy_trit_sector_comparison C h

private theorem kernelValue_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : κ → Matrix ι ι ℂ) (z : ι → ℂ) :
    wernerKernelValue (∑ k, K k) z = ∑ k, wernerKernelValue (K k) z := by
  have h : (∑ k, K k) *ᵥ z = ∑ k, K k *ᵥ z := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  simp only [wernerKernelValue, h, dotProduct_sum, Complex.re_sum]

/-- Exact expectation after resolving a measured register into
product outcomes. The same contracted vectors are used for every
retained kernel. -/
theorem werner_grouped_tensor_product_frame {α β γ δ ζ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ζ]
    [DecidableEq γ] [DecidableEq δ]
    (K : Matrix (α × β) (α × β) ℂ) (L : Matrix (γ × δ) (γ × δ) ℂ)
    (weight : ζ → ℝ) (f : ζ → α → ℂ) (g : ζ → β → ℂ)
    (hK : K = ∑ k, weight k • vecMulVec (fun p => f k p.1*g k p.2)
        (star (fun p => f k p.1*g k p.2)))
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue K L C =
      ∑ k, weight k * wernerKernelValue L (fun p => wernerGroupedProductContraction (f k) (g k) C p.1 p.2) := by
  let v (k : ζ) (p : α × β) := f k p.1*g k p.2
  have hTensor : K⊗ₖL = ∑ k, weight k • ((vecMulVec (v k) (star (v k)))⊗ₖL) := by
    rw [hK]
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Finset.sum_mul, mul_assoc, v]
  rw [wernerGroupedTensorValue, hTensor, kernelValue_sum]
  simp only [kernelValue_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change weight k * wernerGroupedTensorValue (vecMulVec (v k) (star (v k))) L C = _
  rw [werner_grouped_tensor_dyad]
  congr 2
  funext p
  rw [werner_grouped_product_contraction_entry, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by
    simp only [v, star_mul]
    ring

/-- The tensor of two local qutrit kernels in grouped Alice--Bob order. -/
def wernerQutritPairTensorKernel (K L : PairMat) :
    Matrix (FixedWernerPair × FixedWernerPair) (FixedWernerPair × FixedWernerPair) ℂ :=
  (K⊗ₖL).submatrix twoCopyRegroup twoCopyRegroup

private theorem pair_tensor_kernel_reindex (K L C : PairMat) :
    wernerKernelValue (wernerQutritPairTensorKernel K L) (fun p => C p.1 p.2) =
      wernerGroupedTensorValue K L C := by
  simp only [wernerGroupedTensorValue, kernelValue_entries, wernerQutritPairTensorKernel,
    Matrix.submatrix_apply, groupedVector]
  congr 1
  refine Fintype.sum_equiv twoCopyRegroup _ _ fun p => ?_
  exact Fintype.sum_equiv twoCopyRegroup _ _ fun q => rfl

/-- The exact two-site inequalities lift through any separable
spectator measurement and apply to the same physical input. -/
theorem werner_conditioned_physical_pair_comparison {α β ζ : Type*}
    [Fintype α] [Fintype β] [Fintype ζ]
    (K : Matrix (α × β) (α × β) ℂ)
    (weight : ζ → ℝ) (f : ζ → α → ℂ) (g : ζ → β → ℂ)
    (hw : ∀ k, 0 ≤ weight k)
    (hK : K = ∑ k, weight k • vecMulVec (fun p => f k p.1*g k p.2)
        (star (fun p => f k p.1*g k p.2)))
    (C : Matrix (α × FixedWernerPair) (β × FixedWernerPair) ℂ)
    (hC : ∃ (A : Matrix (α × FixedWernerPair) (Fin 2) ℂ)
      (B : Matrix (β × FixedWernerPair) (Fin 2) ℂ), C = A*Bᴴ) :
    let v (L M : PairMat) := wernerGroupedTensorValue K (wernerQutritPairTensorKernel L M) C
    let p₀ := v Q Q
    let p₁ := v P Q+v Q P
    let p₂ := v P P
    (2/9)*v 1 1 ≤ p₀ ∧ p₂ ≤ p₀ ∧ p₁ ≤ 2*p₀+p₂/2 := by
  dsimp only
  let D k := wernerGroupedProductContraction (f k) (g k) C
  have hD (k : ζ) : ∃ X Y : Matrix FixedWernerPair (Fin 2) ℂ, D k = X*Yᴴ := by
    obtain ⟨A,B,h⟩ := hC
    dsimp only [D]
    rw [h]
    exact werner_grouped_product_contraction_rank_two (f k) (g k) A B
  have hLocal (k : ζ) := werner_two_copy_physical_sector_comparison (D k) (hD k)
  have hValue (L M : PairMat) :
      wernerGroupedTensorValue K (wernerQutritPairTensorKernel L M) C =
        ∑ k, weight k * wernerGroupedTensorValue L M (D k) := by
    rw [werner_grouped_tensor_product_frame _ _ weight f g hK]
    simp only [D, pair_tensor_kernel_reindex]
  simp only [hValue]
  refine ⟨?_, ?_, ?_⟩
  · simp only [pair_value_ii, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hLocal k).1 (hw k)
  · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hLocal k).2.1 (hw k)
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset ζ)) fun k _ =>
        mul_le_mul_of_nonneg_left (hLocal k).2.2 (hw k)
    simp only [mul_add, Finset.sum_add_distrib] at h
    have ha : (∑ k, weight k*(2*wernerGroupedTensorValue Q Q (D k))) =
        2*∑ k, weight k*wernerGroupedTensorValue Q Q (D k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hb : (∑ k, weight k*(wernerGroupedTensorValue P P (D k)/2)) =
        (∑ k, weight k*wernerGroupedTensorValue P P (D k))/2 := by
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    rwa [ha,hb] at h

private theorem qutrit_complement_is_boundary :
    Q = wernerLocalBellKernel (1/3) := rfl

private theorem qutrit_complement_frame (p q : FixedWernerPair) :
    Q p q = ∑ k : WernerQutritFrameLabel, ((wernerQutritFrameWeight k/3 : ℝ) : ℂ) *
      ((star (wernerQutritFrameLeft k p.1)*star (wernerQutritFrameRight k p.2)) *
       star (star (wernerQutritFrameLeft k q.1)*star (wernerQutritFrameRight k q.2))) := by
  have hQ : Q p q = Complex.ofReal (oneCopyCoefficient (1/3) p.1 p.2 q.1 q.2) := by
    have he : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
    simp only [wernerQutritBellComplement, wernerQutritBellProjector, wernerBellRaw,
      Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply,
      wernerBellVector, Pi.star_apply, oneCopyCoefficient, ← he, Complex.real_smul]
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> by_cases h : p = q <;>
      norm_num [hp,hq,h]
  calc
    _ = (1/3 : ℂ)*(3*Complex.ofReal (oneCopyCoefficient (1/3) p.1 p.2 q.1 q.2)) := by rw [hQ]; ring
    _ = _ := by
      rw [werner_qutrit_frame_entry, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat, star_mul, star_star]
      ring

section ComplementTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def complementWeight (k : ι → WernerQutritFrameLabel) : ℝ :=
  ∏ i, wernerQutritFrameWeight (k i)/3

private def complementLeft (k : ι → WernerQutritFrameLabel) (a : NPT.Idx ι 3) : ℂ :=
  ∏ i, star (wernerQutritFrameLeft (k i) (a i))

private def complementRight (k : ι → WernerQutritFrameLabel) (b : NPT.Idx ι 3) : ℂ :=
  ∏ i, star (wernerQutritFrameRight (k i) (b i))

omit [DecidableEq ι] in
private theorem complementWeight_nonneg (k : ι → WernerQutritFrameLabel) :
    0 ≤ complementWeight k := by
  exact Finset.prod_nonneg fun i _ => div_nonneg (werner_qutrit_frame_weight_nonneg _) (by norm_num)

/-- The all-Q spectral outcome on any finite register is a positive
finite product frame across all of Alice and all of Bob. -/
theorem werner_complement_tensor_product_frame :
    wernerBellTensor (Finset.univ : Finset ι) (1/3) =
      ∑ k : ι → WernerQutritFrameLabel, complementWeight k •
        vecMulVec (fun p => complementLeft k p.1*complementRight k p.2)
          (star (fun p => complementLeft k p.1*complementRight k p.2)) := by
  ext a b
  simp only [wernerBellTensor, Matrix.of_apply, ← qutrit_complement_is_boundary, wernerSitePairAt]
  simp_rw [qutrit_complement_frame]
  rw [Fintype.prod_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [complementWeight, complementLeft, complementRight, Finset.prod_mul_distrib, star_mul,
    Complex.star_def, ← map_prod, Complex.ofReal_prod]

/-- The two-site bounds survive conditioning on the all-Q outcome
of an arbitrary finite complementary register. -/
theorem werner_two_copy_complement_conditioned
    (C : Matrix (NPT.Idx ι 3 × FixedWernerPair) (NPT.Idx ι 3 × FixedWernerPair) ℂ)
    (hC : ∃ A B : Matrix (NPT.Idx ι 3 × FixedWernerPair) (Fin 2) ℂ, C = A*Bᴴ) :
    let v (L M : PairMat) := wernerGroupedTensorValue
      (wernerBellTensor (Finset.univ : Finset ι) (1/3)) (wernerQutritPairTensorKernel L M) C
    let p₀ := v Q Q
    let p₁ := v P Q+v Q P
    let p₂ := v P P
    (2/9)*v 1 1 ≤ p₀ ∧ p₂ ≤ p₀ ∧ p₁ ≤ 2*p₀+p₂/2 :=
  werner_conditioned_physical_pair_comparison _ complementWeight complementLeft complementRight
    complementWeight_nonneg werner_complement_tensor_product_frame C hC

end ComplementTensor

section SectorMass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One joint spectral projection, with Bell hits at exactly the
sites of the mask and complementary Bell outcomes at the other sites. -/
noncomputable def wernerQutritSectorKernel (S : Finset ι) :
    Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
  Matrix.of fun a b => ∏ i, (if i ∈ S then P else Q) (wernerSitePairAt i a) (wernerSitePairAt i b)

/-- The actual joint sector weight of the coefficient matrix. -/
noncomputable def wernerQutritSectorMass (C : NPT.Op ι 3) (S : Finset ι) : ℝ :=
  wernerKernelValue (wernerQutritSectorKernel S) (fun p => C p.1 p.2)

private theorem complement_local_psd : (Q).PosSemidef := by
  have h : Q = ∑ k : WernerQutritFrameLabel, (wernerQutritFrameWeight k/3 : ℝ) •
      vecMulVec (fun p => star (wernerQutritFrameLeft k p.1)*star (wernerQutritFrameRight k p.2))
        (star (fun p => star (wernerQutritFrameLeft k p.1)*star (wernerQutritFrameRight k p.2))) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Complex.real_smul, Pi.star_apply]
    exact qutrit_complement_frame p q
  rw [h]
  exact Matrix.posSemidef_sum _ fun k _ => (Matrix.posSemidef_vecMulVec_self_star _).smul
    (div_nonneg (werner_qutrit_frame_weight_nonneg k) (by norm_num))

private theorem bell_local_psd : (P).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0 : ℝ) ≤ 1/3)

private theorem sector_kernel_psd (S : Finset ι) : (wernerQutritSectorKernel S).PosSemidef := by
  let L (i : ι) := (if i ∈ S then P else Q).submatrix (wernerSitePairAt i) (wernerSitePairAt i)
  have hL (i : ι) : (L i).PosSemidef := by
    dsimp only [L]
    split
    · exact bell_local_psd.submatrix _
    · exact complement_local_psd.submatrix _
  let H (J : Finset ι) : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℂ :=
    Matrix.of fun a b => ∏ i ∈ J, L i a b
  suffices ∀ J, (H J).PosSemidef by exact this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty =>
    let v : QutritBipartiteIndex ι → ℂ := fun _ => 1
    have h : H ∅ = vecMulVec v (star v) := by
      ext p q
      simp [H,v,Matrix.vecMulVec_apply]
    exact h ▸ Matrix.posSemidef_vecMulVec_self_star v
  | @insert i J hi ih =>
    have h : H (insert i J) = (L i).hadamard (H J) := by
      ext p q
      simp only [H,Matrix.of_apply,Finset.prod_insert hi,Matrix.hadamard_apply]
    exact h ▸ (hL i).hadamard ih

theorem werner_qutrit_sector_mass_nonneg (C : NPT.Op ι 3) (S : Finset ι) :
    0 ≤ wernerQutritSectorMass C S :=
  (Complex.nonneg_iff.mp ((sector_kernel_psd S).dotProduct_mulVec_nonneg _)).1

private theorem sector_prod_split (S : Finset ι) (f g : ι → ℂ) :
    (∏ i, if i ∈ S then f i else g i) = (∏ i ∈ S, f i) * ∏ i ∈ Finset.univ \ S, g i := by
  calc
    _ = (∏ i, if i ∈ S then f i else 1) * (∏ i, if i ∉ S then g i else 1) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
    _ = _ := by
      rw [← Finset.prod_filter, ← Finset.prod_filter]
      congr 1 <;> congr 1 <;> ext i <;> simp

private theorem signed_bell_local (g : ℝ) :
    wernerLocalBellKernel ((1+g)/3) = Q-g • P := by
  ext p q
  simp only [wernerLocalBellKernel, wernerQutritBellComplement, wernerQutritBellProjector,
    Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem signed_bell_tensor_sectors (g : ℝ) :
    wernerBellTensor (Finset.univ : Finset ι) ((1+g)/3) =
      ∑ S : Finset ι, (-g)^S.card • wernerQutritSectorKernel S := by
  ext a b
  let f (i : ι) := P (wernerSitePairAt i a) (wernerSitePairAt i b)
  let h (i : ι) := Q (wernerSitePairAt i a) (wernerSitePairAt i b)
  simp only [wernerBellTensor, Matrix.of_apply, signed_bell_local, Matrix.sub_apply,
    Matrix.smul_apply, Complex.real_smul, Matrix.sum_apply]
  have hentry (i : ι) : h i-(g : ℂ)*f i = (-(g : ℂ))*f i+h i := by ring
  change (∏ i, (h i-(g : ℂ)*f i)) = ∑ S : Finset ι, (((-g)^S.card : ℝ) : ℂ) *
    wernerQutritSectorKernel S a b
  simp_rw [hentry]
  rw [Finset.prod_add]
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext S; simp
  rw [hp]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : wernerQutritSectorKernel S a b = ∏ i, if i ∈ S then f i else h i := by
    simp only [wernerQutritSectorKernel, Matrix.of_apply]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [f,h,hi]
  rw [hS, sector_prod_split, Finset.prod_mul_distrib]
  simp [mul_assoc]

/-- The full signed partial-transpose expectation is the exact
signed sum of its true joint spectral masses. -/
theorem werner_qutrit_q_sector_expansion (g : ℝ) (hg : g < 8) (C : NPT.Op ι 3) :
    NPT.q ((1+g)/3) C = ∑ S : Finset ι, (-g)^S.card * wernerQutritSectorMass C S := by
  rw [← werner_bell_tensor_value _ (by linarith : 0 < 9-3*((1+g)/3)) C]
  change wernerKernelValue (wernerBellTensor Finset.univ ((1+g)/3)) (fun p => C p.1 p.2) = _
  rw [signed_bell_tensor_sectors, kernelValue_sum]
  simp only [wernerQutritSectorMass, kernelValue_smul]

end SectorMass

private theorem kernelValue_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (K : Matrix β β ℂ) (z : β → ℂ) :
    wernerKernelValue (K.submatrix e e) (fun p => z (e p)) = wernerKernelValue K z := by
  simp only [kernelValue_entries, Matrix.submatrix_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ fun p =>
    Equiv.sum_comp e (fun q => star (z (e p))*(K (e p) q*z q))

private def sitePairWordEquiv {ι κ : Type*} (e : ι ≃ κ ⊕ Bool) :
    (NPT.Idx κ 3 × FixedWernerPair) ≃ NPT.Idx ι 3 where
  toFun w i := Sum.elim w.1 (fun b => if b then w.2.2 else w.2.1) (e i)
  invFun w := (fun i => w (e.symm (.inl i)), (w (e.symm (.inr false)), w (e.symm (.inr true))))
  left_inv w := by obtain ⟨g, p, q⟩ := w; simp
  right_inv w := by
    funext i
    change Sum.elim (fun j => w (e.symm (.inl j)))
      (fun b => if b then w (e.symm (.inr true)) else w (e.symm (.inr false))) (e i) = w i
    have h : e.symm (e i) = i := e.symm_apply_apply _
    generalize hz : e i = z at h ⊢
    rcases z with j | b
    · simpa only [Sum.elim_inl] using congrArg w h
    · cases b <;> simpa using congrArg w h

private noncomputable def pairHitMask {ι κ : Type*} [DecidableEq ι]
    (e : ι ≃ κ ⊕ Bool) (first second : Bool) : Finset ι :=
  (if first then {e.symm (.inr false)} else ∅) ∪
    (if second then {e.symm (.inr true)} else ∅)

private noncomputable def sectorFactor (hit : Bool) : PairMat := if hit then P else Q

section SelectedPair

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem pair_sector_split (e : ι ≃ κ ⊕ Bool)
    (C : NPT.Op ι 3) (first second : Bool) :
    wernerQutritSectorMass C (pairHitMask e first second) =
      wernerGroupedTensorValue (wernerBellTensor (Finset.univ : Finset κ) (1/3))
        (wernerQutritPairTensorKernel (sectorFactor first) (sectorFactor second))
        (C.submatrix (sitePairWordEquiv e) (sitePairWordEquiv e)) := by
  let j := sitePairWordEquiv e
  let a : (QutritBipartiteIndex κ × (FixedWernerPair × FixedWernerPair)) ≃
      ((NPT.Idx κ 3 × FixedWernerPair) × (NPT.Idx κ 3 × FixedWernerPair)) :=
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let u := a.trans (Equiv.prodCongr j j)
  let M := wernerQutritSectorKernel (pairHitMask e first second)
  let K := wernerBellTensor (Finset.univ : Finset κ) (1/3)
  let L := wernerQutritPairTensorKernel (sectorFactor first) (sectorFactor second)
  have hMatrix : M.submatrix u u = K⊗ₖL := by
    ext p q
    let f (i : ι) : ℂ :=
      (if i ∈ pairHitMask e first second then P else Q)
        (wernerSitePairAt i (u p)) (wernerSitePairAt i (u q))
    change (∏ i, f i) = _
    rw [← Equiv.prod_comp e.symm f, Fintype.prod_sum_type]
    simp only [Matrix.kroneckerMap_apply, K, L, wernerBellTensor, Matrix.of_apply,
      wernerQutritPairTensorKernel, Matrix.submatrix_apply]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      cases first <;> cases second <;>
        simp [f, u, a, j, sitePairWordEquiv, pairHitMask, wernerSitePairAt,
          qutrit_complement_is_boundary]
    · rw [Fintype.prod_bool]
      cases first <;> cases second <;>
        simp [f, u, a, j, sitePairWordEquiv, pairHitMask, wernerSitePairAt,
          twoCopyRegroup, sectorFactor, mul_comm]
  rw [wernerQutritSectorMass, ← kernelValue_reindex u M (fun p => C p.1 p.2), hMatrix]
  rfl

/-- For two selected sites and Q on every spectator, the double-hit
mass is at most the all-Q mass and the singleton sum obeys the joint
two-site inequality. The sites are specified by any finite split. -/
theorem werner_qutrit_sector_pair_comparison (e : ι ≃ κ ⊕ Bool)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) :
    let i := e.symm (.inr false)
    let j := e.symm (.inr true)
    let p := wernerQutritSectorMass C
    p {i,j} ≤ p ∅ ∧ p {i}+p {j} ≤ 2*p ∅+p {i,j}/2 := by
  dsimp only
  let w := sitePairWordEquiv e
  let D := C.submatrix w w
  have hD : ∃ A B : Matrix (NPT.Idx κ 3 × FixedWernerPair) (Fin 2) ℂ, D = A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix w id, B.submatrix w id, rfl⟩
  have h := werner_two_copy_complement_conditioned D hD
  have h₀ := pair_sector_split e C false false
  have h₁ := pair_sector_split e C true false
  have h₁' := pair_sector_split e C false true
  have h₂ := pair_sector_split e C true true
  simp only [pairHitMask, sectorFactor, Bool.false_eq_true, ite_false, ite_true,
    Finset.empty_union, Finset.union_empty, Finset.singleton_union] at h₀ h₁ h₁' h₂
  dsimp only at h
  rw [h₀,h₁,h₁',h₂]
  exact h.2

private def distinctPairSplit (i j : ι) (hij : i ≠ j) :
    ι ≃ {k : ι // k ≠ i ∧ k ≠ j} ⊕ Bool where
  toFun k := if hi : k = i then .inr false else if hj : k = j then .inr true else .inl ⟨k,hi,hj⟩
  invFun := Sum.elim Subtype.val (fun b => if b then j else i)
  left_inv k := by
    by_cases hi : k = i
    · simp [hi]
    · by_cases hj : k = j <;> simp [hi,hj,hij.symm]
  right_inv k := by
    rcases k with k | b
    · simp [k.property.1,k.property.2]
    · cases b <;> simp [hij.symm]

/-- The lifted pair constraints hold at every two distinct sites,
using the true global sectors of the same input matrix. -/
theorem werner_qutrit_sector_distinct_pair (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (i j : ι) (hij : i ≠ j) :
    let p := wernerQutritSectorMass C
    p {i,j} ≤ p ∅ ∧ p {i}+p {j} ≤ 2*p ∅+p {i,j}/2 := by
  classical
  exact werner_qutrit_sector_pair_comparison (distinctPairSplit i j hij) C hC

end SelectedPair

section DegreeMass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total weight of the joint spectral sectors with exactly k Bell hits. -/
noncomputable def wernerQutritDegreeMass (C : NPT.Op ι 3) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, wernerQutritSectorMass C S

theorem werner_qutrit_degree_mass_nonneg (C : NPT.Op ι 3) (k : ℕ) :
    0 ≤ wernerQutritDegreeMass C k :=
  Finset.sum_nonneg fun S _ => werner_qutrit_sector_mass_nonneg C S

private theorem qutrit_degree_zero (C : NPT.Op ι 3) :
    wernerQutritDegreeMass C 0 = wernerQutritSectorMass C ∅ := by
  simp [wernerQutritDegreeMass]

private theorem qutrit_degree_one (C : NPT.Op ι 3) :
    wernerQutritDegreeMass C 1 = ∑ i : ι, wernerQutritSectorMass C {i} := by
  rw [wernerQutritDegreeMass, Finset.powersetCard_one, Finset.sum_map]
  rfl

/-- Exact grouping of the signed expansion by degree, with zero
padding allowed beyond the number of sites. -/
theorem werner_qutrit_q_degree_expansion (g : ℝ) (hg : g < 8)
    (C : NPT.Op ι 3) (m : ℕ) (hm : Fintype.card ι < m) :
    NPT.q ((1+g)/3) C = ∑ k ∈ Finset.range m, (-g)^k*wernerQutritDegreeMass C k := by
  have hMaps : ∀ S ∈ (Finset.univ : Finset (Finset ι)), S.card ∈ Finset.range m :=
    fun S _ => Finset.mem_range.mpr ((Finset.card_le_univ S).trans_lt hm)
  rw [werner_qutrit_q_sector_expansion g hg C, ← Finset.sum_fiberwise_of_maps_to hMaps]
  apply Finset.sum_congr rfl
  intro k _
  have hFiber : ((Finset.univ : Finset (Finset ι)).filter fun S => S.card = k) =
      (Finset.univ : Finset ι).powersetCard k := by ext S; simp
  rw [hFiber, wernerQutritDegreeMass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]

private theorem ordered_pair_sum (f : ι × ι → ℝ) :
    (∑ p ∈ (Finset.univ : Finset ι).offDiag, f p) =
      ∑ i, ∑ j ∈ (Finset.univ : Finset ι).erase i, f (i,j) := by
  have h : (Finset.univ : Finset ι).offDiag =
      (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2) := by ext p; simp
  rw [h, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [ne_comm]

private theorem ordered_pair_double_count (p : Finset ι → ℝ) :
    (∑ x ∈ (Finset.univ : Finset ι).offDiag, p {x.1,x.2}) =
      2*∑ S ∈ (Finset.univ : Finset ι).powersetCard 2, p S := by
  let g (x : ι × ι) : Finset ι := {x.1,x.2}
  have hMaps : ∀ x ∈ (Finset.univ : Finset ι).offDiag,
      g x ∈ (Finset.univ : Finset ι).powersetCard 2 := by
    intro x hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_offDiag.mp hx).2.2⟩
  change (∑ x ∈ (Finset.univ : Finset ι).offDiag, p (g x)) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hMaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
  have h : ((Finset.univ : Finset ι).offDiag.filter fun x => g x = {i,j}) = {(i,j),(j,i)} := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab,he⟩
      have ha : a = i ∨ a = j := by
        have hm : a ∈ g (a,b) := by simp [g]
        simpa [he] using hm
      have hb : b = i ∨ b = j := by
        have hm : b ∈ g (a,b) := by simp [g]
        simpa [he] using hm
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨hij,rfl⟩
      · exact ⟨hij.symm,Finset.pair_comm _ _⟩
  rw [h, Finset.sum_const, Finset.card_pair (by simp [Prod.mk.injEq, hij]),
    nsmul_eq_mul]
  norm_num

private theorem ordered_pair_singleton_count (f : ι → ℝ) (hn : 1 ≤ Fintype.card ι) :
    (∑ x ∈ (Finset.univ : Finset ι).offDiag, (f x.1+f x.2)) =
      2*((Fintype.card ι : ℝ)-1)*∑ i, f i := by
  rw [ordered_pair_sum]
  have hr (i : ι) : (∑ j ∈ (Finset.univ : Finset ι).erase i, f j) = (∑ j, f j)-f i := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset ι) f (Finset.mem_univ i)]
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one, hr,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- At every copy count at least two, the actual degree-one and
degree-two weights satisfy the two counting bounds. -/
theorem werner_qutrit_degree_pair_bounds (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hn : 2 ≤ Fintype.card ι) :
    let n : ℝ := Fintype.card ι
    let w := wernerQutritDegreeMass C
    w 2 ≤ n*(n-1)*w 0/2 ∧ (n-1)*w 1 ≤ n*(n-1)*w 0+w 2/2 := by
  dsimp only
  let p := wernerQutritSectorMass C
  let d := (Finset.univ : Finset ι).offDiag
  have h₂ : (∑ x ∈ d, p {x.1,x.2}) ≤ ∑ _ ∈ d, p ∅ :=
    Finset.sum_le_sum fun x hx => (werner_qutrit_sector_distinct_pair C hC x.1 x.2
      (Finset.mem_offDiag.mp hx).2.2).1
  have h₁ : (∑ x ∈ d, (p {x.1}+p {x.2})) ≤ ∑ x ∈ d, (2*p ∅+p {x.1,x.2}/2) :=
    Finset.sum_le_sum fun x hx => (werner_qutrit_sector_distinct_pair C hC x.1 x.2
      (Finset.mem_offDiag.mp hx).2.2).2
  have hcard : (d.card : ℝ) = (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1) := by
    let n := Fintype.card ι
    have hle : n ≤ n*n := by
      calc
        n = n*1 := (Nat.mul_one n).symm
        _ ≤ n*n := Nat.mul_le_mul_left n (by dsimp [n]; omega)
    rw [show d.card = n*n-n by simp [d, n, Finset.offDiag_card],
      Nat.cast_sub hle, Nat.cast_mul]
    ring
  have hsum : (∑ x ∈ d, p {x.1,x.2}/2) = wernerQutritDegreeMass C 2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [show (∑ x ∈ d, p {x.1,x.2}) = 2*wernerQutritDegreeMass C 2 from ordered_pair_double_count p]
    ring
  rw [show (∑ x ∈ d, p {x.1,x.2}) = 2*wernerQutritDegreeMass C 2 from ordered_pair_double_count p,
    Finset.sum_const, nsmul_eq_mul, hcard] at h₂
  rw [ordered_pair_singleton_count (fun i => p {i}) (by omega),
    Finset.sum_add_distrib, hsum, Finset.sum_const, nsmul_eq_mul, hcard] at h₁
  rw [qutrit_degree_zero,qutrit_degree_one]
  change wernerQutritDegreeMass C 2 ≤ _ * p ∅/2 ∧ _ ≤ _ * p ∅+_
  constructor <;> linarith only [h₁,h₂]

end DegreeMass

/-- The remaining hypothesis for the enlarged finite window is the
comparison of high odd physical sectors with the all-Q sector. -/
theorem fixed_werner_paired_finite_of_odd_sectors
    (n : ℕ) (hn : 2 ≤ n) (hwindow : n ≤ 7*2^253)
    (C : NPT.Op (Fin n) 3) (hC : NPT.RankLE2 C)
    (hodd : ∀ S : Finset (Fin n), 3 ≤ S.card → Odd S.card →
      wernerQutritSectorMass C S ≤ wernerQutritSectorMass C ∅) :
    wernerQutritSectorMass C ∅/128 ≤ NPT.q fixedWernerParameter C := by
  let w := wernerQutritDegreeMass C
  have hpair := werner_qutrit_degree_pair_bounds C hC (by simpa only [Fintype.card_fin] using hn)
  dsimp only at hpair
  simp only [Fintype.card_fin] at hpair
  have ho (j : ℕ) : w (2*j+3) ≤ (n.choose (2*j+3) : ℝ)*w 0 := by
    calc
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (2*j+3), w 0 := by
        apply Finset.sum_le_sum
        intro S hS
        have hcard := (Finset.mem_powersetCard.mp hS).2
        rw [show w 0 = wernerQutritSectorMass C ∅ from qutrit_degree_zero C]
        exact hodd S (by omega) ⟨j+1, by omega⟩
      _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]
  have h := werner_paired_fixed_window_spectrum n n hn hwindow w
    (werner_qutrit_degree_mass_nonneg C) hpair.1 hpair.2 (fun j _ => ho j)
  rw [fixedWernerParameter, werner_qutrit_q_degree_expansion _ (by norm_num) C (2*n+3)
    (by simp only [Fintype.card_fin]; omega)]
  rw [← qutrit_degree_zero C]
  exact h

private theorem kernel_pair_one :
    wernerQutritPairTensorKernel (1 : PairMat) 1 = 1 := by
  ext p q
  simp only [wernerQutritPairTensorKernel, Matrix.one_kronecker_one, Matrix.submatrix_apply,
    Matrix.one_apply, Equiv.apply_eq_iff_eq]

private theorem grouped_tensor_identity {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (C : Matrix (α × γ) (β × δ) ℂ) :
    wernerGroupedTensorValue 1 1 C = ∑ a, ∑ b, Complex.normSq (C a b) := by
  simp only [wernerGroupedTensorValue, Matrix.one_kronecker_one, kernelValue_one]
  let e : ((α × β) × (γ × δ)) ≃ ((α × γ) × (β × δ)) :=
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let f (p : (α × γ) × (β × δ)) := Complex.normSq (C p.1 p.2)
  exact (Equiv.sum_comp e f).trans (Fintype.sum_prod_type f)

private theorem boundary_mass_eq_q {ι : Type*} [Fintype ι] [DecidableEq ι] (C : NPT.Op ι 3) :
    wernerQutritSectorMass C ∅ = NPT.q (1/3) C := by
  have h : wernerQutritSectorKernel (∅ : Finset ι) = wernerBellTensor Finset.univ (1/3) := by
    ext a b
    simp [wernerQutritSectorKernel, wernerBellTensor, qutrit_complement_is_boundary]
  rw [wernerQutritSectorMass, h]
  exact werner_bell_tensor_value _ (by norm_num) C

private theorem boundary_pair_floor (C : NPT.Op (Fin 2) 3) (hC : NPT.RankLE2 C) :
    (2/9)*NPT.frobSq C ≤ NPT.q (1/3) C := by
  let e : Fin 2 ≃ Fin 0 ⊕ Bool := Fintype.equivOfCardEq (by simp)
  let w := sitePairWordEquiv e
  let D := C.submatrix w w
  have hD : ∃ A B : Matrix (NPT.Idx (Fin 0) 3 × FixedWernerPair) (Fin 2) ℂ, D = A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix w id, B.submatrix w id, rfl⟩
  have h := (werner_two_copy_complement_conditioned D hD).1
  have hs := pair_sector_split e C false false
  simp only [pairHitMask, sectorFactor, Bool.false_eq_true, ite_false, Finset.empty_union,
    boundary_mass_eq_q] at hs
  rw [hs]
  have hK : wernerBellTensor (Finset.univ : Finset (Fin 0)) (1/3) = 1 := by
    ext p q
    have hpq : p = q := Subsingleton.elim _ _
    simp [wernerBellTensor, Matrix.one_apply,hpq]
  have hF : (∑ a, ∑ b, Complex.normSq (D a b)) = NPT.frobSq C := by
    simp only [D, Matrix.submatrix_apply, NPT.frobSq]
    refine (Finset.sum_congr rfl fun a _ => Equiv.sum_comp w
      (fun b => Complex.normSq (C (w a) b))).trans ?_
    exact Equiv.sum_comp w (fun a => ∑ b, Complex.normSq (C a b))
  dsimp only at h
  rw [hK, kernel_pair_one, grouped_tensor_identity, hF] at h
  exact h

private def wernerInsertSiteEquiv (ι : Type*) : (Fin 3 × NPT.Idx ι 3) ≃ NPT.Idx (Unit ⊕ ι) 3 where
  toFun v := wernerSiteInsert v.1 v.2
  invFun w := (w (.inl ()), fun i => w (.inr i))
  left_inv _ := rfl
  right_inv w := by funext i; rcases i with ⟨⟩ | i <;> rfl

private theorem site_slices_frob {ι : Type*} [Fintype ι] [DecidableEq ι] (C : NPT.Op (Unit ⊕ ι) 3) :
    (∑ p : FixedWernerPair, NPT.frobSq (wernerSiteSlice C p)) = NPT.frobSq C := by
  let e : (FixedWernerPair × QutritBipartiteIndex ι) ≃ QutritBipartiteIndex (Unit ⊕ ι) :=
    (show (FixedWernerPair × QutritBipartiteIndex ι) ≃
        (Fin 3 × NPT.Idx ι 3) × (Fin 3 × NPT.Idx ι 3) from
       ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
         fun _ => rfl, fun _ => rfl⟩).trans
       (Equiv.prodCongr (wernerInsertSiteEquiv ι) (wernerInsertSiteEquiv ι))
  let f (p : QutritBipartiteIndex (Unit ⊕ ι)) := Complex.normSq (C p.1 p.2)
  calc
    _ = ∑ p, f (e p) := by
      rw [Fintype.sum_prod_type (fun p => f (e p))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type (fun p => f (e (a,p)))]
      rfl
    _ = _ := (Equiv.sum_comp e f).trans (Fintype.sum_prod_type f)

/-- A single two-site floor improves the all-Q mass at every length
at least two. The rest of the proof uses single-site PPT slices. -/
theorem werner_qutrit_boundary_floor_fin (n : ℕ) (C : NPT.Op (Fin (n+2)) 3) (hC : NPT.RankLE2 C) :
    (2/(3 : ℝ)^(n+2))*NPT.frobSq C ≤ NPT.q (1/3) C := by
  induction n with
  | zero => norm_num at ⊢; exact boundary_pair_floor C hC
  | succ n ih =>
    let e : Fin (n+1+2) ≃ Unit ⊕ Fin (n+2) := Fintype.equivOfCardEq (by simp [Nat.add_left_comm])
    let v (x : NPT.Idx (Unit ⊕ Fin (n+2)) 3) (i : Fin (n+1+2)) := x (e i)
    let E := C.submatrix v v
    have hE : NPT.RankLE2 E := by
      obtain ⟨A,B,rfl⟩ := hC
      exact ⟨A.submatrix v id, B.submatrix v id,rfl⟩
    have hq : NPT.q (1/3) E = NPT.q (1/3) C :=
      werner_q_copy_reindex e _ (by norm_num) C
    have hs (p : FixedWernerPair) : NPT.RankLE2 (wernerSiteSlice E p) := by
      obtain ⟨A,B,h⟩ := hE
      rw [h]
      exact ⟨A.submatrix (wernerSiteInsert p.1) id,B.submatrix (wernerSiteInsert p.2) id,rfl⟩
    have hsplit := werner_site_quadratic_split (1/3) (by norm_num) E
    have hcap := werner_absolute_tail_trace_cap 0 (by norm_num) (by norm_num) E hE
    norm_num at hcap
    have hf : NPT.frobSq E = NPT.frobSq C := by
      let u : NPT.Idx (Unit ⊕ Fin (n+2)) 3 ≃ NPT.Idx (Fin (n+1+2)) 3 :=
        ⟨v, fun x j => x (e.symm j), fun _ => by funext j; simp [v],
          fun _ => by funext i; simp [v]⟩
      simp only [NPT.frobSq, E, Matrix.submatrix_apply]
      refine (Finset.sum_congr rfl fun i _ => Equiv.sum_comp u
        (fun j => Complex.normSq (C (u i) j))).trans ?_
      exact Equiv.sum_comp u (fun i => ∑ j, Complex.normSq (C i j))
    have hSlices :
        (2/(3 : ℝ)^(n+2))*NPT.frobSq C ≤ wernerSiteSliceSum (1/3) E := by
      rw [← hf, ← site_slices_frob E, Finset.mul_sum, wernerSiteSliceSum]
      exact Finset.sum_le_sum fun p _ => ih _ (hs p)
    have hcoeff : 2/(3 : ℝ)^(n+1+2) = (1/3)*(2/3^(n+2)) := by
      rw [show n+1+2 = n+2+1 by omega, pow_succ]
      field_simp
    rw [hcoeff, mul_assoc, ← hq]
    exact (mul_le_mul_of_nonneg_left hSlices (by norm_num)).trans (by linarith only [hsplit,hcap])

section LargeHit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem boundary_floor_at_least_two (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hcard : 2 ≤ Fintype.card ι) :
    (2/(3 : ℝ)^Fintype.card ι)*NPT.frobSq C ≤ wernerQutritSectorMass C ∅ := by
  let n := Fintype.card ι-2
  have hn : Fintype.card ι = n+2 := by dsimp [n]; omega
  let e : ι ≃ Fin (n+2) := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hn)
  let v : NPT.Idx (Fin (n+2)) 3 ≃ NPT.Idx ι 3 :=
    ⟨fun x i => x (e i), fun y j => y (e.symm j),
      fun _ => by funext j; simp, fun _ => by funext i; simp⟩
  let D := C.submatrix v v
  have hD : NPT.RankLE2 D := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix v id,B.submatrix v id,rfl⟩
  have hq : NPT.q (1/3) D = NPT.q (1/3) C :=
    werner_q_copy_reindex e _ (by norm_num) C
  have hf : NPT.frobSq D = NPT.frobSq C := by
    simp only [NPT.frobSq,D,Matrix.submatrix_apply]
    refine (Finset.sum_congr rfl fun i _ => Equiv.sum_comp v
      (fun j => Complex.normSq (C (v i) j))).trans ?_
    exact Equiv.sum_comp v (fun i => ∑ j, Complex.normSq (C i j))
  rw [boundary_mass_eq_q, hn, ← hf, ← hq]
  exact werner_qutrit_boundary_floor_fin n D hD

private theorem full_bell_mass_eq_trace (C : NPT.Op ι 3) :
    wernerQutritSectorMass C Finset.univ =
      ((1/3 : ℝ)^Fintype.card ι)*Complex.normSq C.trace := by
  let v (p : QutritBipartiteIndex ι) : ℂ := if p.1 = p.2 then 1 else 0
  have hv (p : QutritBipartiteIndex ι) : (∏ i, wernerBellVector (wernerSitePairAt i p)) = v p := by
    by_cases hp : p.1 = p.2
    · simp [v, wernerBellVector, wernerSitePairAt,hp]
    · have hn : ¬ ∀ i, p.1 i = p.2 i := fun h => hp (funext h)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [show v p = 0 by simp [v,hp]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wernerBellVector,wernerSitePairAt,hi])
  have hK : wernerQutritSectorKernel (Finset.univ : Finset ι) =
      ((1/3 : ℝ)^Fintype.card ι) • vecMulVec v (star v) := by
    ext a b
    simp only [wernerQutritSectorKernel, Finset.mem_univ, ite_true, Matrix.of_apply,
      wernerQutritBellProjector, Matrix.smul_apply, Complex.real_smul, wernerBellRaw,
      Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Complex.ofReal_pow]
    simp only [Complex.star_def, ← map_prod, hv]
  rw [wernerQutritSectorMass, hK, kernelValue_smul, kernelValue_dyad]
  congr 2
  simp [dotProduct, v, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, apply_ite star, ite_mul]

private theorem full_bell_mass_le_boundary (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hcard : 2 ≤ Fintype.card ι) :
    wernerQutritSectorMass C Finset.univ ≤ wernerQutritSectorMass C ∅ := by
  have htr : Complex.normSq C.trace ≤ 2*NPT.frobSq C := by
    obtain ⟨A,B,rfl⟩ := hC
    simpa only [Matrix.trace, Matrix.diag, NPT.frobSq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      (werner_two_column_matched_trace (fun p => A p 0) (fun p => A p 1)
        (fun p => star (B p 0)) (fun p => star (B p 1)))
  rw [full_bell_mass_eq_trace]
  apply le_trans (mul_le_mul_of_nonneg_left htr (by positivity))
  rw [show (1/3 : ℝ)^Fintype.card ι * (2*NPT.frobSq C) =
      (2/(3 : ℝ)^Fintype.card ι)*NPT.frobSq C by rw [div_pow,one_pow]; ring]
  exact boundary_floor_at_least_two C hC hcard

private def hitComplementSplit (S : Finset ι) : ι ≃ {i // i ∉ S} ⊕ {i // i ∈ S} where
  toFun i := if hi : i ∈ S then .inr ⟨i,hi⟩ else .inl ⟨i,hi⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by by_cases hi : i ∈ S <;> simp [hi]
  right_inv i := by rcases i with i | i <;> simp [i.property]

private def maskWordEquiv (S : Finset ι) :
    (NPT.Idx {i // i ∉ S} 3 × NPT.Idx {i // i ∈ S} 3) ≃ NPT.Idx ι 3 where
  toFun x i := Sum.elim x.1 x.2 (hitComplementSplit S i)
  invFun x := (fun i => x i.1, fun i => x i.1)
  left_inv x := by
    ext i
    · simp [hitComplementSplit,i.property]
    · simp [hitComplementSplit,i.property]
  right_inv x := by funext i; simp only [hitComplementSplit, Equiv.coe_fn_mk]; split <;> rfl

private theorem mask_sector_grouping (S : Finset ι) (C : NPT.Op ι 3) (hit : Bool) :
    wernerQutritSectorMass C (if hit then S else ∅) =
      wernerGroupedTensorValue
        (wernerBellTensor (Finset.univ : Finset {i // i ∉ S}) (1/3))
        (wernerQutritSectorKernel (if hit then (Finset.univ : Finset {i // i ∈ S}) else ∅))
        (C.submatrix (maskWordEquiv S) (maskWordEquiv S)) := by
  let α := NPT.Idx {i // i ∉ S} 3
  let β := NPT.Idx {i // i ∈ S} 3
  let a : ((α × α) × (β × β)) ≃ ((α × β) × (α × β)) :=
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let u := a.trans (Equiv.prodCongr (maskWordEquiv S) (maskWordEquiv S))
  let M := wernerQutritSectorKernel (if hit then S else ∅)
  let K := wernerBellTensor (Finset.univ : Finset {i // i ∉ S}) (1/3)
  let L := wernerQutritSectorKernel (if hit then (Finset.univ : Finset {i // i ∈ S}) else ∅)
  have hMatrix : M.submatrix u u = K⊗ₖL := by
    ext p q
    let f (i : ι) : ℂ :=
      (if i ∈ (if hit then S else ∅) then P else Q) (wernerSitePairAt i (u p))
        (wernerSitePairAt i (u q))
    change (∏ i, f i) = _
    rw [← Equiv.prod_comp (hitComplementSplit S).symm f,Fintype.prod_sum_type]
    simp only [K,L,wernerBellTensor,wernerQutritSectorKernel,Matrix.of_apply,Matrix.kroneckerMap_apply]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      cases hit <;> simp [f,u,a,maskWordEquiv,hitComplementSplit,wernerSitePairAt,i.property,
        qutrit_complement_is_boundary]
    · refine Finset.prod_congr rfl fun i _ => ?_
      cases hit <;> simp [f,u,a,maskWordEquiv,hitComplementSplit,wernerSitePairAt,i.property]
  rw [wernerQutritSectorMass, ← kernelValue_reindex u M (fun p => C p.1 p.2), hMatrix]
  rfl

/-- Every physical Bell-hit sector with at least two hits is bounded
by the no-hit sector of the same rank-at-most-two vector. -/
theorem werner_qutrit_sector_large_hit_bound (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (S : Finset ι) (hS : 2 ≤ S.card) :
    wernerQutritSectorMass C S ≤ wernerQutritSectorMass C ∅ := by
  let α := {i : ι // i ∉ S}
  let β := {i : ι // i ∈ S}
  let w := maskWordEquiv S
  let D := C.submatrix w w
  let K := wernerBellTensor (Finset.univ : Finset α) (1/3)
  have hM : ∃ A B : Matrix (NPT.Idx α 3 × NPT.Idx β 3) (Fin 2) ℂ, D = A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix w id,B.submatrix w id,rfl⟩
  have hTrue := mask_sector_grouping S C true
  have hFalse := mask_sector_grouping S C false
  simp only [Bool.false_eq_true,ite_true,ite_false] at hTrue hFalse
  rw [hTrue,hFalse]
  change wernerGroupedTensorValue K (wernerQutritSectorKernel (Finset.univ : Finset β)) D ≤
    wernerGroupedTensorValue K (wernerQutritSectorKernel (∅ : Finset β)) D
  rw [werner_grouped_tensor_product_frame _ _ complementWeight complementLeft complementRight
        werner_complement_tensor_product_frame,
      werner_grouped_tensor_product_frame _ _ complementWeight complementLeft complementRight
        werner_complement_tensor_product_frame]
  apply Finset.sum_le_sum
  intro k _
  let E := wernerGroupedProductContraction (complementLeft k) (complementRight k) D
  have hE : NPT.RankLE2 E := by
    obtain ⟨A,B,h⟩ := hM
    dsimp only [E]
    rw [h]
    exact werner_grouped_product_contraction_rank_two _ _ A B
  exact mul_le_mul_of_nonneg_left (full_bell_mass_le_boundary E hE (by
    simpa only [β,Fintype.card_coe] using hS)) (complementWeight_nonneg k)

private def retainedSiteEmbedding (S : Finset ι) : (↥S) ↪ ι :=
  ⟨Subtype.val,Subtype.val_injective⟩

private theorem retained_pattern_grouping (S : Finset ι) (C : NPT.Op ι 3) (U : Finset ↥S) :
    wernerQutritSectorMass C (U.map (retainedSiteEmbedding S)) =
      wernerGroupedTensorValue
        (wernerBellTensor (Finset.univ : Finset {i // i ∉ S}) (1/3))
        (wernerQutritSectorKernel U)
        (C.submatrix (maskWordEquiv S) (maskWordEquiv S)) := by
  let α := NPT.Idx {i // i ∉ S} 3
  let β := NPT.Idx {i // i ∈ S} 3
  let a : ((α × α) × (β × β)) ≃ ((α × β) × (α × β)) :=
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let u := a.trans (Equiv.prodCongr (maskWordEquiv S) (maskWordEquiv S))
  let T := U.map (retainedSiteEmbedding S)
  let M := wernerQutritSectorKernel T
  let K := wernerBellTensor (Finset.univ : Finset {i // i ∉ S}) (1/3)
  let L := wernerQutritSectorKernel U
  have hOut (i : {i // i ∉ S}) : i.val ∉ T := by
    intro hi
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp hi
    exact i.property (he ▸ j.property)
  have hIn (i : ↥S) : i.val ∈ T ↔ i ∈ U := by
    change retainedSiteEmbedding S i ∈ U.map (retainedSiteEmbedding S) ↔ _
    exact Finset.mem_map' _
  have hMatrix : M.submatrix u u = K⊗ₖL := by
    ext p q
    let f (i : ι) : ℂ :=
      (if i ∈ T then P else Q) (wernerSitePairAt i (u p)) (wernerSitePairAt i (u q))
    change (∏ i, f i) = _
    rw [← Equiv.prod_comp (hitComplementSplit S).symm f,Fintype.prod_sum_type]
    simp only [K,L,wernerBellTensor,wernerQutritSectorKernel,Matrix.of_apply,Matrix.kroneckerMap_apply]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [f,u,a,maskWordEquiv,hitComplementSplit,wernerSitePairAt,i.property,hOut i,
        qutrit_complement_is_boundary]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [f,u,a,maskWordEquiv,hitComplementSplit,wernerSitePairAt,i.property,hIn i]
  rw [wernerQutritSectorMass, ← kernelValue_reindex u M (fun p => C p.1 p.2), hMatrix]
  rfl

omit [Fintype ι] in
private theorem retained_pattern_sum (S : Finset ι) (f : Finset ι → ℝ) :
    ∑ U ∈ S.powerset, f U = ∑ U : Finset ↥S, f (U.map (retainedSiteEmbedding S)) := by
  let e : Finset ↥S ↪ Finset ι :=
    ⟨Finset.map (retainedSiteEmbedding S),Finset.map_injective _⟩
  have he : (Finset.univ : Finset (Finset ↥S)).map e = S.powerset := by
    ext V
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_powerset]
    constructor
    · rintro ⟨U,rfl⟩ i hi
      obtain ⟨j,_,hh⟩ := Finset.mem_map.mp hi
      exact hh ▸ j.property
    · intro h
      refine ⟨Finset.univ.filter (fun i : ↥S => i.val ∈ V),?_⟩
      ext i
      change i ∈ (Finset.univ.filter _).map (retainedSiteEmbedding S) ↔ i ∈ V
      simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,hj,he⟩
        exact he ▸ hj
      · intro hi
        exact ⟨⟨i,h hi⟩,hi,rfl⟩
  rw [← he,Finset.sum_map]
  rfl

private theorem sector_mass_sum_frob (C : NPT.Op ι 3) :
    ∑ U : Finset ι, wernerQutritSectorMass C U = NPT.frobSq C := by
  have h := werner_qutrit_q_sector_expansion (-1) (by norm_num) C
  have hz : NPT.q (0:ℝ) C = NPT.frobSq C := by
    unfold NPT.q
    rw [Finset.sum_eq_single (∅ : Finset ι)]
    · simp [NPT.ptrace_empty]
    · intro U _ hU
      simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hU))]
    · simp
  rw [show (1+(-1:ℝ))/3=0 by norm_num,hz] at h
  simpa only [neg_neg,one_pow,one_mul] using h.symm

private theorem full_bell_mass_rank_trace (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) :
    (3:ℝ)^Fintype.card ι * wernerQutritSectorMass C Finset.univ ≤ 2*NPT.frobSq C := by
  have htr : Complex.normSq C.trace ≤ 2*NPT.frobSq C := by
    obtain ⟨A,B,rfl⟩ := hC
    simpa only [Matrix.trace, Matrix.diag, NPT.frobSq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      (werner_two_column_matched_trace (fun p => A p 0) (fun p => A p 1)
        (fun p => star (B p 0)) (fun p => star (B p 1)))
  rw [full_bell_mass_eq_trace,← mul_assoc,← mul_pow,show (3:ℝ)*(1/3)=1 by norm_num,one_pow,one_mul]
  exact htr

/-- The rank-two trace cap applies to the jointly retained copies
after conditioning every spectator on the same Bell-complement
product frame. The right side includes all exact patterns within S. -/
theorem werner_qutrit_retained_rank_trace
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (S : Finset ι) :
    (3:ℝ)^S.card * wernerQutritSectorMass C S ≤
      2*∑ U ∈ S.powerset, wernerQutritSectorMass C U := by
  let α := {i : ι // i ∉ S}
  let β := ↥S
  let D := C.submatrix (maskWordEquiv S) (maskWordEquiv S)
  let K := wernerBellTensor (Finset.univ : Finset α) (1/3)
  let E (k : α → WernerQutritFrameLabel) :=
    wernerGroupedProductContraction (complementLeft k) (complementRight k) D
  have hE (k : α → WernerQutritFrameLabel) : NPT.RankLE2 (E k) := by
    obtain ⟨A,B,hAB⟩ := hC
    have hD : D = (A.submatrix (maskWordEquiv S) id)*(B.submatrix (maskWordEquiv S) id)ᴴ := by
      ext p q
      simp [D,hAB,Matrix.mul_apply,Matrix.conjTranspose_apply]
    dsimp only [E]
    rw [hD]
    exact werner_grouped_product_contraction_rank_two _ _ _ _
  have hFrame (U : Finset β) :
      wernerGroupedTensorValue K (wernerQutritSectorKernel U) D =
        ∑ k : α → WernerQutritFrameLabel, complementWeight k*wernerQutritSectorMass (E k) U := by
    rw [werner_grouped_tensor_product_frame _ _ complementWeight complementLeft complementRight
      werner_complement_tensor_product_frame]
    rfl
  have hTop : wernerQutritSectorMass C S =
      ∑ k : α → WernerQutritFrameLabel,
        complementWeight k*wernerQutritSectorMass (E k) Finset.univ := by
    simpa only [ite_true] using (mask_sector_grouping S C true).trans (hFrame Finset.univ)
  have hSum : ∑ U ∈ S.powerset, wernerQutritSectorMass C U =
      ∑ k : α → WernerQutritFrameLabel, complementWeight k*NPT.frobSq (E k) := by
    calc
      _ = ∑ U : Finset β, ∑ k : α → WernerQutritFrameLabel,
          complementWeight k*wernerQutritSectorMass (E k) U := by
        rw [retained_pattern_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        exact (retained_pattern_grouping S C U).trans (hFrame U)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum,sector_mass_sum_frob]
  rw [hTop,hSum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul_of_nonneg_left (full_bell_mass_rank_trace (E k) (hE k))
    (complementWeight_nonneg k)
  simp only [Fintype.card_coe] at h
  convert h using 1 <;> ring

end LargeHit

/-- Relative reserve at the original fixed parameter throughout the
enlarged finite range. -/
theorem fixed_werner_paired_finite_margin
    (n : ℕ) (hn : 2 ≤ n) (hwindow : n ≤ 7*2^253)
    (C : NPT.Op (Fin n) 3) (hC : NPT.RankLE2 C) :
    wernerQutritSectorMass C ∅/128 ≤ NPT.q fixedWernerParameter C :=
  fixed_werner_paired_finite_of_odd_sectors n hn hwindow C hC
    (fun S hS _ => werner_qutrit_sector_large_hit_bound C hC S (by omega))

/-- Fixed-qutrit undistillability through the enlarged finite range. -/
theorem fixed_werner_paired_finite_undistillable (n : ℕ) (hwindow : n ≤ 7*2^253) :
    NPT.EP (Fin n) 3 fixedWernerParameter := by
  by_cases hn : 2 ≤ n
  · intro C hC
    exact (div_nonneg (werner_qutrit_sector_mass_nonneg C ∅) (by norm_num)).trans
      (fixed_werner_paired_finite_margin n hn hwindow C hC)
  · exact fixed_werner_finite_descent_undistillable n
      (le_trans (show n ≤ 1 by omega) (by norm_num))

/-- The normalized physical expectation is strictly positive for
every nonzero Schmidt-rank-at-most-two test through the paired window. -/
theorem fixed_werner_paired_finite_physical
    (n : ℕ) (hwindow : n ≤ 7*2^253) (ψ : QutritBipartiteIndex (Fin n) → ℂ)
    (hψ : HasTwoProductTerms ψ) (hψ0 : ψ ≠ 0) :
    0 < wernerPhysicalExpectation (tensorWernerPartialTranspose
      (tensorQutritWerner fixedWernerParameter)) ψ := by
  by_cases hn : 2 ≤ n
  · let C : NPT.Op (Fin n) 3 := Matrix.of fun a b => ψ (a,b)
    have hC : NPT.RankLE2 C := (vectorized_two_product_terms_iff C).mp hψ
    have hf : 0 < NPT.frobSq C := by
      have hsome : ∃ p, ψ p ≠ 0 := by
        by_contra! h
        exact hψ0 (funext h)
      obtain ⟨⟨a,b⟩,hab⟩ := hsome
      unfold NPT.frobSq
      apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      refine ⟨a,Finset.mem_univ a,?_⟩
      exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨b,Finset.mem_univ b,Complex.normSq_pos.mpr hab⟩
    have hQ : 0 < wernerQutritSectorMass C ∅ :=
      (mul_pos (by positivity) hf).trans_le
        (boundary_floor_at_least_two C hC (by simpa only [Fintype.card_fin] using hn))
    have hden : 0 < 9-3*fixedWernerParameter := by
      linarith only [fixed_werner_candidate_parameter_range.2]
    change 0 < wernerPhysicalExpectation (tensorWernerPartialTranspose
      (tensorQutritWerner fixedWernerParameter)) (fun p => C p.1 p.2)
    rw [tensor_werner_expectation_eq_q]
    exact div_pos
      ((div_pos hQ (by norm_num)).trans_le (fixed_werner_paired_finite_margin n hn hwindow C hC))
      (pow_pos hden _)
  · exact fixed_werner_finite_descent_physical n
      ((show n ≤ 1 by omega).trans (by norm_num)) ψ hψ hψ0

section RepeatedPairFloor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private abbrev PairedKernel :=
  Matrix (FixedWernerPair × FixedWernerPair) (FixedWernerPair × FixedWernerPair) ℂ

private theorem pair_identity_value
    (K : Matrix (QutritBipartiteIndex κ) (QutritBipartiteIndex κ) ℂ)
    (D : Matrix (NPT.Idx κ 3 × FixedWernerPair) (NPT.Idx κ 3 × FixedWernerPair) ℂ) :
    wernerGroupedTensorValue K (1 : PairedKernel) D =
      ∑ p : FixedWernerPair × FixedWernerPair,
        wernerKernelValue K (fun q => D (q.1,p.1) (q.2,p.2)) := by
  let f (z : FixedWernerPair × FixedWernerPair) (a : FixedWernerPair) : ℂ := if a=z.1 then 1 else 0
  let g (z : FixedWernerPair × FixedWernerPair) (a : FixedWernerPair) : ℂ := if a=z.2 then 1 else 0
  have hv (z p : FixedWernerPair × FixedWernerPair) :
      f z p.1*g z p.2 = if p=z then 1 else 0 := by
    by_cases h : p=z
    · subst p
      simp [f,g]
    · by_cases hl : p.1=z.1
      · have hr : p.2≠z.2 := fun hm => h (Prod.ext hl hm)
        simp [f,g,h,hr]
      · simp [f,g,h,hl]
  have hI : (1 : PairedKernel) = ∑ z : FixedWernerPair × FixedWernerPair, (1:ℝ) •
      vecMulVec (fun p => f z p.1*g z p.2) (star (fun p => f z p.1*g z p.2)) := by
    ext p q
    simp only [Matrix.one_apply,Matrix.sum_apply,one_smul,Matrix.vecMulVec_apply,
      Pi.star_apply,hv,apply_ite star,star_one,star_zero]
    rw [Finset.sum_eq_single p]
    · simp [eq_comm]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  rw [werner_grouped_tensor_swap,
    werner_grouped_tensor_product_frame _ _ (fun _ => (1:ℝ)) f g hI]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [one_mul]
  congr 1
  funext q
  rw [werner_grouped_product_contraction_entry]
  simp [f,g]

private theorem pair_boundary_slice_floor (e : ι ≃ κ ⊕ Bool)
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (c : ℝ)
    (hTail : ∀ Y : NPT.Op κ 3, NPT.RankLE2 Y → c*NPT.frobSq Y ≤ NPT.q (1/3) Y) :
    (2/9)*c*NPT.frobSq C ≤ NPT.q (1/3) C := by
  let w := sitePairWordEquiv e
  let D := C.submatrix w w
  let K := wernerBellTensor (Finset.univ : Finset κ) (1/3)
  let Y (p : FixedWernerPair × FixedWernerPair) : NPT.Op κ 3 :=
    D.submatrix (fun a => (a,p.1)) (fun b => (b,p.2))
  have hD : ∃ A B : Matrix (NPT.Idx κ 3 × FixedWernerPair) (Fin 2) ℂ, D = A*Bᴴ := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix w id,B.submatrix w id,rfl⟩
  have hY (p : FixedWernerPair × FixedWernerPair) : NPT.RankLE2 (Y p) := by
    obtain ⟨A,B,hEq⟩ := hD
    refine ⟨A.submatrix (fun a => (a,p.1)) id, B.submatrix (fun b => (b,p.2)) id,?_⟩
    dsimp only [Y]
    rw [hEq]
    rfl
  have hFrob : (∑ a, ∑ b, Complex.normSq (D a b)) = NPT.frobSq C := by
    simp only [D,Matrix.submatrix_apply,NPT.frobSq]
    refine (Finset.sum_congr rfl fun a _ => Equiv.sum_comp w
      (fun b => Complex.normSq (C (w a) b))).trans ?_
    exact Equiv.sum_comp w (fun a => ∑ b, Complex.normSq (C a b))
  have hSum : (∑ p, NPT.frobSq (Y p)) = NPT.frobSq C := by
    have h := pair_identity_value (κ:=κ) (1 : Matrix (QutritBipartiteIndex κ) _ ℂ) D
    rw [grouped_tensor_identity,hFrob] at h
    simpa only [kernelValue_one,Fintype.sum_prod_type,NPT.frobSq,Y,Matrix.submatrix_apply] using h.symm
  have hq := pair_sector_split e C false false
  simp only [pairHitMask,sectorFactor,Bool.false_eq_true,ite_false,Finset.empty_union,
    boundary_mass_eq_q] at hq
  have h := (werner_two_copy_complement_conditioned D hD).1
  dsimp only at h
  rw [kernel_pair_one,pair_identity_value,← hq] at h
  have h2 : c*NPT.frobSq C ≤ ∑ p : FixedWernerPair × FixedWernerPair,
      wernerKernelValue K (fun q => D (q.1,p.1) (q.2,p.2)) := by
    rw [← hSum,Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    change c*NPT.frobSq (Y p) ≤ wernerKernelValue K (fun q => Y p q.1 q.2)
    have hp : wernerKernelValue K (fun q => Y p q.1 q.2) = NPT.q (1/3) (Y p) :=
      werner_bell_tensor_value (1/3) (by norm_num) (Y p)
    exact (hTail _ (hY p)).trans_eq hp.symm
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h

/-- Repeated disjoint two-site tests amplify the all-complement
Frobenius lower bound on every physical width-two matrix. -/
theorem werner_qutrit_boundary_repeated_pair_floor
    (n : ℕ) (hn : 2≤n) (C : NPT.Op (Fin n) 3) (hC : NPT.RankLE2 C) :
    ((2:ℝ)^(n/2)/(3:ℝ)^n)*NPT.frobSq C ≤ NPT.q (1/3) C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hSmall : n<4
    · have hn' : n/2=1 := by omega
      rw [hn',pow_one,← boundary_mass_eq_q]
      simpa only [Fintype.card_fin] using
        boundary_floor_at_least_two C hC (by simpa only [Fintype.card_fin] using hn)
    have hm : 2≤n-2 := by omega
    let e : Fin n ≃ Fin (n-2) ⊕ Bool :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_bool]; omega)
    have h := pair_boundary_slice_floor e C hC ((2:ℝ)^((n-2)/2)/(3:ℝ)^(n-2))
      (fun Y hY => ih (n-2) (by omega) hm Y hY)
    have hn' : n/2=(n-2)/2+1 := by omega
    have hpow : (3:ℝ)^n=(3:ℝ)^(n-2)*9 := by
      rw [← show (3:ℝ)^2=9 by norm_num,← pow_add]
      congr 1
      omega
    have hc : (2/9:ℝ)*((2:ℝ)^((n-2)/2)/(3:ℝ)^(n-2)) =
        (2:ℝ)^(n/2)/(3:ℝ)^n := by
      rw [hn',pow_succ,hpow]
      ring
    exact hc ▸ h

omit [Fintype κ] [DecidableEq κ] in
private theorem repeated_pair_floor_sector (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hcard : 2≤Fintype.card ι) :
    ((2:ℝ)^(Fintype.card ι/2)/(3:ℝ)^Fintype.card ι)*NPT.frobSq C ≤
      wernerQutritSectorMass C ∅ := by
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let v : NPT.Idx (Fin n) 3 ≃ NPT.Idx ι 3 :=
    ⟨fun x i => x (e i), fun y j => y (e.symm j), fun _ => by funext j; simp,
      fun _ => by funext i; simp⟩
  let D := C.submatrix v v
  have hD : NPT.RankLE2 D := by
    obtain ⟨A,B,rfl⟩ := hC
    exact ⟨A.submatrix v id,B.submatrix v id,rfl⟩
  have hF : NPT.frobSq D = NPT.frobSq C := by
    simp only [NPT.frobSq,D,Matrix.submatrix_apply]
    refine (Finset.sum_congr rfl fun a _ => Equiv.sum_comp v
      (fun b => Complex.normSq (C (v a) b))).trans ?_
    exact Equiv.sum_comp v (fun a => ∑ b, Complex.normSq (C a b))
  rw [boundary_mass_eq_q,← hF,← werner_q_copy_reindex e _ (by norm_num) C]
  exact werner_qutrit_boundary_repeated_pair_floor n hcard D hD

omit [Fintype κ] [DecidableEq κ] in
private theorem repeated_pair_full_hit (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hcard : 2≤Fintype.card ι) :
    (2:ℝ)^(Fintype.card ι/2)*wernerQutritSectorMass C Finset.univ ≤
      2*wernerQutritSectorMass C ∅ := by
  let a : ℝ := (2:ℝ)^(Fintype.card ι/2)
  let d : ℝ := (3:ℝ)^Fintype.card ι
  have hd : 0<d := by dsimp [d]; positivity
  have hf := full_bell_mass_rank_trace C hC
  have hb := repeated_pair_floor_sector C hC hcard
  change d*wernerQutritSectorMass C Finset.univ ≤ 2*NPT.frobSq C at hf
  change a/d*NPT.frobSq C ≤ wernerQutritSectorMass C ∅ at hb
  have ha : 0≤a/d := div_nonneg (by dsimp [a]; positivity) hd.le
  change a*wernerQutritSectorMass C Finset.univ ≤ 2*wernerQutritSectorMass C ∅
  calc
    _ = (a/d)*(d*wernerQutritSectorMass C Finset.univ) := by
      rw [← mul_assoc,div_mul_cancel₀ a hd.ne']
    _ ≤ (a/d)*(2*NPT.frobSq C) := mul_le_mul_of_nonneg_left hf ha
    _ = 2*(a/d*NPT.frobSq C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

omit [Fintype κ] [DecidableEq κ] in
/-- Each additional disjoint pair of Bell hits halves the bound
relative to the all-complement sector. The proof uses only
physical product conditioning of the original width-two factors. -/
theorem werner_qutrit_sector_exponential_hit_bound
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (S : Finset ι) (hS : 2≤S.card) :
    (2:ℝ)^(S.card/2)*wernerQutritSectorMass C S ≤ 2*wernerQutritSectorMass C ∅ := by
  let α := {i : ι // i ∉ S}
  let β := ↥S
  let D := C.submatrix (maskWordEquiv S) (maskWordEquiv S)
  let K := wernerBellTensor (Finset.univ : Finset α) (1/3)
  let E (k : α → WernerQutritFrameLabel) :=
    wernerGroupedProductContraction (complementLeft k) (complementRight k) D
  have hE (k : α → WernerQutritFrameLabel) : NPT.RankLE2 (E k) := by
    obtain ⟨A,B,rfl⟩ := hC
    exact werner_grouped_product_contraction_rank_two _ _
      (A.submatrix (maskWordEquiv S) id) (B.submatrix (maskWordEquiv S) id)
  have hMass (b : Bool) :
      wernerQutritSectorMass C (if b then S else ∅) =
        ∑ k : α → WernerQutritFrameLabel, complementWeight k *
          wernerQutritSectorMass (E k) (if b then (Finset.univ : Finset β) else ∅) := by
    rw [mask_sector_grouping S C b,werner_grouped_tensor_product_frame _ _
      complementWeight complementLeft complementRight werner_complement_tensor_product_frame]
    rfl
  have ht := hMass true
  have hf := hMass false
  simp only [ite_true, Bool.false_eq_true, ite_false] at ht hf
  rw [ht,hf,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hb := repeated_pair_full_hit (E k) (hE k)
    (by simpa only [Fintype.card_coe] using hS)
  have hh := mul_le_mul_of_nonneg_left hb (complementWeight_nonneg k)
  simp only [Fintype.card_coe] at hh
  convert hh using 1 <;> ring

omit [Fintype κ] [DecidableEq κ] in
/-- Summing the exact-pattern bounds over a degree preserves the
exponential coefficient and introduces only the binomial multiplicity. -/
theorem werner_qutrit_degree_exponential_hit_bound
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (k : ℕ) (hk : 2≤k) :
    (2:ℝ)^(k/2)*wernerQutritDegreeMass C k ≤
      ((Fintype.card ι).choose k:ℝ)*(2*wernerQutritSectorMass C ∅) := by
  unfold wernerQutritDegreeMass
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, 2*wernerQutritSectorMass C ∅ := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hcard := (Finset.mem_powersetCard.mp hS).2
      simpa only [hcard] using werner_qutrit_sector_exponential_hit_bound C hC S (hcard.symm ▸ hk)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ]

end RepeatedPairFloor

section RetainedMarkedTrace

private theorem marked_gram_trace_re {α ρ : Type*} [Fintype α] [Fintype ρ]
    (A : Matrix α ρ ℂ) :
    (Aᴴ*A).trace.re = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

private theorem marked_product_sum_norm_sq {α : Type*} [Fintype α] (f g : α → ℂ) :
    Complex.normSq (∑ i, f i*g i) ≤
      (∑ i, Complex.normSq (f i))*(∑ i, Complex.normSq (g i)) := by
  have hs := norm_sum_le Finset.univ (fun i => f i*g i)
  simp only [norm_mul] at hs
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  simpa only [Complex.normSq_eq_norm_sq] using
    (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans hcs

/-- The trace cap for a physical coefficient matrix with a finite
common factor width. Zero and dependent columns are allowed. -/
theorem werner_factor_width_trace_bound {α ρ : Type*} [Fintype α] [Fintype ρ] [DecidableEq ρ]
    (A B : Matrix α ρ ℂ) :
    Complex.normSq (A*Bᴴ).trace ≤
      (Fintype.card ρ:ℝ)*(∑ i, ∑ j, Complex.normSq ((A*Bᴴ) i j)) := by
  let G := Aᴴ*A
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix ρ ρ ℂ := hG.eigenvectorUnitary
  have hU' : U*Uᴴ=1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  let X := A*U
  let Y := B*U
  let e := hG.eigenvalues
  have hX : Xᴴ*X=Matrix.diagonal (fun i => (e i:ℂ)) := by
    calc
      _ = Uᴴ*G*U := by simp only [X,G,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by
        have h := hG.conjStarAlgAut_star_eigenvectorUnitary
        rw [Unitary.conjStarAlgAut_star_apply] at h
        exact h
  have hSame : A*Bᴴ=X*Yᴴ := by
    symm
    calc
      _ = A*(U*Uᴴ)*Bᴴ := by simp only [X,Y,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by simp only [hU',Matrix.mul_one]
  rw [hSame]
  let T (k : ρ) := (Yᴴ*X) k k
  let a (k : ρ) := ∑ i, Complex.normSq (X i k)
  let b (k : ρ) := ∑ i, Complex.normSq (Y i k)
  have hTr (Z : Matrix α ρ ℂ) (k : ρ) :
      ((Zᴴ*Z) k k).re = ∑ i, Complex.normSq (Z i k) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  have ha (k : ρ) : a k=e k := by
    change (∑ i, Complex.normSq (X i k)) = e k
    rw [← hTr X,hX,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  have hF : (∑ i, ∑ j, Complex.normSq ((X*Yᴴ) i j)) = ∑ k, a k*b k := by
    rw [← marked_gram_trace_re (X*Yᴴ)]
    have hcyc : ((X*Yᴴ)ᴴ*(X*Yᴴ)).trace = ((Xᴴ*X)*(Yᴴ*Y)).trace := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
      rw [show (Y*Xᴴ)*(X*Yᴴ)=Y*((Xᴴ*X)*Yᴴ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm Y ((Xᴴ*X)*Yᴴ),Matrix.mul_assoc]
    rw [hcyc,hX]
    simp only [Matrix.trace,Matrix.diag,Complex.re_sum,Matrix.diagonal_mul,Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ha k,hTr Y]
  have h0 (k : ρ) : Complex.normSq (T k) ≤ a k*b k := by
    have h := marked_product_sum_norm_sq (fun i => X i k) (fun i => star (Y i k))
    simpa only [T,a,b,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj,mul_comm] using h
  have hs := marked_product_sum_norm_sq T (fun _ => (1:ℂ))
  simp only [mul_one,Complex.normSq_one,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hs
  rw [Matrix.trace_mul_comm X Yᴴ]
  change Complex.normSq (∑ k, T k) ≤ _
  rw [hF]
  exact hs.trans (by rw [mul_comm (Fintype.card ρ:ℝ)]; exact
    mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ => h0 k) (by positivity))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def unmarkedSiteEmbedding (M : Finset ι) : {i : ι // i ∉ M} ↪ ι :=
  ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype ι] in
private theorem unmarked_site_mem (M : Finset ι) (U : Finset {i : ι // i ∉ M})
    (i : {i : ι // i ∉ M}) :
    i.val ∈ M ∪ U.map (unmarkedSiteEmbedding M) ↔ i ∈ U := by
  simp only [Finset.mem_union,i.property,false_or]
  change unmarkedSiteEmbedding M i ∈ U.map (unmarkedSiteEmbedding M) ↔ _
  exact Finset.mem_map' _

private theorem marked_pattern_grouping (M : Finset ι) (C : NPT.Op ι 3)
    (U : Finset {i : ι // i ∉ M}) :
    wernerQutritSectorMass C (M ∪ U.map (unmarkedSiteEmbedding M)) =
      wernerGroupedTensorValue (wernerQutritSectorKernel U)
        (wernerQutritSectorKernel (Finset.univ : Finset ↥M))
        (C.submatrix (maskWordEquiv M) (maskWordEquiv M)) := by
  let α := NPT.Idx {i // i ∉ M} 3
  let β := NPT.Idx ↥M 3
  let a : ((α × α) × (β × β)) ≃ ((α × β) × (α × β)) :=
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)), fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let u := a.trans (Equiv.prodCongr (maskWordEquiv M) (maskWordEquiv M))
  let T := M ∪ U.map (unmarkedSiteEmbedding M)
  let H := wernerQutritSectorKernel T
  let K := wernerQutritSectorKernel U
  let L := wernerQutritSectorKernel (Finset.univ : Finset ↥M)
  have hMatrix : H.submatrix u u = K⊗ₖL := by
    ext p q
    let f (i : ι) : ℂ :=
      (if i ∈ T then P else Q) (wernerSitePairAt i (u p)) (wernerSitePairAt i (u q))
    change (∏ i, f i) = _
    rw [← Equiv.prod_comp (hitComplementSplit M).symm f,Fintype.prod_sum_type]
    simp only [K,L,wernerQutritSectorKernel,Matrix.of_apply,Matrix.kroneckerMap_apply]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi : i.val ∈ T ↔ i ∈ U := unmarked_site_mem M U i
      simp [f,u,a,maskWordEquiv,hitComplementSplit,wernerSitePairAt,i.property,hi]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi : i.val ∈ T := Finset.mem_union_left _ i.property
      simp [f,u,a,maskWordEquiv,hitComplementSplit,wernerSitePairAt,i.property,hi]
  rw [wernerQutritSectorMass, ← kernelValue_reindex u H (fun p => C p.1 p.2), hMatrix]
  rfl

private theorem marked_pattern_sum (M : Finset ι) (f : Finset ι → ℝ) :
    (∑ S : Finset ι with M⊆S, f S) =
      ∑ U : Finset {i : ι // i ∉ M}, f (M ∪ U.map (unmarkedSiteEmbedding M)) := by
  let α := {i : ι // i ∉ M}
  let e : Finset α ↪ Finset ι :=
    ⟨fun U => M ∪ U.map (unmarkedSiteEmbedding M),by
      intro U V h
      change M ∪ U.map (unmarkedSiteEmbedding M) =
        M ∪ V.map (unmarkedSiteEmbedding M) at h
      ext i
      rw [← unmarked_site_mem M U,← unmarked_site_mem M V,h]⟩
  have he : (Finset.univ : Finset (Finset α)).map e = Finset.univ.filter (M⊆·) := by
    ext V
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨U,rfl⟩
      exact Finset.subset_union_left
    · intro h
      let U := Finset.univ.filter (fun i : α => i.val ∈ V)
      refine ⟨U,?_⟩
      ext i
      by_cases hi : i ∈ M
      · change i ∈ M ∪ U.map (unmarkedSiteEmbedding M) ↔ i ∈ V
        exact iff_of_true (Finset.mem_union_left _ hi) (h hi)
      · let j : α := ⟨i,hi⟩
        change j.val ∈ M ∪ U.map (unmarkedSiteEmbedding M) ↔ j.val ∈ V
        rw [unmarked_site_mem]
        simp [U]
  rw [← he,Finset.sum_map]
  rfl

private def markedBellWord (p : QutritBipartiteIndex ι) : ℂ :=
  if p.1=p.2 then 1 else 0

private theorem marked_full_bell_dyad :
    wernerQutritSectorKernel (Finset.univ : Finset ι) =
      ((1/3:ℝ)^Fintype.card ι) • vecMulVec
        (markedBellWord (ι:=ι)) (star (markedBellWord (ι:=ι))) := by
  have hv (p : QutritBipartiteIndex ι) :
      (∏ i, wernerBellVector (wernerSitePairAt i p)) = markedBellWord p := by
    by_cases hp : p.1=p.2
    · simp [markedBellWord,wernerBellVector,wernerSitePairAt,hp]
    · have hn : ¬ ∀ i, p.1 i=p.2 i := fun h => hp (funext h)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [show markedBellWord p=0 by simp [markedBellWord,hp]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wernerBellVector,wernerSitePairAt,hi])
  ext a b
  simp only [wernerQutritSectorKernel,Finset.mem_univ,ite_true,Matrix.of_apply,
    wernerQutritBellProjector,Matrix.smul_apply,Complex.real_smul,wernerBellRaw,
    Matrix.vecMulVec_apply,Pi.star_apply]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Complex.ofReal_pow]
  simp only [Complex.star_def,← map_prod,hv]

/-- A Bell-forced subset can increase Schmidt width only by its
local dimension. The full-hit mass is consequently controlled by
the total mass of its exact extensions in the same register. -/
theorem werner_qutrit_marked_full_hit_rank_trace
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (M : Finset ι) :
    (3:ℝ)^Fintype.card ι*wernerQutritSectorMass C Finset.univ ≤
      (2:ℝ)*(3:ℝ)^(2*M.card)*(∑ U : Finset ι with M⊆U, wernerQutritSectorMass C U) := by
  let α := {i : ι // i ∉ M}
  let β := ↥M
  let w := maskWordEquiv M
  let D := C.submatrix w w
  let T : NPT.Op α 3 := Matrix.of (fun a b => ∑ j : NPT.Idx β 3, D (a,j) (b,j))
  let s : ℝ := (1/3)^M.card
  have hVec :
      (fun p : QutritBipartiteIndex α =>
        ∑ r : QutritBipartiteIndex β, star (markedBellWord r)*D (p.1,r.1) (p.2,r.2)) =
          fun p => T p.1 p.2 := by
    funext p
    simp only [Fintype.sum_prod_type,markedBellWord,apply_ite star,star_one,star_zero,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,T,Matrix.of_apply]
  have hValue (U : Finset α) :
      wernerGroupedTensorValue (wernerQutritSectorKernel U)
          (wernerQutritSectorKernel (Finset.univ : Finset β)) D =
        s*wernerQutritSectorMass T U := by
    rw [marked_full_bell_dyad,tensorValue_smul_right,werner_grouped_tensor_swap,
      werner_grouped_tensor_dyad, Fintype.card_coe]
    change s*wernerKernelValue (wernerQutritSectorKernel U)
      (fun p => ∑ r : QutritBipartiteIndex β, star (markedBellWord r)*D (p.1,r.1) (p.2,r.2)) = _
    rw [hVec]
    rfl
  have hs :
      (∑ U : Finset ι with M⊆U, wernerQutritSectorMass C U) = s*NPT.frobSq T := by
    rw [marked_pattern_sum,← sector_mass_sum_frob,Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    exact (marked_pattern_grouping M C U).trans (hValue U)
  have hTrace : T.trace=C.trace := by
    let f (i : NPT.Idx ι 3) := C i i
    change (∑ a : NPT.Idx α 3, ∑ j : NPT.Idx β 3, f (w (a,j))) = ∑ i, f i
    exact (Fintype.sum_prod_type (fun p => f (w p))).symm.trans (Equiv.sum_comp w f)
  have hRank : Complex.normSq T.trace ≤ (2*(3:ℝ)^M.card)*NPT.frobSq T := by
    obtain ⟨A,B,hAB⟩ := hC
    let XA : Matrix (NPT.Idx α 3) (NPT.Idx β 3 × Fin 2) ℂ :=
      Matrix.of fun a j => A (w (a,j.1)) j.2
    let XB : Matrix (NPT.Idx α 3) (NPT.Idx β 3 × Fin 2) ℂ :=
      Matrix.of fun a j => B (w (a,j.1)) j.2
    have hT : T=XA*XBᴴ := by
      ext a b
      simp [T,D,hAB,XA,XB,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
    have hh := werner_factor_width_trace_bound XA XB
    have hc : (Fintype.card (NPT.Idx β 3 × Fin 2):ℝ) = 2*(3:ℝ)^M.card := by
      have k : Fintype.card (NPT.Idx β 3)=3^M.card := by
        simp [NPT.Idx,β]
      simp [Fintype.card_prod,k,mul_comm]
    rw [hT]
    rw [hc] at hh
    exact hh
  rw [full_bell_mass_eq_trace,← mul_assoc,← mul_pow,
    show (3:ℝ)*(1/3)=1 by norm_num,one_pow,one_mul,hs,← hTrace]
  have hc : (2:ℝ)*(3:ℝ)^(2*M.card)*s=2*(3:ℝ)^M.card := by
    change (2:ℝ)*(3:ℝ)^(2*M.card)*(1/3:ℝ)^M.card=(2:ℝ)*(3:ℝ)^M.card
    rw [show 2*M.card=M.card+M.card by omega,pow_add]
    calc
      _ = 2*(3:ℝ)^M.card*((3:ℝ)*(1/3))^M.card := by rw [mul_pow]; ring
      _ = _ := by norm_num
  rw [← mul_assoc,hc]
  exact hRank

/-- A high-degree exact Bell pattern pays for its mass through
the patterns that retain every site in a prescribed marked subset.
Spectators outside S use the same complementary product frame. -/
theorem werner_qutrit_retained_marked_rank_trace
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (S A : Finset ι) (hAS : A⊆S) :
    (3:ℝ)^S.card*wernerQutritSectorMass C S ≤
      (2:ℝ)*(3:ℝ)^(2*A.card)*
        (∑ U ∈ S.powerset with A⊆U, wernerQutritSectorMass C U) := by
  let α := {i : ι // i ∉ S}
  let β := ↥S
  let W := retainedSiteEmbedding S
  let M : Finset β := Finset.univ.filter (fun i => i.val ∈ A)
  have hM : M.map W=A := by
    ext i
    simp only [M,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,he⟩
      exact he ▸ hj
    · intro hi
      exact ⟨⟨i,hAS hi⟩,hi,rfl⟩
  have hc : M.card=A.card := by rw [← hM,Finset.card_map]
  have hSub (U : Finset β) : A⊆U.map W ↔ M⊆U := by
    rw [← hM]
    constructor
    · intro h i hi
      have hm : W i∈M.map W := Finset.mem_map.mpr ⟨i,hi,rfl⟩
      exact (Finset.mem_map' _).mp (h hm)
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_map.mpr ⟨j,h hj,rfl⟩
  let D := C.submatrix (maskWordEquiv S) (maskWordEquiv S)
  let K := wernerBellTensor (Finset.univ : Finset α) (1/3)
  let E (k : α → WernerQutritFrameLabel) :=
    wernerGroupedProductContraction (complementLeft k) (complementRight k) D
  have hE (k : α → WernerQutritFrameLabel) : NPT.RankLE2 (E k) := by
    obtain ⟨X,Y,rfl⟩ := hC
    exact werner_grouped_product_contraction_rank_two _ _
      (X.submatrix (maskWordEquiv S) id) (Y.submatrix (maskWordEquiv S) id)
  have hFrame (U : Finset β) :
      wernerGroupedTensorValue K (wernerQutritSectorKernel U) D =
        ∑ k : α → WernerQutritFrameLabel, complementWeight k*wernerQutritSectorMass (E k) U := by
    rw [werner_grouped_tensor_product_frame _ _ complementWeight complementLeft complementRight
      werner_complement_tensor_product_frame]
    rfl
  have hTop : wernerQutritSectorMass C S =
      ∑ k : α → WernerQutritFrameLabel,
        complementWeight k*wernerQutritSectorMass (E k) Finset.univ := by
    simpa only [ite_true] using (mask_sector_grouping S C true).trans (hFrame Finset.univ)
  have hSum : (∑ U ∈ S.powerset with A⊆U, wernerQutritSectorMass C U) =
      ∑ k : α → WernerQutritFrameLabel, complementWeight k *
        (∑ U : Finset β with M⊆U, wernerQutritSectorMass (E k) U) := by
    rw [Finset.sum_filter,retained_pattern_sum]
    calc
      _ = ∑ U : Finset β with M⊆U, ∑ k : α → WernerQutritFrameLabel,
          complementWeight k*wernerQutritSectorMass (E k) U := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => ?_
        change (if A⊆U.map W then wernerQutritSectorMass C (U.map W) else 0) = _
        simp only [hSub U]
        by_cases h : M⊆U
        · simp only [h,ite_true]
          exact (retained_pattern_grouping S C U).trans (hFrame U)
        · simp [h]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
  rw [hTop,hSum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (werner_qutrit_marked_full_hit_rank_trace (E k) (hE k) M) (complementWeight_nonneg k)
  simp only [Fintype.card_coe,hc] at h
  convert h using 1 <;> ring

/-- Summing the singleton-marked bounds on a retained register
charges each compatible pattern once for each of its Bell hits. -/
theorem werner_qutrit_retained_hit_count_trace
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C) (S : Finset ι) :
    (S.card:ℝ)*(3:ℝ)^S.card*wernerQutritSectorMass C S ≤
      18*(∑ U ∈ S.powerset, (U.card:ℝ)*wernerQutritSectorMass C U) := by
  let p := wernerQutritSectorMass C
  have hCharge :
      (∑ i ∈ S, ∑ U ∈ S.powerset with ({i}:Finset ι)⊆U, p U) =
        ∑ U ∈ S.powerset, (U.card:ℝ)*p U := by
    simp_rw [Finset.sum_filter,Finset.singleton_subset_iff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hs : S.filter (· ∈ U) = U := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hi => ⟨(Finset.mem_powerset.mp hU) hi,hi⟩⟩
    rw [← Finset.sum_filter,hs,Finset.sum_const,nsmul_eq_mul]
  have h := Finset.sum_le_sum (s:=S) (fun i hi =>
    werner_qutrit_retained_marked_rank_trace C hC S {i} (Finset.singleton_subset_iff.mpr hi))
  change (∑ _ ∈ S, (3:ℝ)^S.card*p S) ≤
      ∑ i ∈ S, (2:ℝ)*(3:ℝ)^(2*({i}:Finset ι).card)*
        (∑ U ∈ S.powerset with ({i}:Finset ι)⊆U, p U) at h
  simp only [Finset.card_singleton,Nat.mul_one,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,hCharge] at h
  norm_num at h
  change (S.card:ℝ)*(3:ℝ)^S.card*p S ≤ _
  simpa only [mul_assoc] using h

/-- If a width-two physical input has no one- or two-hit sector,
no higher exact Bell-hit sector can carry mass. -/
theorem werner_qutrit_no_high_hits_without_low_hits
    (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hLow : ∀ S : Finset ι, S.card=1 ∨ S.card=2 → wernerQutritSectorMass C S=0)
    (S : Finset ι) (hS : S.Nonempty) :
    wernerQutritSectorMass C S=0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hsmall : n=1 ∨ n=2
    · exact hLow S (hn ▸ hsmall)
    have hn₀ : 0<n := hn ▸ Finset.card_pos.mpr hS
    have hn₁ : 3≤S.card := by omega
    obtain ⟨i,hi⟩ := hS
    have h := werner_qutrit_retained_marked_rank_trace C hC S {i} (Finset.singleton_subset_iff.mpr hi)
    have hsum : (∑ U ∈ S.powerset with ({i} : Finset ι)⊆U, wernerQutritSectorMass C U) =
        wernerQutritSectorMass C S := by
      rw [Finset.sum_eq_single S]
      · intro U hU hne
        obtain ⟨hU,hm⟩ := Finset.mem_filter.mp hU
        have hsub := Finset.mem_powerset.mp hU
        have hcard : U.card<n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
        exact ih U.card hcard U ⟨i,hm (Finset.mem_singleton_self i)⟩ rfl
      · intro hn
        exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl,
          Finset.singleton_subset_iff.mpr hi⟩))
    rw [hsum,Finset.card_singleton] at h
    norm_num at h
    have hPow : (27:ℝ) ≤ (3:ℝ)^S.card := calc
      _ = (3:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn₁
    have hp := werner_qutrit_sector_mass_nonneg C S
    have hh := (mul_le_mul_of_nonneg_right hPow hp).trans h
    linarith only [hh,hp]

/-- An all-copy physical class with exactly zero first and second
Bell-hit degrees has a nonnegative signed expectation throughout
the given parameter range. -/
theorem werner_qutrit_no_low_hits_signed_nonneg
    (g : ℝ) (hg : g<8) (C : NPT.Op ι 3) (hC : NPT.RankLE2 C)
    (hLow : ∀ S : Finset ι, S.card=1 ∨ S.card=2 → wernerQutritSectorMass C S=0) :
    0≤NPT.q ((1+g)/3) C := by
  rw [werner_qutrit_q_sector_expansion g hg,Finset.sum_eq_single (∅ : Finset ι)]
  · simpa only [Finset.card_empty,pow_zero,one_mul] using werner_qutrit_sector_mass_nonneg C ∅
  · intro U _ hU
    rw [werner_qutrit_no_high_hits_without_low_hits C hC hLow U (Finset.nonempty_iff_ne_empty.mpr hU),mul_zero]
  · simp

end RetainedMarkedTrace

end WernerNPT
