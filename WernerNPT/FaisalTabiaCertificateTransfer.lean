import WernerNPT.FaisalGenericBellCap
import WernerNPT.FaisalTabiaParameterTransfer
import WernerNPT.PhysicalBridge

open Matrix
open scoped BigOperators

namespace WernerNPT

private theorem complex_pairing_qutrit_kernel {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix (QutritBipartiteIndex ι) (QutritBipartiteIndex ι) ℝ)
    (ψ : QutritBipartiteIndex ι → ℂ) :
    (faisalPairing (K.map Complex.ofReal) ψ ψ).re = wernerPhysicalExpectation K ψ := by
  simp only [faisalPairing, wernerPhysicalExpectation, Matrix.mulVec, dotProduct,
    Pi.star_apply, Matrix.map_apply, Finset.mul_sum, Complex.re_sum, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ((K i j : ℂ)*(star (ψ i)*ψ j)).re := by
      congr 1
      ring
    _ = _ := by simp [Complex.mul_re]

private theorem pairing_positive_real_scale {α : Type} [Fintype α]
    (s : ℝ) (M : Matrix α α ℂ) (v : α → ℂ) :
    (faisalPairing (s • M) v v).re = s * (faisalPairing M v v).re := by
  simp [faisalPairing, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re]

/-- It suffices to supply the finite Tabia–Hsieh Choi certificate and
identify its anchor output with a positive multiple of the seed. -/
theorem fixed_candidate_of_tabia_certificate {ιA ιB : Type}
    [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (C : FaisalCertificate.ProductCertificate ιA ιB (Fin 3) (Fin 3))
    (s : ℝ) (hs : 0 < s)
    (hOut : FaisalCertificate.anchorState C =
      s • (qutritWernerState tabiaQutritSeedParameter).map Complex.ofReal) :
    AllCopyFixedCandidate := by
  apply fixed_candidate_of_tabia_seed
  intro n X hX
  obtain ⟨A,B,hX⟩ := (vectorized_two_product_terms_iff X).2 hX
  let κ := Fin n
  let K := tensorWernerPartialTranspose (tensorQutritWerner (ι := κ) tabiaQutritSeedParameter)
  let ψ : QutritBipartiteIndex κ → ℂ := fun a => X a.1 a.2
  have hψ : wernerLocalProduct (Matrix.of A) (Matrix.of B) *ᵥ wernerFilterBell = ψ := by
    rw [werner_local_product_bell]
    funext ij
    exact (hX ij.1 ij.2).symm
  have hTensor : wernerBobTranspose (FaisalCertificate.grouped (FaisalCertificate.anchorState C) κ) =
      s^n • K.map Complex.ofReal := by
    rw [hOut]
    ext i j
    simp [K, tensorWernerPartialTranspose, tensorQutritWerner,
      FaisalCertificate.grouped, faisalTensor, faisalWordEquiv, wernerBobTranspose,
      Matrix.smul_apply, Complex.real_smul, Finset.prod_mul_distrib, κ]
  have h := (FaisalCertificate.anchor_all_copy_rank_two (κ := κ) C)
    (Matrix.of A) (Matrix.of B)
  dsimp only at h
  rw [hψ,hTensor,pairing_positive_real_scale,complex_pairing_qutrit_kernel] at h
  have hpos : 0 < s^n := pow_pos hs _
  have hq := nonneg_of_mul_nonneg_right h hpos
  change 0 ≤ wernerPhysicalExpectation
    (tensorWernerPartialTranspose (tensorQutritWerner tabiaQutritSeedParameter))
    (fun a : QutritBipartiteIndex κ => X a.1 a.2) at hq
  rw [tensor_werner_expectation_eq_q] at hq
  have hden : 0 < 9-3*tabiaQutritSeedParameter := by norm_num [tabiaQutritSeedParameter]
  simpa using (le_div_iff₀ (pow_pos hden _)).mp hq

end WernerNPT
