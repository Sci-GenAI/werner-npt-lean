import WernerNPT.FaisalBellBasis
import WernerNPT.WernerSeparableCompose

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

/-- A real Pauli matrix with the two phase bits supplied as a label. -/
def faisalPauli (p : FaisalBellIndex) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => (realPauli p i j : ℂ)

/-- The sum of the four bilateral Pauli branches. -/
noncomputable def faisalPauliTwirl (R : Matrix FaisalBellIndex FaisalBellIndex ℂ) :
    Matrix FaisalBellIndex FaisalBellIndex ℂ :=
  wernerSeparableCompress R (fun p => (faisalPauli p)ᴴ) (fun p => (faisalPauli p)ᴴ)

private def pauliPhase (p a : FaisalBellIndex) : ℤ :=
  if Bool.xor (p.1 && a.2) (p.2 && a.1) then -1 else 1

private theorem faisal_pauli_action (p a : FaisalBellIndex) :
    wernerLocalProduct (faisalPauli p) (faisalPauli p) *ᵥ faisalBellVector a =
      (pauliPhase p a : ℂ) • faisalBellVector a := by
  funext r
  change (∑ s : FaisalBellIndex, (realPauli p r.1 s.1 : ℂ) *
    (realPauli p r.2 s.2 : ℂ) * (bellInteger a s : ℂ)) = _
  change _ = (pauliPhase p a : ℂ)*(bellInteger a r : ℂ)
  exact_mod_cast (faisal_bell_pauli_action p a r)

private theorem faisal_pauli_branch_dyad (p a b : FaisalBellIndex) :
    (wernerLocalProduct (faisalPauli p)ᴴ (faisalPauli p)ᴴ)ᴴ *
      faisalBellDyad a b * wernerLocalProduct (faisalPauli p)ᴴ (faisalPauli p)ᴴ =
        ((pauliPhase p a*pauliPhase p b : ℤ) : ℂ) • faisalBellDyad a b := by
  unfold faisalBellDyad
  rw [werner_filter_dyad]
  simp only [werner_local_product_conjTranspose, Matrix.conjTranspose_conjTranspose,
    faisal_pauli_action, faisal_bell_vector_real]
  ext i j
  have hb : (starRingEnd ℂ) (faisalBellVector b j)=faisalBellVector b j :=
    congrFun (faisal_bell_vector_real b) j
  simp [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, hb]
  ring

private theorem faisal_pauli_twirl_dyad (a b : FaisalBellIndex) :
    faisalPauliTwirl (faisalBellDyad a b) =
      if a=b then (4 : ℂ) • faisalBellDyad a b else 0 := by
  unfold faisalPauliTwirl wernerSeparableCompress
  simp only [faisal_pauli_branch_dyad, ← Finset.sum_smul]
  have hh : (∑ p : FaisalBellIndex, ((pauliPhase p a*pauliPhase p b : ℤ) : ℂ)) =
      (if a=b then 4 else 0 : ℂ) := by
    exact_mod_cast (faisal_bell_pauli_dephases a b)
  rw [hh]
  by_cases he : a=b <;> simp [he]

/-- The physical bilateral Pauli sum removes off-diagonal Bell
entries and retains each diagonal probability with scale four. -/
theorem faisal_pauli_twirl_is_bell_mix (R : Matrix FaisalBellIndex FaisalBellIndex ℂ)
    (hR : R.PosSemidef) :
    faisalPauliTwirl R = (4 : ℝ) • faisalBellMix (faisalBellProbability R) := by
  calc
    _ = faisalPauliTwirl (∑ a, ∑ b, (faisalBellCoefficient R a b/4) • faisalBellDyad a b) :=
      congrArg faisalPauliTwirl (faisal_bell_decompose R)
    _ = _ := by
      dsimp only [faisalPauliTwirl]
      simp_rw [werner_separable_compress_sum, werner_separable_compress_smul]
      change (∑ a, ∑ b, (faisalBellCoefficient R a b/4) • faisalPauliTwirl (faisalBellDyad a b)) = _
      simp only [faisal_pauli_twirl_dyad, smul_ite, smul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        faisalBellMix, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [faisal_bell_coefficient_real R hR a]
      ext i j
      simp [faisalBellProjector, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      ring

end WernerNPT
