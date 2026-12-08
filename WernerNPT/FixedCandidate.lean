import NPT.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace WernerNPT

/-- The fixed qutrit Werner parameter used in the all-copy problem. -/
noncomputable def fixedWernerParameter : ℝ := (1 + (1/2 : ℝ)^256)/3

/-- The all-copy inequality at the fixed parameter, in Costa Rico's
rank-two partial-trace formulation. -/
abbrev AllCopyFixedCandidate : Prop :=
  ∀ copies : ℕ, NPT.EP (Fin copies) 3 fixedWernerParameter

abbrev FixedWernerPair := Fin 3 × Fin 3

/-- The real matrix of the normalized qutrit Werner state. -/
noncomputable def qutritWernerState (t : ℝ) :
    Matrix FixedWernerPair FixedWernerPair ℝ :=
  Matrix.of fun a b =>
    ((if a = b then 1 else 0) -
      t * (if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0)) / (9-3*t)

/-- Partial transpose in the second qutrit's computational basis. -/
def qutritWernerPartialTranspose {R : Type*}
    (state : Matrix FixedWernerPair FixedWernerPair R) :
    Matrix FixedWernerPair FixedWernerPair R :=
  Matrix.of fun a b => state (a.1,b.2) (b.1,a.2)

/-- The unnormalized maximally entangled vector on two qutrits. -/
noncomputable def qutritWernerOmega (a : FixedWernerPair) : ℝ :=
  if a.1 = a.2 then 1 else 0

/-- The real quadratic form of the state decomposes into squared
coordinates and squared differences under the swap. -/
theorem qutrit_werner_quadratic_form (t : ℝ) (v : FixedWernerPair → ℝ) :
    (∑ a, v a * (qutritWernerState t).mulVec v a) =
      ((1-t)*(∑ a, (v a)^2) +
        (t/2)*(∑ a : FixedWernerPair, (v a - v (a.2,a.1))^2))/(9-3*t) := by
  norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_succ, qutritWernerState]
  ring

theorem qutrit_werner_symmetric (t : ℝ) :
    (qutritWernerState t).transpose = qutritWernerState t := by
  ext a b
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  simp [qutritWernerState, eq_comm, and_comm]

theorem qutrit_werner_trace (t : ℝ) (ht : 9-3*t ≠ 0) :
    (qutritWernerState t).trace = 1 := by
  norm_num [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, qutritWernerState]
  calc
    _ = (9-3*t)/(9-3*t) := by ring
    _ = 1 := div_self ht

theorem qutrit_werner_omega_eigenvector (t : ℝ) (a : FixedWernerPair) :
    (qutritWernerPartialTranspose (qutritWernerState t)).mulVec qutritWernerOmega a =
      ((1-3*t)/(9-3*t))*qutritWernerOmega a := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_succ, qutritWernerState, qutritWernerPartialTranspose,
      qutritWernerOmega] <;> ring

theorem fixed_werner_candidate_parameter_range :
    1/3 < fixedWernerParameter ∧ fixedWernerParameter < 1/2 := by
  norm_num [fixedWernerParameter]

theorem fixed_werner_candidate_trace :
    (qutritWernerState fixedWernerParameter).trace = 1 := by
  apply qutrit_werner_trace
  linarith only [fixed_werner_candidate_parameter_range.2]

theorem fixed_werner_candidate_nonnegative (v : FixedWernerPair → ℝ) :
    0 ≤ ∑ a, v a * (qutritWernerState fixedWernerParameter).mulVec v a := by
  have ht : 0 ≤ fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.1]
  rw [qutrit_werner_quadratic_form]
  apply div_nonneg
  · exact add_nonneg
      (mul_nonneg (by linarith only [fixed_werner_candidate_parameter_range.2])
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by linarith only [ht])
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · linarith only [fixed_werner_candidate_parameter_range.2]

/-- The normalized partial transpose has a strictly negative eigenvalue
on a nonzero vector, certifying the NPT part of the fixed-state goal. -/
theorem fixed_werner_candidate_npt :
    ∃ eigenvalue : ℝ, eigenvalue < 0 ∧
      qutritWernerOmega (0,0) = 1 ∧
      ∀ a, (qutritWernerPartialTranspose (qutritWernerState fixedWernerParameter)).mulVec
        qutritWernerOmega a = eigenvalue*qutritWernerOmega a := by
  refine ⟨(1-3*fixedWernerParameter)/(9-3*fixedWernerParameter), ?_, ?_, ?_⟩
  · apply div_neg_of_neg_of_pos
    · linarith only [fixed_werner_candidate_parameter_range.1]
    · linarith only [fixed_werner_candidate_parameter_range.2]
  · simp [qutritWernerOmega]
  · exact qutrit_werner_omega_eigenvector fixedWernerParameter

end WernerNPT
