import WernerNPT.TabiaOutputOccupationMoments
import WernerNPT.FaisalTabiaParameterTransfer

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
/-- The mixed moment after adding the two head counts to the same
eleven-site spectator occupation. -/
theorem tabia_spectator_output_moment :
    Fintype.card (FiniteHistogram (Fin 3) 11) = 78 ∧
      ∀ i j : Fin 3, i≠j →
        (∑ h : FiniteHistogram (Fin 3) 11, ((h.val i).val+1)*((h.val j).val+1))=1365 := by
  decide +kernel

/-- Unnormalized identity coefficient obtained from the diagonal
occupation moments. -/
noncomputable def tabiaSeedIdentityCoefficient : ℝ :=
  91 + (364/12 : ℝ)*(-1080/1109+11235000/754973) +
    (-1080/1109)*(11235000/754973)*(1001/144)

/-- Unnormalized flip coefficient obtained from the spectator moment. -/
noncomputable def tabiaSeedFlipCoefficient : ℝ :=
  (-1080/1109)*(11235000/754973)*(1365/144)

noncomputable def tabiaSeedOutputTrace : ℝ :=
  9*tabiaSeedIdentityCoefficient + 3*tabiaSeedFlipCoefficient

/-- The two moment coefficients give a positive multiple of the
normalized qutrit seed density matrix. -/
theorem tabia_seed_moment_matrix :
    0 < tabiaSeedOutputTrace ∧
      (Matrix.of fun r t : FixedWernerPair =>
        (if r=t then tabiaSeedIdentityCoefficient else 0) +
        (if r.1=t.2 ∧ r.2=t.1 then tabiaSeedFlipCoefficient else 0)) =
      tabiaSeedOutputTrace • qutritWernerState tabiaQutritSeedParameter := by
  constructor
  · norm_num [tabiaSeedOutputTrace,tabiaSeedIdentityCoefficient,tabiaSeedFlipCoefficient]
  · apply Matrix.ext
    intro r t
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,qutritWernerState]
    split_ifs <;>
      norm_num [tabiaSeedOutputTrace,tabiaSeedIdentityCoefficient,tabiaSeedFlipCoefficient,
        tabiaQutritSeedParameter]

end WernerNPT.Tabia
