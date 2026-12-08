import WernerNPT.TabiaRawBalanceTransfer
import WernerNPT.TabiaBalancedPrincipalTest
import WernerNPT.TabiaMatchedAllColorCovariance
import WernerNPT.TabiaWeightEnumeration

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

noncomputable local instance instDecidableEqMatchedCanonical : DecidableEq TabiaMatchedBasis :=
  Classical.decEq _

set_option maxRecDepth 15000 in
set_option maxHeartbeats 650000 in
/-- The canonically numbered balanced block suffices for positivity
of the full Hermitian physical matched test. -/
theorem tabia_integer_test_psd_of_canonical_block (test : Fin 3)
    (hHermitian : (tabiaIntegerTestComplex test).IsHermitian)
    (hBalanced : (tabiaBalancedIntegerTest test).PosSemidef) :
    (tabiaIntegerTestComplex test).PosSemidef := by
  let weight (i : TabiaMatchedBasis) := tabiaCoreWeight i.2
  refine tabia_posSemidef_of_raw_canonical_balanced_test weight tabiaMatchedOccupationMass
    (tabiaIntegerTestComplex test) tabiaNormalizedMatchedRoot tabia_matched_occupation_mass_pos
    hHermitian ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact tabia_core_weight_sum i.2
  · intro i j h
    simp only [tabiaIntegerTestComplex, Matrix.map_apply,
      tabia_test_assembly_zero_off_weight test i j h, map_zero]
  · intro i j _
    exact tabia_matched_root_bracket i j
  · intro i j
    change tabiaNormalizedMatchedTest test * (tabiaNormalizedMatchedRoot i j)ᴴ =
      (tabiaNormalizedMatchedRoot i j)ᴴ * tabiaNormalizedMatchedTest test
    rw [tabia_matched_root_adjoint]
    exact tabia_normalized_matched_test_commutes test j i
  · intro i j r t _
    exact tabia_matched_root_adjoint_zero_off_shift i j r t
  · intro x hx
    exact tabia_balanced_integer_test_quadratic test hBalanced x hx

end WernerNPT.Tabia
