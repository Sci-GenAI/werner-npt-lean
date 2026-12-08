import WernerNPT.TabiaWeightNormalizationTransfer
import WernerNPT.TabiaDiagramWeightSupport
import WernerNPT.TabiaIntegerRaisingRows
import WernerNPT.TabiaQutritAnchor

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

noncomputable local instance : DecidableEq TabiaMatchedBasis := Classical.decEq _
noncomputable local instance : DecidableEq TabiaWeight := Classical.decEq _

/-- Multiplicity of an unnormalized occupation vector on either flag. -/
noncomputable def tabiaMatchedOccupationMass (r : TabiaMatchedBasis) : ℝ :=
  (tabiaOccupationMultiplicity r.2.1.1 : ℝ) * (tabiaOccupationMultiplicity r.2.1.2 : ℝ)

theorem tabia_matched_occupation_mass_pos (r : TabiaMatchedBasis) :
    0 < tabiaMatchedOccupationMass r := by
  unfold tabiaMatchedOccupationMass
  exact mul_pos
    (by exact_mod_cast tabia_occupation_multiplicity_positive r.2.1.1)
    (by exact_mod_cast tabia_occupation_multiplicity_positive r.2.1.2)

/-- The physical simple raising actions on the two matched flags. -/
def tabiaMatchedRaising (q : Fin 2) : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ :=
  Matrix.of fun r t => if r.1 = t.1 then (tabiaIntegerRaisingEntry q r.2 t.2 : ℂ) else 0

def tabiaNextWeight (q : Fin 2) (w : TabiaWeight) : TabiaWeight :=
  w + tabiaColorChargeStep (tabiaRaisingTargetColor q) (tabiaRaisingSourceColor q)

private def weightScore (w : TabiaWeight) : ℤ := w 0 - w 2

private theorem score_increases (q : Fin 2) (w : TabiaWeight) :
    weightScore w < weightScore (tabiaNextWeight q w) := by
  fin_cases q <;>
    simp only [weightScore, tabiaNextWeight, Pi.add_apply, tabiaColorChargeStep,
      tabiaRaisingTargetColor, tabiaRaisingSourceColor] <;>
    norm_num <;> omega

/-- Both actual simple raising actions shift each matrix entry by
its corresponding physical signed root. -/
theorem tabia_matched_raising_zero_off_shift (q : Fin 2) (r t : TabiaMatchedBasis)
    (h : tabiaCoreWeight r.2 ≠ tabiaNextWeight q (tabiaCoreWeight t.2)) :
    tabiaMatchedRaising q r t = 0 := by
  have hZero : tabiaIntegerRaisingEntry q r.2 t.2 = 0 := by
    by_contra hNonzero
    exact h (tabia_integer_core_generator_weight_shift
      (tabiaRaisingTargetColor q) (tabiaRaisingSourceColor q) r.2 t.2 hNonzero)
  simp [tabiaMatchedRaising, hZero]

noncomputable def tabiaIntegerTestComplex (test : Fin 3) :
    Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ :=
  (tabiaMatchedAssemblyMatrix test).map (Int.castRingHom ℂ)

/-- Positivity of an actual integer test follows from its raw
weight-block estimates once normalized generator commutation holds. -/
theorem tabia_integer_test_psd_of_physical_weight_blocks (test : Fin 3)
    (hH : (tabiaIntegerTestComplex test).IsHermitian)
    (hComm : ∀ q : Fin 2,
      let H := occupationInvScale tabiaMatchedOccupationMass * tabiaIntegerTestComplex test *
        occupationInvScale tabiaMatchedOccupationMass
      let R := occupationScale tabiaMatchedOccupationMass * tabiaMatchedRaising q *
        occupationInvScale tabiaMatchedOccupationMass
      H * R = R * H)
    (hBlock : ∀ w x, (∀ i : TabiaMatchedBasis, tabiaCoreWeight i.2 ≠ w → x i = 0) →
      (∀ q : Fin 2, tabiaMatchedRaising q *ᵥ x = 0) →
      0 ≤ (dotProduct (star x) (tabiaIntegerTestComplex test *ᵥ x)).re) :
    (tabiaIntegerTestComplex test).PosSemidef := by
  refine tabia_posSemidef_of_raw_weight_tests (fun i : TabiaMatchedBasis => tabiaCoreWeight i.2)
    tabiaNextWeight weightScore (tabiaIntegerTestComplex test) tabiaMatchedRaising
    tabiaMatchedOccupationMass tabia_matched_occupation_mass_pos hH ?_ hComm
    tabia_matched_raising_zero_off_shift score_increases hBlock
  intro i j h
  simp only [tabiaIntegerTestComplex, Matrix.map_apply, tabia_test_assembly_zero_off_weight test i j h,
    map_zero]

end WernerNPT.Tabia
