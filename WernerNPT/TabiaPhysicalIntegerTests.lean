import WernerNPT.TabiaFixedStateArithmeticTransfer
import WernerNPT.TabiaFirstEntryAssembly
import WernerNPT.TabiaSecondEntryAssembly
import WernerNPT.TabiaThirdEntryAssembly
import WernerNPT.TabiaPhysicalProductNumerator

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

private theorem cast_linear_sub {m : Type*} (J D : Matrix m m ℤ) (a b : ℤ) :
    ((a • J - b • D).map (fun k : ℤ => (k : ℂ))) =
      (a : ℂ) • J.map (fun k : ℤ => (k : ℂ)) - (b : ℂ) • D.map (fun k : ℤ => (k : ℂ)) := by
  apply Matrix.ext
  intro r t
  simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Int.cast_sub,Int.cast_mul]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 420000 in
/-- The second integer test is the physical (2J-D) test at a
positive common product denominator. -/
theorem tabia_second_test_matches_physical :
    tabiaIntegerTestComplex 1 =
      (tabiaProductScale : ℂ) •
        (let J := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex
         J+J-tabiaMatchedDefect) := by
  change (tabiaMatchedAssemblyMatrix 1).map (fun x : ℤ => (x : ℂ)) = _
  rw [tabia_second_test_integer_entry_assembly,cast_linear_sub]
  simp only [Int.cast_ofNat,tabia_matched_product_numerator_physical,tabia_product_scale_defect_entry,
    two_smul,smul_add,smul_sub]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 420000 in
/-- The integer tests and the matched kernel equation suffice for the
same fixed Werner state at every copy number. -/
theorem tabia_fixed_candidate_of_physical_integer_tests
    (hPSD : ∀ q, (tabiaIntegerTestComplex q).PosSemidef)
    (hKernel : tabiaMatchedDefect*(tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id)=0) :
    AllCopyFixedCandidate := by
  have hFirst :
      tabiaIntegerTestComplex 0 =
        tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ)) +
        (tabiaDiagramDenominator : ℂ) • (tabiaMatchedAnchorColumns*tabiaMatchedAnchorColumnsᴴ) := by
    simpa only [tabiaIntegerTestComplex,Int.coe_castRingHom] using tabia_first_test_entry_assembly
  have hThirdInt : (2 : ℤ) • tabiaMatchedAssemblyMatrix 2 =
      tabiaRelabelMatchedInput
        (tabiaMatchedAssemblyMatrix 1 - (837265057 : ℤ) • tabiaMatchedDefectNumerator) := by
    simpa only [tabiaRelabelMatchedInput] using tabia_third_test_integer_entry_assembly
  exact tabia_fixed_candidate_of_integer_test_positivity hPSD hFirst tabia_second_test_matches_physical
    (tabia_third_test_physical_of_integer_identity hThirdInt tabia_second_test_matches_physical
      tabia_product_scale_defect_entry) hKernel

end WernerNPT.Tabia
