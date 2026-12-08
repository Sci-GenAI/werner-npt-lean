import WernerNPT.TabiaPhysicalIntegerTests
import WernerNPT.TabiaNineAnchorPhysicalTransfer
import WernerNPT.TabiaMatchedDyadicCertificate
import WernerNPT.TabiaSharedPhysicalColumns
import WernerNPT.PhysicalBridge

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- The remaining numerical data are the physical column checks,
an invertible triangular change for each test, the integer row
margins, and the two balanced anchor equations. -/
theorem tabia_fixed_candidate_of_exact_checks
    (T W : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ)
    (hColumns : ∀ k, tabiaCheckSharedPhysicalColumns T k = true)
    (hTriangular : ∀ q, tabiaIntegerLowerTriangularCheck (W q) = true)
    (hMargins : ∀ q i,
      let X := W q*T q*(W q)ᵀ
      2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥
        (∑ t, |W q i t|) * (∑ j, ∑ t, |W q j t|))
    (hAnchor : ∀ c : Fin 2,
      (tabiaCoreDefectNumerator + tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c=0) :
    AllCopyFixedCandidate := by
  apply tabia_fixed_candidate_of_physical_integer_tests _
    (tabia_physical_kernel_of_core_annihilation hAnchor)
  intro q
  apply tabia_matched_test_psd_of_dyadic_certificate q (T q) (W q) (hTriangular q)
  · intro i j
    exact tabia_rounded_physical_error_of_column_check q (T q) j
      (tabia_rounded_columns_of_shared_checks T hColumns q j) i
  · exact hMargins q

/-- Once the all-copy arithmetic conclusion is established, the
same fixed state has both the physical rank-two inequality and a
strictly negative eigenvalue after partial transpose. -/
theorem tabia_fixed_physical_and_npt_of_candidate (h : AllCopyFixedCandidate) :
    AllCopyFixedPhysical ∧
      ∃ eigenvalue : ℝ, eigenvalue < 0 ∧ qutritWernerOmega (0,0) = 1 ∧
        ∀ a, (qutritWernerPartialTranspose (qutritWernerState fixedWernerParameter)).mulVec
          qutritWernerOmega a = eigenvalue*qutritWernerOmega a :=
  ⟨all_copy_fixed_candidate_iff_physical.mp h,fixed_werner_candidate_npt⟩

end WernerNPT.Tabia
