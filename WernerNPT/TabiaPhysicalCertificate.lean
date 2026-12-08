import WernerNPT.TabiaPhysicalCompletion
import WernerNPT.TabiaPhysicalSeedOutput

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

/-- The local Choi blocks used by the physical three-dimensional certificate. -/
noncomputable def tabiaFlaggedAlice :
    Matrix (TabiaFlaggedInput × Fin 3) (TabiaFlaggedInput × Fin 3) ℂ :=
  tabiaFlaggedLocalChoi (tabiaAliceOccupationChoi (11235000/754973))
    (tabiaBobOccupationChoi (-1080/1109))

noncomputable def tabiaFlaggedBob :
    Matrix (TabiaFlaggedInput × Fin 3) (TabiaFlaggedInput × Fin 3) ℂ :=
  tabiaFlaggedLocalChoi (tabiaBobOccupationChoi (-1080/1109))
    (tabiaAliceOccupationChoi (11235000/754973))

noncomputable def tabiaFlaggedProductMatrix : Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ :=
  faisalProductChoi tabiaFlaggedAlice tabiaFlaggedBob

noncomputable def tabiaMatchedDefect :
    Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ :=
  (tabiaDiagramDenominator : ℝ)⁻¹ • tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ))

noncomputable def tabiaPhysicalKernelColumns : Matrix TabiaFlaggedIndex FixedWernerPair ℂ :=
  faisalColumns (star tabiaKernelAnchor)

/-- With the actual flagged product and normalized defect, the three
matched tests, kernel equation, and physical output identify the
all-copy certificate for the fixed Werner state. -/
theorem fixed_candidate_of_tabia_matched_physical_tests
    (hFirst : (tabiaMatchedDefect+tabiaMatchedAnchorColumns*tabiaMatchedAnchorColumnsᴴ).PosSemidef)
    (hSecond :
      let J := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex
      (J+J-tabiaMatchedDefect).PosSemidef)
    (hThird :
      let Q := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex-
        tabiaMatchedDefect
      (Matrix.of fun r t : TabiaMatchedBasis =>
        let p := tabiaInputTransposePair r.2 t.2
        Q (t.1,p.1) (r.1,p.2)).PosSemidef)
    (hKernel : tabiaMatchedDefect*(tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id)=0)
    (hOutput :
      faisalCompression tabiaFlaggedProductMatrix tabiaPhysicalKernelColumns tabiaPhysicalKernelColumns =
        (2*tabiaSeedOutputTrace) •
          (qutritWernerState tabiaQutritSeedParameter).map Complex.ofReal) :
    AllCopyFixedCandidate := by
  classical
  let J := tabiaFlaggedProductMatrix
  let Q := tabiaPhysicalComparison J tabiaMatchedDefect
  let V := tabiaCompletionColumns
  let D := J-Q
  have hCross : ∀ r t, ¬(tabiaPhysicallyMatched r ↔ tabiaPhysicallyMatched t) → J r t=0 :=
    tabia_flagged_product_separates _ _
  obtain ⟨hp,hAlice,hBob⟩ := tabia_fixed_flagged_local_floors
  have hAlice' : (tabiaFlaggedAlice-(29/1109 : ℝ) • 1).PosSemidef := hAlice
  have hBob' : (tabiaFlaggedBob-(29/1109 : ℝ) • 1).PosSemidef := hBob
  have hFloor : ((29/1109 : ℝ) • (1 : Matrix (TabiaFlaggedInput × Fin 3)
      (TabiaFlaggedInput × Fin 3) ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hp.le
  have hB : tabiaFlaggedBob.PosSemidef := by
    simpa only [sub_add_cancel] using hBob'.add hFloor
  have hAO : (tabiaAliceOccupationChoi (11235000/754973)).PosSemidef := by
    have hA : tabiaFlaggedAlice.PosSemidef := by
      simpa only [sub_add_cancel] using hAlice'.add hFloor
    exact hA.submatrix (fun p : TabiaOccupation12 × Fin 3 => ((false,p.1),p.2))
  have hBO : (tabiaBobOccupationChoi (-1080/1109)).PosSemidef :=
    hB.submatrix (fun p : TabiaOccupation12 × Fin 3 => ((false,p.1),p.2))
  have hJ : J.PosSemidef := tabia_physical_flagged_product_psd _ _ hAO hBO
  have hU (r : TabiaFlaggedIndex) (t : FixedWernerPair) (hr : ¬tabiaPhysicallyMatched r) :
      tabiaPhysicalKernelColumns r t=0 :=
    tabia_occupation_anchor_columns_supported (fun a => (tabiaAnchorWeight a)⁻¹) r t hr
  have hV (r : TabiaFlaggedIndex) (t : FixedWernerPair) (hr : ¬tabiaPhysicallyMatched r) :
      V r t=0 := tabia_occupation_anchor_columns_supported tabiaAnchorWeight r t hr
  have hKernel' : D*tabiaPhysicalKernelColumns=0 :=
    tabia_physical_kernel_from_matched J tabiaMatchedDefect tabiaPhysicalKernelColumns hCross hU hKernel
  have hFirst' : (D+V*Vᴴ).PosSemidef := by
    apply tabia_physical_completion_psd J tabiaMatchedDefect V hJ hCross hV
    rwa [tabia_completion_columns_on_physical_matched]
  have hH : D.IsHermitian := by
    have h := hFirst'.isHermitian.sub (isHermitian_mul_conjTranspose_self V)
    rwa [add_sub_cancel_right] at h
  have hSecond' : (J+Q).PosSemidef :=
    tabia_physical_comparison_plus_psd _ _ tabiaMatchedDefect hJ hSecond
  have hThird' : (faisalChoiInputTranspose Q).PosSemidef :=
    tabia_lift_matched_input_transpose_psd _ hThird
  refine fixed_candidate_of_tabia_paired_anchor_tests tabiaFlaggedAlice tabiaFlaggedBob D
    tabiaKernelAnchor V (29/1109) 182 (2*tabiaSeedOutputTrace) hp hAlice' hB
    (by norm_num) (mul_pos (by norm_num) tabia_seed_moment_matrix.1) hH hKernel'
    tabia_concrete_anchor_pairing hFirst' ?_ ?_ hOutput
  · change (J+J-(J-Q)).PosSemidef
    have hEq : J+J-(J-Q)=J+Q := by abel
    rwa [hEq]
  · change (faisalChoiInputTranspose (J-(J-Q))).PosSemidef
    rwa [sub_sub_cancel]

/-- The verified Choi output leaves only the three PSD tests and the
matched anchor annihilation equation for the fixed state. -/
theorem fixed_candidate_of_tabia_matched_tests
    (hFirst : (tabiaMatchedDefect+tabiaMatchedAnchorColumns*tabiaMatchedAnchorColumnsᴴ).PosSemidef)
    (hSecond :
      let J := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex
      (J+J-tabiaMatchedDefect).PosSemidef)
    (hThird :
      let Q := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex-
        tabiaMatchedDefect
      (Matrix.of fun r t : TabiaMatchedBasis =>
        let p := tabiaInputTransposePair r.2 t.2
        Q (t.1,p.1) (r.1,p.2)).PosSemidef)
    (hKernel : tabiaMatchedDefect*(tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id)=0)
    : AllCopyFixedCandidate :=
  fixed_candidate_of_tabia_matched_physical_tests hFirst hSecond hThird hKernel
    tabia_physical_seed_output.2


end WernerNPT.Tabia
