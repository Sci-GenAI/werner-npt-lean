import WernerNPT.TabiaPhysicalCertificate
import WernerNPT.TabiaPhysicalWeightPSD
import WernerNPT.TabiaProductScaleArithmetic

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

noncomputable local instance instDecidableEqFixedArithmetic : DecidableEq TabiaMatchedBasis :=
  Classical.decEq _

private theorem psd_of_rescale {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (s : ℝ) (hs : 0<s)
    (h : A=(s : ℂ) • B) (hA : A.PosSemidef) : B.PosSemidef := by
  have hScalar : (s : ℂ) • B = s • B := by
    apply Matrix.ext
    intro r t
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [h,hScalar] at hA
  have hB := hA.smul (inv_nonneg.mpr hs.le)
  rwa [← mul_smul,inv_mul_cancel₀ hs.ne',one_smul] at hB

private theorem completion_rescale {m : Type*} (J P : Matrix m m ℂ) (s : ℝ)
    (hs : s ≠ 0) :
    J+(s : ℂ) • P=(s : ℂ) • (s⁻¹ • J+P) := by
  have hJ : (s : ℂ) • (s⁻¹ • J) = J := by
    apply Matrix.ext
    intro r t
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,
      mul_inv_cancel₀ hs,Complex.ofReal_one,one_mul]
  rw [smul_add,hJ]

/-- Entrywise relabeling of the input-transposed matched matrix. -/
def tabiaRelabelMatchedInput {R : Type*} (M : Matrix TabiaMatchedBasis TabiaMatchedBasis R) :
    Matrix TabiaMatchedBasis TabiaMatchedBasis R :=
  Matrix.of fun r t =>
    let p := tabiaInputTransposePair r.2 t.2
    M (t.1,p.1) (r.1,p.2)

private theorem relabel_index_cast_smul_sub {m : Type*} (r t : m → m → m)
    (A D H : Matrix m m ℤ) (a b : ℤ)
    (h : a • A = Matrix.of (fun i j => (H-b • D) (r i j) (t i j))) :
    (a : ℂ) • A.map (Int.castRingHom ℂ) =
      Matrix.of (fun i j =>
        (H.map (Int.castRingHom ℂ)-(b : ℂ) • D.map (Int.castRingHom ℂ)) (r i j) (t i j)) := by
  apply Matrix.ext
  intro i j
  have e := congrArg (fun M : Matrix m m ℤ => (M i j : ℂ)) h
  simpa only [Matrix.smul_apply,Matrix.of_apply,Matrix.sub_apply,Matrix.map_apply,
    Int.coe_castRingHom,smul_eq_mul,Int.cast_mul,Int.cast_sub] using e

private theorem relabel_smul {R : Type*} [SMul ℂ R]
    (M : Matrix TabiaMatchedBasis TabiaMatchedBasis R) (s : ℂ) :
    tabiaRelabelMatchedInput (s • M)=s • tabiaRelabelMatchedInput M := rfl

private theorem double_smul_cancel {m : Type*} (A B : Matrix m m ℂ)
    (h : (2 : ℂ) • A=(2 : ℂ) • B) : A=B := by
  have h' := congrArg (fun M : Matrix m m ℂ => (2 : ℂ)⁻¹ • M) h
  simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul] using h'

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
/-- The third arithmetic relabeling is the physical input transpose
of (J-D), provided the second test and scaled defect use the same scale. -/
theorem tabia_third_test_physical_of_integer_identity
    (hInteger : (2 : ℤ) • tabiaMatchedAssemblyMatrix 2 =
      tabiaRelabelMatchedInput
        (tabiaMatchedAssemblyMatrix 1 - (837265057 : ℤ) • tabiaMatchedDefectNumerator))
    (hSecond : tabiaIntegerTestComplex 1 =
      (tabiaProductScale : ℂ) •
        (let J := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex
         J+J-tabiaMatchedDefect))
    (hDefect : (837265057 : ℂ) • tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ)) =
      (tabiaProductScale : ℂ) • tabiaMatchedDefect) :
    tabiaIntegerTestComplex 2 =
      (tabiaProductScale : ℂ) •
        tabiaRelabelMatchedInput
          (tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex -
            tabiaMatchedDefect) := by
  let J := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex
  let D := tabiaMatchedDefect
  let r (i j : TabiaMatchedBasis) : TabiaMatchedBasis := (j.1,(tabiaInputTransposePair i.2 j.2).1)
  let t (i j : TabiaMatchedBasis) : TabiaMatchedBasis := (i.1,(tabiaInputTransposePair i.2 j.2).2)
  have hCast := relabel_index_cast_smul_sub r t (tabiaMatchedAssemblyMatrix 2)
    tabiaMatchedDefectNumerator (tabiaMatchedAssemblyMatrix 1) 2 837265057 hInteger
  have h : (2 : ℂ) • tabiaIntegerTestComplex 2 =
      tabiaRelabelMatchedInput
        (tabiaIntegerTestComplex 1 -
         (837265057 : ℂ) • tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ))) := by
    simpa only [Int.cast_ofNat,Int.coe_castRingHom,tabiaIntegerTestComplex,tabiaRelabelMatchedInput,r,t] using hCast
  have hScale :
      (tabiaProductScale : ℂ) • (J+J-D) - (tabiaProductScale : ℂ) • D =
        (2 : ℂ) • ((tabiaProductScale : ℂ) • (J-D)) := by
    simp only [smul_sub, smul_add, two_smul]
    abel
  apply double_smul_cancel
  change (2 : ℂ) • tabiaIntegerTestComplex 2 =
    (2 : ℂ) • ((tabiaProductScale : ℂ) • tabiaRelabelMatchedInput (J-D))
  rw [h,hSecond,hDefect]
  change tabiaRelabelMatchedInput ((tabiaProductScale : ℂ) • (J+J-D) - (tabiaProductScale : ℂ) • D) = _
  rw [hScale,relabel_smul,relabel_smul]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 680000 in
/-- The three normalized arithmetic identities and their positive
scales transfer the integer tests to the fixed-state criterion. -/
theorem tabia_fixed_candidate_of_integer_test_positivity
    (hPSD : ∀ q, (tabiaIntegerTestComplex q).PosSemidef)
    (hFirst : tabiaIntegerTestComplex 0 =
      tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ)) +
      (tabiaDiagramDenominator : ℂ) • (tabiaMatchedAnchorColumns * tabiaMatchedAnchorColumnsᴴ))
    (hSecond : tabiaIntegerTestComplex 1 =
      (tabiaProductScale : ℂ) •
        (let J := tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex
         J+J-tabiaMatchedDefect))
    (hThird : tabiaIntegerTestComplex 2 =
      (tabiaProductScale : ℂ) •
        tabiaRelabelMatchedInput
          (tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex -
            tabiaMatchedDefect))
    (hKernel : tabiaMatchedDefect*(tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id)=0) :
    AllCopyFixedCandidate := by
  have hPosD : (0 : ℝ)<tabiaDiagramDenominator := by norm_num [tabiaDiagramDenominator]
  have hPosJ : (0 : ℝ)<tabiaProductScale := by norm_num [tabiaProductScale,tabiaDiagramDenominator]
  have h1 := hFirst.trans (completion_rescale
    (tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ)))
    (tabiaMatchedAnchorColumns*tabiaMatchedAnchorColumnsᴴ) (tabiaDiagramDenominator : ℝ) hPosD.ne')
  refine fixed_candidate_of_tabia_matched_tests ?_ ?_ ?_ hKernel
  · apply psd_of_rescale (tabiaIntegerTestComplex 0) _ _ hPosD _ (hPSD 0)
    simpa only [Complex.ofReal_natCast,tabiaMatchedDefect] using h1
  · apply psd_of_rescale (tabiaIntegerTestComplex 1) _ _ hPosJ _ (hPSD 1)
    simpa only [Complex.ofReal_natCast] using hSecond
  · apply psd_of_rescale (tabiaIntegerTestComplex 2) _ _ hPosJ _ (hPSD 2)
    simpa only [Complex.ofReal_natCast,tabiaRelabelMatchedInput] using hThird

end WernerNPT.Tabia
