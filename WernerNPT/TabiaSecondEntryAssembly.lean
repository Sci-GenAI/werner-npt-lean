import WernerNPT.TabiaSecondTestEntrySums
import WernerNPT.TabiaPhysicalCertificate
import WernerNPT.TabiaProductScaleArithmetic

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxRecDepth 5000
set_option maxHeartbeats 300000

private noncomputable def weightedEntry (q : TabiaDiagram → ℤ) (r t : TabiaCoreBasis) : ℤ :=
  ∑ d, q d * (tabiaCoreDiagram d r t : ℤ)

private theorem assembly_entry (q : Fin 3) (f g : Bool) (r t : TabiaCoreBasis) :
    tabiaMatchedAssemblyMatrix q (f,r) (g,t) =
      match f,g with
      | false,false => weightedEntry (tabiaAssemblyScaledDiagonal q) r t
      | false,true => weightedEntry (tabiaAssemblyScaledCross q) r t
      | true,false => weightedEntry (tabiaAssemblyScaledCross q) t r
      | true,true => weightedEntry (tabiaAssemblyScaledDiagonal q ∘ tabiaAssemblyOutputSwap) r t := rfl

private theorem defect_entry (f g : Bool) (r t : TabiaCoreBasis) :
    tabiaMatchedDefectNumerator (f,r) (g,t) =
      match f,g with
      | false,false => tabiaCoreDefectNumerator r t
      | false,true => tabiaCoreCrossNumerator r t
      | true,false => tabiaCoreCrossNumerator t r
      | true,true => tabiaCoreDefectNumerator (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) := rfl

private noncomputable def productBlock (f g : Bool) (r t : TabiaCoreBasis) : ℤ :=
  match f,g with
  | false,false => tabiaCoreProductNumerator r t
  | true,true => tabiaCoreProductNumerator (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t)
  | _,_ => 0

private theorem diagonal_entry (r t : TabiaCoreBasis) :
    weightedEntry (tabiaAssemblyScaledDiagonal 1) r t =
      2*tabiaCoreProductNumerator r t - 837265057*tabiaCoreDefectNumerator r t := by
  have hDef : tabiaCoreDefectNumerator =
      Matrix.of (fun i j : TabiaCoreBasis =>
        ∑ d : TabiaDiagram, tabiaDefectNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [hDef,tabiaCoreProductNumerator,Matrix.of_apply,Matrix.of_apply]
  exact tabia_second_diagonal_sum (fun d => (tabiaCoreDiagram d r t : ℤ))

private theorem cross_entry (r t : TabiaCoreBasis) :
    weightedEntry (tabiaAssemblyScaledCross 1) r t = -(837265057*tabiaCoreCrossNumerator r t) := by
  have hCross : tabiaCoreCrossNumerator =
      Matrix.of (fun i j : TabiaCoreBasis =>
        ∑ d : TabiaDiagram, tabiaCrossNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [hCross,Matrix.of_apply,← neg_mul]
  exact tabia_second_cross_sum (fun d => (tabiaCoreDiagram d r t : ℤ))

private theorem swapped_diagonal_entry (r t : TabiaCoreBasis) :
    weightedEntry (tabiaAssemblyScaledDiagonal 1 ∘ tabiaAssemblyOutputSwap) r t =
      2*tabiaCoreProductNumerator (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) -
        837265057*tabiaCoreDefectNumerator (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) :=
  (tabia_weighted_output_swap (tabiaAssemblyScaledDiagonal 1) r t).symm.trans
    (diagonal_entry (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t))

private theorem second_entry (f g : Bool) (r t : TabiaCoreBasis) :
    tabiaMatchedAssemblyMatrix 1 (f,r) (g,t) =
      2*productBlock f g r t - 837265057*tabiaMatchedDefectNumerator (f,r) (g,t) := by
  rw [assembly_entry,defect_entry]
  cases f <;> cases g
  · exact diagonal_entry r t
  · simpa only [productBlock,mul_zero,zero_sub] using cross_entry r t
  · simpa only [productBlock,mul_zero,zero_sub] using cross_entry t r
  · exact swapped_diagonal_entry r t

/-- The integer second test is twice the product numerator minus the
matched defect after bringing both to the same denominator. -/
theorem tabia_second_test_integer_entry_assembly :
    tabiaMatchedAssemblyMatrix 1 =
      (2 : ℤ) • tabiaMatchedProductNumerator -
      (837265057 : ℤ) • tabiaMatchedDefectNumerator := by
  apply Matrix.ext
  rintro ⟨f,r⟩ ⟨g,t⟩
  exact second_entry f g r t

/-- The integer and normalized physical defect use the same scale
after the product denominator is applied. -/
theorem tabia_product_scale_defect_entry :
    (837265057 : ℂ) • tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ)) =
      (tabiaProductScale : ℂ) • tabiaMatchedDefect := by
  let d := (tabiaDiagramDenominator : ℝ)
  have hd : d ≠ 0 := by norm_num [d,tabiaDiagramDenominator]
  have hReal : (tabiaProductScale : ℝ)*d⁻¹=(837265057 : ℝ) := by
    rw [tabiaProductScale,Nat.cast_mul]
    change ((837265057 : ℝ)*d)*d⁻¹=(837265057 : ℝ)
    rw [mul_assoc,mul_inv_cancel₀ hd,mul_one]
  have hScalar : (tabiaProductScale : ℂ) * (↑d⁻¹ : ℂ) = (837265057 : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal hReal
  apply Matrix.ext
  intro r t
  change (837265057 : ℂ) * (tabiaMatchedDefectNumerator r t : ℂ) =
    (tabiaProductScale : ℂ) * (d⁻¹ • (tabiaMatchedDefectNumerator r t : ℂ))
  rw [Complex.real_smul,← mul_assoc,hScalar]

end WernerNPT.Tabia
