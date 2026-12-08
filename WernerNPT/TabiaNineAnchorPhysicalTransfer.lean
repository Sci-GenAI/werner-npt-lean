import WernerNPT.TabiaCoreIntegralAnchorImage
import WernerNPT.TabiaMatchedKernelColumns

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxRecDepth 5000
set_option maxHeartbeats 420000

private def coreSwap : Equiv.Perm TabiaCoreBasis where
  toFun := tabiaCoreOutputSwap
  invFun := tabiaCoreOutputSwap
  left_inv _ := rfl
  right_inv _ := rfl

private theorem matched_integer_image
    (hCore : ∀ c : Fin 2,
      (tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c=0)
    (o : TabiaOutputColors) :
    tabiaMatchedDefectNumerator *ᵥ (tabiaIntegralAnchorColumn o ∘ Prod.snd)=0 := by
  have hSwap (r t : TabiaCoreBasis) :
      tabiaCoreCrossNumerator t r=tabiaCoreCrossNumerator (coreSwap r) (coreSwap t) :=
    tabia_cross_transpose_is_output_swap tabia_cross_adjoint_swap_coefficients r t
  have hColumn : tabiaIntegralAnchorColumn o ∘ coreSwap.symm=tabiaIntegralAnchorColumn o.swap := by
    funext r
    exact tabia_integral_anchor_output_swap r o
  have hMat : tabiaMatchedDefectNumerator =
      tabiaFlagCoreMatrix tabiaCoreDefectNumerator tabiaCoreCrossNumerator coreSwap := rfl
  rw [hMat]
  exact tabia_flag_core_mulVec_zero tabiaCoreDefectNumerator tabiaCoreCrossNumerator coreSwap
    (tabiaIntegralAnchorColumn o) (tabiaIntegralAnchorColumn o.swap) hSwap
    (tabia_core_anchor_all_integral_zero hCore o)
    (tabia_core_anchor_all_integral_zero hCore o.swap) hColumn

/-- The two balanced integer equations give the full physical
matched kernel equation required by the fixed-state certificate. -/
theorem tabia_physical_kernel_of_core_annihilation
    (hCore : ∀ c : Fin 2,
      (tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c=0) :
    tabiaMatchedDefect*(tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id)=0 := by
  apply Matrix.ext
  intro r o
  let v := tabiaIntegralAnchorColumn o ∘ (Prod.snd : TabiaMatchedBasis → TabiaCoreBasis)
  let N := tabiaMatchedDefectNumerator.map (Int.castRingHom ℂ)
  let f := Int.castRingHom ℂ
  let U := tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id
  let u (p : TabiaMatchedBasis) := U p o
  have hInt : tabiaMatchedDefectNumerator *ᵥ v=0 := matched_integer_image hCore o
  have hCast : N *ᵥ (f ∘ v)=0 := by
    funext p
    change (tabiaMatchedDefectNumerator.map f *ᵥ (f ∘ v)) p=0
    rw [← RingHom.map_mulVec,hInt,Pi.zero_apply,map_zero]
  have hColumn : f ∘ v=(831600 : ℂ) • u := by
    funext p
    exact tabia_integral_anchor_eq_physical p.1 p.2 o
  rw [hColumn,Matrix.mulVec_smul] at hCast
  have hUnscaled : N *ᵥ u=0 :=
    (smul_eq_zero.mp hCast).resolve_left (by norm_num)
  have hPhysical : tabiaMatchedDefect *ᵥ u=0 := by
    change (((tabiaDiagramDenominator : ℝ)⁻¹ • N) *ᵥ u)=0
    rw [Matrix.smul_mulVec,hUnscaled,smul_zero]
  exact congrFun hPhysical r

end WernerNPT.Tabia
