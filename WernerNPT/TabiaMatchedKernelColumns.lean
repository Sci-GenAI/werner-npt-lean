import WernerNPT.TabiaScaledKernelAnchor
import WernerNPT.TabiaCrossOutputSwap
import WernerNPT.TabiaFlagCoreKernel

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private def coreSwap : Equiv.Perm TabiaCoreBasis where
  toFun := tabiaCoreOutputSwap
  invFun := tabiaCoreOutputSwap
  left_inv _ := rfl
  right_inv _ := rfl

private def flipAnchorColor (c : Fin 2) : Fin 2 := if c=0 then 1 else 0

private theorem scaled_anchor_swap (c : Fin 2) (r : TabiaCoreBasis) :
    tabiaScaledKernelAnchorEntry c (tabiaCoreOutputSwap r) =
      tabiaScaledKernelAnchorEntry (flipAnchorColor c) r := by
  rcases r with ⟨⟨a,b⟩,x,y⟩
  fin_cases c <;>
    simp [tabiaScaledKernelAnchorEntry,tabiaCoreOutputSwap,flipAnchorColor,tabiaBalancedAnchorOutput,
      Prod.mk.injEq,and_comm]

/-- The two balanced anchor-column equations on the first core
extend to both matched flags of the actual integer defect. -/
theorem tabia_matched_kernel_columns_of_core
    (hCoeff : ∀ d : TabiaDiagram, tabiaCrossNumerator (tabiaAssemblyAdjoint d) =
      tabiaCrossNumerator (tabiaAssemblyOutputSwap d))
    (hCore : ∀ c : Fin 2,
      (tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c=0)
    (c : Fin 2) :
    tabiaMatchedDefectNumerator *ᵥ (tabiaScaledKernelAnchorEntry c ∘ Prod.snd)=0 := by
  have hB (r t : TabiaCoreBasis) :
      tabiaCoreCrossNumerator t r=tabiaCoreCrossNumerator (coreSwap r) (coreSwap t) :=
    tabia_cross_transpose_is_output_swap hCoeff r t
  have hFlip : tabiaScaledKernelAnchorEntry c ∘ coreSwap.symm =
      tabiaScaledKernelAnchorEntry (flipAnchorColor c) := by
    funext r
    exact scaled_anchor_swap c r
  have hDef : tabiaMatchedDefectNumerator =
      tabiaFlagCoreMatrix tabiaCoreDefectNumerator tabiaCoreCrossNumerator coreSwap := rfl
  rw [hDef]
  exact tabia_flag_core_mulVec_zero tabiaCoreDefectNumerator tabiaCoreCrossNumerator coreSwap
    (tabiaScaledKernelAnchorEntry c) (tabiaScaledKernelAnchorEntry (flipAnchorColor c))
    hB (hCore c) (hCore (flipAnchorColor c)) hFlip

end WernerNPT.Tabia

namespace WernerNPT.Tabia

/-- The tabulated cross coefficients implement the second flag
of the balanced physical kernel, once both core columns vanish. -/
theorem tabia_matched_kernel_columns_of_verified_core
    (hCore : ∀ c : Fin 2,
      (tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c=0)
    (c : Fin 2) : tabiaMatchedDefectNumerator *ᵥ (tabiaScaledKernelAnchorEntry c ∘ Prod.snd)=0 :=
  tabia_matched_kernel_columns_of_core tabia_cross_adjoint_swap_coefficients hCore c

end WernerNPT.Tabia
