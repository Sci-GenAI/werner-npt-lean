import WernerNPT.TabiaAnchorNativeComplete
import WernerNPT.TabiaNineAnchorPhysicalTransfer

open Matrix

namespace WernerNPT.Tabia

/-- The verified two-column replay fixes the full physical kernel. -/
theorem tabia_physical_kernel_verified :
    tabiaMatchedDefect*(tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id)=0 :=
  tabia_physical_kernel_of_core_annihilation tabia_core_anchor_equation_native

end WernerNPT.Tabia
