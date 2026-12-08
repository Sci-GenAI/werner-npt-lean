import WernerNPT.TabiaOutputSwapCodesVerified
import WernerNPT.TabiaOutputSwapPhysical

namespace WernerNPT.Tabia

/-- The tabulated output swap is the physical exchange of the two
output labels in the core occupation basis. -/
theorem tabia_output_swap_diagram (d : TabiaDiagram) (r t : TabiaCoreBasis) :
    tabiaCoreDiagram (tabiaAssemblyOutputSwap d) r t =
      tabiaCoreDiagram d (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) :=
  tabia_output_swap_diagram_of_check d (tabia_output_swap_counts_verified d) r t

end WernerNPT.Tabia
