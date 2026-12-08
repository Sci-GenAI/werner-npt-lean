import WernerNPT.TabiaAssemblyCoefficients

namespace WernerNPT.Tabia

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
/-- The two reindexings carry the same cross coefficient on all
398 diagrams of the actual defect. -/
theorem tabia_cross_adjoint_swap_coefficients :
    ∀ d : TabiaDiagram, tabiaCrossNumerator (tabiaAssemblyAdjoint d) =
      tabiaCrossNumerator (tabiaAssemblyOutputSwap d) := by
  decide +kernel

end WernerNPT.Tabia
