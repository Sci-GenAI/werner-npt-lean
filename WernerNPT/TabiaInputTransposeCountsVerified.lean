import WernerNPT.TabiaCertificateDiagramTransforms

namespace WernerNPT.Tabia

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
/-- Kernel-checked equality of all 398 oriented edge multisets. -/
theorem tabia_input_transpose_counts_verified : ∀ d : TabiaDiagram, tabiaInputTransposeCountsCheck d = true := by
  decide +kernel

end WernerNPT.Tabia
