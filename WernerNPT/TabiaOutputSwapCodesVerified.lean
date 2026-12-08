import WernerNPT.TabiaOutputSwapCounts

namespace WernerNPT.Tabia

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Every diagram's output-swap lookup has the correct ordered edge counts. -/
theorem tabia_output_swap_counts_verified :
    ∀ d : TabiaDiagram, tabiaOutputSwapCountsCheck d = true := by
  decide +kernel

end WernerNPT.Tabia
