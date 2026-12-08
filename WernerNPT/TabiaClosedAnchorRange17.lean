import WernerNPT.TabiaClosedAnchorRange

namespace WernerNPT.Tabia

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tabia_closed_anchor_range_17 : TabiaClosedAnchorRange 544 32 (by decide) := by
  unfold TabiaClosedAnchorRange
  decide +kernel

end WernerNPT.Tabia
