import WernerNPT.TabiaPackedPhysicalColumnChecks

namespace WernerNPT.Tabia

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem tabia_packed_physical_column_check_batch_21 :
    tabiaPackedPhysicalColumnBatchCheck 21 = true := by
  native_decide

end WernerNPT.Tabia
