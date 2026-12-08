import WernerNPT.TabiaReplayCase2Matrices
import WernerNPT.TabiaBalancedMiddleData2Batch11

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows2Batch11

def tabiaReplayCase2Middle11 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_2_batch_11 :
    tabiaCongruenceRowsCheck tabiaReplayCase2Change tabiaReplayCase2Rounded
      (tabiaBalancedBatchRow 11) tabiaReplayCase2Middle11 = true := by
  native_decide

end WernerNPT.Tabia
