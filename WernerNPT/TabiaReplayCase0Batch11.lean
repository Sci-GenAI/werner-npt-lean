import WernerNPT.TabiaReplayCase0Matrices
import WernerNPT.TabiaBalancedMiddleData0Batch11

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows0Batch11

def tabiaReplayCase0Middle11 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_0_batch_11 :
    tabiaCongruenceRowsCheck tabiaReplayCase0Change tabiaReplayCase0Rounded
      (tabiaBalancedBatchRow 11) tabiaReplayCase0Middle11 = true := by
  native_decide

end WernerNPT.Tabia
