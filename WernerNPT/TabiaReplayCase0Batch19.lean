import WernerNPT.TabiaReplayCase0Matrices
import WernerNPT.TabiaBalancedMiddleData0Batch19

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows0Batch19

def tabiaReplayCase0Middle19 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_0_batch_19 :
    tabiaCongruenceRowsCheck tabiaReplayCase0Change tabiaReplayCase0Rounded
      (tabiaBalancedBatchRow 19) tabiaReplayCase0Middle19 = true := by
  native_decide

end WernerNPT.Tabia
