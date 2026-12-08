import WernerNPT.TabiaReplayCase0Matrices
import WernerNPT.TabiaBalancedMiddleData0Batch7

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows0Batch7

def tabiaReplayCase0Middle7 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_0_batch_7 :
    tabiaCongruenceRowsCheck tabiaReplayCase0Change tabiaReplayCase0Rounded
      (tabiaBalancedBatchRow 7) tabiaReplayCase0Middle7 = true := by
  native_decide

end WernerNPT.Tabia
