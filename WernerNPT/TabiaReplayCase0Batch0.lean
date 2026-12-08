import WernerNPT.TabiaReplayCase0Matrices
import WernerNPT.TabiaBalancedMiddleData0Batch0

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows0Batch0

def tabiaReplayCase0Middle0 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_0_batch_0 :
    tabiaCongruenceRowsCheck tabiaReplayCase0Change tabiaReplayCase0Rounded
      (tabiaBalancedBatchRow 0) tabiaReplayCase0Middle0 = true := by
  native_decide

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_0_triangular :
    tabiaIntegerLowerTriangularCheck tabiaReplayCase0Change = true := by
  native_decide

end WernerNPT.Tabia
