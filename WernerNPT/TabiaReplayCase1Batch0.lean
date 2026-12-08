import WernerNPT.TabiaReplayCase1Matrices
import WernerNPT.TabiaBalancedMiddleData1Batch0

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows1Batch0

def tabiaReplayCase1Middle0 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_1_batch_0 :
    tabiaCongruenceRowsCheck tabiaReplayCase1Change tabiaReplayCase1Rounded
      (tabiaBalancedBatchRow 0) tabiaReplayCase1Middle0 = true := by
  native_decide

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_1_triangular :
    tabiaIntegerLowerTriangularCheck tabiaReplayCase1Change = true := by
  native_decide

end WernerNPT.Tabia
