import WernerNPT.TabiaReplayCase1Matrices
import WernerNPT.TabiaBalancedMiddleData1Batch17

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows1Batch17

def tabiaReplayCase1Middle17 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_1_batch_17 :
    tabiaCongruenceRowsCheck tabiaReplayCase1Change tabiaReplayCase1Rounded
      (tabiaBalancedBatchRow 17) tabiaReplayCase1Middle17 = true := by
  native_decide

end WernerNPT.Tabia
