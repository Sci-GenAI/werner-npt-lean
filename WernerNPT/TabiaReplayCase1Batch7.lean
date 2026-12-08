import WernerNPT.TabiaReplayCase1Matrices
import WernerNPT.TabiaBalancedMiddleData1Batch7

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows1Batch7

def tabiaReplayCase1Middle7 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_1_batch_7 :
    tabiaCongruenceRowsCheck tabiaReplayCase1Change tabiaReplayCase1Rounded
      (tabiaBalancedBatchRow 7) tabiaReplayCase1Middle7 = true := by
  native_decide

end WernerNPT.Tabia
