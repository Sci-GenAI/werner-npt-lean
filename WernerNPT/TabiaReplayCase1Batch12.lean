import WernerNPT.TabiaReplayCase1Matrices
import WernerNPT.TabiaBalancedMiddleData1Batch12

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows1Batch12

def tabiaReplayCase1Middle12 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_1_batch_12 :
    tabiaCongruenceRowsCheck tabiaReplayCase1Change tabiaReplayCase1Rounded
      (tabiaBalancedBatchRow 12) tabiaReplayCase1Middle12 = true := by
  native_decide

end WernerNPT.Tabia
