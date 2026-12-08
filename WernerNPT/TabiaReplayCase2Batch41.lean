import WernerNPT.TabiaReplayCase2Matrices
import WernerNPT.TabiaBalancedMiddleData2Batch41

namespace WernerNPT.Tabia

@[noinline] private def middleRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 32 tabiaReplayMiddleRows2Batch41

def tabiaReplayCase2Middle41 := tabiaMatrixOfIntegerRows 32 1432 middleRows

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
theorem tabia_replay_case_2_batch_41 :
    tabiaCongruenceRowsCheck tabiaReplayCase2Change tabiaReplayCase2Rounded
      (tabiaBalancedBatchRow 41) tabiaReplayCase2Middle41 = true := by
  native_decide

end WernerNPT.Tabia
