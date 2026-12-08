import WernerNPT.TabiaBalancedReplayBatches
import WernerNPT.TabiaCachedRowMatrix
import WernerNPT.TabiaBalancedReplayData2
import WernerNPT.TabiaTriangularCertificate

namespace WernerNPT.Tabia

@[noinline] private def roundedRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 16 tabiaReplayRoundedRows2
@[noinline] private def changeRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 16 tabiaReplayChangeRows2

def tabiaReplayCase2Rounded := tabiaMatrixOfIntegerRows 1432 1432 roundedRows
def tabiaReplayCase2Change := tabiaMatrixOfIntegerRows 1432 1432 changeRows

end WernerNPT.Tabia
