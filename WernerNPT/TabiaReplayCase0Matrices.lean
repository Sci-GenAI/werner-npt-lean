import WernerNPT.TabiaBalancedReplayBatches
import WernerNPT.TabiaCachedRowMatrix
import WernerNPT.TabiaBalancedReplayData0
import WernerNPT.TabiaTriangularCertificate

namespace WernerNPT.Tabia

@[noinline] private def roundedRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 16 tabiaReplayRoundedRows0
@[noinline] private def changeRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 16 tabiaReplayChangeRows0

def tabiaReplayCase0Rounded := tabiaMatrixOfIntegerRows 1432 1432 roundedRows
def tabiaReplayCase0Change := tabiaMatrixOfIntegerRows 1432 1432 changeRows

end WernerNPT.Tabia
