import WernerNPT.TabiaBalancedReplayBatches
import WernerNPT.TabiaCachedRowMatrix
import WernerNPT.TabiaBalancedReplayData1
import WernerNPT.TabiaTriangularCertificate

namespace WernerNPT.Tabia

@[noinline] private def roundedRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 16 tabiaReplayRoundedRows1
@[noinline] private def changeRows : Array (Array ℤ) :=
  tabiaDecodeIntegerRows 1432 16 tabiaReplayChangeRows1

def tabiaReplayCase1Rounded := tabiaMatrixOfIntegerRows 1432 1432 roundedRows
def tabiaReplayCase1Change := tabiaMatrixOfIntegerRows 1432 1432 changeRows

end WernerNPT.Tabia
