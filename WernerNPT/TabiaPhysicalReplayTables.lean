import WernerNPT.TabiaReplayCase0Matrices
import WernerNPT.TabiaReplayCase1Matrices
import WernerNPT.TabiaReplayCase2Matrices

namespace WernerNPT.Tabia

/-- These are the same integer tables consumed by the congruence
replay in each of the three cases. -/
def tabiaReplayRoundedTables : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ :=
  ![tabiaReplayCase0Rounded,tabiaReplayCase1Rounded,tabiaReplayCase2Rounded]

def tabiaReplayChangeTables : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ :=
  ![tabiaReplayCase0Change,tabiaReplayCase1Change,tabiaReplayCase2Change]

end WernerNPT.Tabia
