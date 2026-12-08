import WernerNPT.TabiaAnchorRowTable
import WernerNPT.TabiaQutritDiagrams

namespace WernerNPT.Tabia

/-- Read one diagram entry from the sparse physical anchor table. -/
def tabiaAnchorTableEntry (c : Fin 2) (i : Fin 716) (d : TabiaDiagram) : ℤ :=
  ((tabiaAnchorRowEntries c i).map fun p => if p.1=d.val then p.2 else 0).sum

end WernerNPT.Tabia
