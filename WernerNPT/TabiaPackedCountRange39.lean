import WernerNPT.TabiaPackedCountAtom390
import WernerNPT.TabiaPackedCountAtom391
import WernerNPT.TabiaPackedCountAtom392
import WernerNPT.TabiaPackedCountAtom393
import WernerNPT.TabiaPackedCountAtom394
import WernerNPT.TabiaPackedCountAtom395
import WernerNPT.TabiaPackedCountAtom396
import WernerNPT.TabiaPackedCountAtom397
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

def tabiaPackedCountRange39 (i : Fin 8) : TabiaPackedSingletonDiagram :=
  ![tabiaPackedCountAtom390, tabiaPackedCountAtom391, tabiaPackedCountAtom392, tabiaPackedCountAtom393, tabiaPackedCountAtom394, tabiaPackedCountAtom395, tabiaPackedCountAtom396, tabiaPackedCountAtom397] i

theorem tabiaPackedCountRange39_spec (i : Fin 8) :
    tabiaPackedCountRange39 i = tabiaPackSingletonDiagram ⟨i.val+390,by omega⟩ := by
  fin_cases i
  · exact tabia_packed_count_atom_390_spec
  · exact tabia_packed_count_atom_391_spec
  · exact tabia_packed_count_atom_392_spec
  · exact tabia_packed_count_atom_393_spec
  · exact tabia_packed_count_atom_394_spec
  · exact tabia_packed_count_atom_395_spec
  · exact tabia_packed_count_atom_396_spec
  · exact tabia_packed_count_atom_397_spec

end WernerNPT.Tabia
