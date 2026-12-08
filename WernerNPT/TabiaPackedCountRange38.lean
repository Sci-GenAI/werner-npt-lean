import WernerNPT.TabiaPackedCountAtom380
import WernerNPT.TabiaPackedCountAtom381
import WernerNPT.TabiaPackedCountAtom382
import WernerNPT.TabiaPackedCountAtom383
import WernerNPT.TabiaPackedCountAtom384
import WernerNPT.TabiaPackedCountAtom385
import WernerNPT.TabiaPackedCountAtom386
import WernerNPT.TabiaPackedCountAtom387
import WernerNPT.TabiaPackedCountAtom388
import WernerNPT.TabiaPackedCountAtom389
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

def tabiaPackedCountRange38 (i : Fin 10) : TabiaPackedSingletonDiagram :=
  ![tabiaPackedCountAtom380, tabiaPackedCountAtom381, tabiaPackedCountAtom382, tabiaPackedCountAtom383, tabiaPackedCountAtom384, tabiaPackedCountAtom385, tabiaPackedCountAtom386, tabiaPackedCountAtom387, tabiaPackedCountAtom388, tabiaPackedCountAtom389] i

theorem tabiaPackedCountRange38_spec (i : Fin 10) :
    tabiaPackedCountRange38 i = tabiaPackSingletonDiagram ⟨i.val+380,by omega⟩ := by
  fin_cases i
  · exact tabia_packed_count_atom_380_spec
  · exact tabia_packed_count_atom_381_spec
  · exact tabia_packed_count_atom_382_spec
  · exact tabia_packed_count_atom_383_spec
  · exact tabia_packed_count_atom_384_spec
  · exact tabia_packed_count_atom_385_spec
  · exact tabia_packed_count_atom_386_spec
  · exact tabia_packed_count_atom_387_spec
  · exact tabia_packed_count_atom_388_spec
  · exact tabia_packed_count_atom_389_spec

end WernerNPT.Tabia
