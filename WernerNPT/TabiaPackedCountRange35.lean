import WernerNPT.TabiaPackedCountAtom350
import WernerNPT.TabiaPackedCountAtom351
import WernerNPT.TabiaPackedCountAtom352
import WernerNPT.TabiaPackedCountAtom353
import WernerNPT.TabiaPackedCountAtom354
import WernerNPT.TabiaPackedCountAtom355
import WernerNPT.TabiaPackedCountAtom356
import WernerNPT.TabiaPackedCountAtom357
import WernerNPT.TabiaPackedCountAtom358
import WernerNPT.TabiaPackedCountAtom359
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

def tabiaPackedCountRange35 (i : Fin 10) : TabiaPackedSingletonDiagram :=
  ![tabiaPackedCountAtom350, tabiaPackedCountAtom351, tabiaPackedCountAtom352, tabiaPackedCountAtom353, tabiaPackedCountAtom354, tabiaPackedCountAtom355, tabiaPackedCountAtom356, tabiaPackedCountAtom357, tabiaPackedCountAtom358, tabiaPackedCountAtom359] i

theorem tabiaPackedCountRange35_spec (i : Fin 10) :
    tabiaPackedCountRange35 i = tabiaPackSingletonDiagram ⟨i.val+350,by omega⟩ := by
  fin_cases i
  · exact tabia_packed_count_atom_350_spec
  · exact tabia_packed_count_atom_351_spec
  · exact tabia_packed_count_atom_352_spec
  · exact tabia_packed_count_atom_353_spec
  · exact tabia_packed_count_atom_354_spec
  · exact tabia_packed_count_atom_355_spec
  · exact tabia_packed_count_atom_356_spec
  · exact tabia_packed_count_atom_357_spec
  · exact tabia_packed_count_atom_358_spec
  · exact tabia_packed_count_atom_359_spec

end WernerNPT.Tabia
