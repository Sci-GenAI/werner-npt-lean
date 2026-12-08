import WernerNPT.TabiaPackedCountAtom320
import WernerNPT.TabiaPackedCountAtom321
import WernerNPT.TabiaPackedCountAtom322
import WernerNPT.TabiaPackedCountAtom323
import WernerNPT.TabiaPackedCountAtom324
import WernerNPT.TabiaPackedCountAtom325
import WernerNPT.TabiaPackedCountAtom326
import WernerNPT.TabiaPackedCountAtom327
import WernerNPT.TabiaPackedCountAtom328
import WernerNPT.TabiaPackedCountAtom329
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

def tabiaPackedCountRange32 (i : Fin 10) : TabiaPackedSingletonDiagram :=
  ![tabiaPackedCountAtom320, tabiaPackedCountAtom321, tabiaPackedCountAtom322, tabiaPackedCountAtom323, tabiaPackedCountAtom324, tabiaPackedCountAtom325, tabiaPackedCountAtom326, tabiaPackedCountAtom327, tabiaPackedCountAtom328, tabiaPackedCountAtom329] i

theorem tabiaPackedCountRange32_spec (i : Fin 10) :
    tabiaPackedCountRange32 i = tabiaPackSingletonDiagram ⟨i.val+320,by omega⟩ := by
  fin_cases i
  · exact tabia_packed_count_atom_320_spec
  · exact tabia_packed_count_atom_321_spec
  · exact tabia_packed_count_atom_322_spec
  · exact tabia_packed_count_atom_323_spec
  · exact tabia_packed_count_atom_324_spec
  · exact tabia_packed_count_atom_325_spec
  · exact tabia_packed_count_atom_326_spec
  · exact tabia_packed_count_atom_327_spec
  · exact tabia_packed_count_atom_328_spec
  · exact tabia_packed_count_atom_329_spec

end WernerNPT.Tabia
