import WernerNPT.TabiaPreparedContraction

namespace WernerNPT.Tabia

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def tabiaPackedCountAtom397 : TabiaPackedSingletonDiagram := tabiaPackSingletonDiagram 397

theorem tabia_packed_count_atom_397_spec : tabiaPackedCountAtom397 = tabiaPackSingletonDiagram 397 := rfl

end WernerNPT.Tabia
