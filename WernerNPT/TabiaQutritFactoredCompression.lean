import WernerNPT.TabiaFactoredCompression
import WernerNPT.TabiaQutritMatrix

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- Exact bilinear contraction for one qutrit pairing diagram.
Each side can use a sparse coefficient vector supported in the
balanced occupation sector. -/
theorem tabia_core_diagram_bilinear (d : TabiaDiagram) (u v : TabiaCoreBasis → ℤ) :
    diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation u v =
      diagramColoringMoment tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation u v :=
  diagram_occupation_bilinear_eq_moment tabiaInputTransposeSites
    (tabiaDiagramPermutation d) tabiaSiteGroup tabiaCoreOccupation u v

end WernerNPT.Tabia
