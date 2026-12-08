import WernerNPT.TabiaQutritFactoredCompression
import WernerNPT.TabiaSparseOccupationMoment

namespace WernerNPT.Tabia

/-- A sparse test column on the concrete qutrit occupation basis
contracts with the physical pairing matrix by crossing, left, and
right histogram sums. -/
theorem tabia_sparse_physical_contraction (d : TabiaDiagram)
    (u v : List (TabiaCoreBasis × ℤ)) :
    diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn u) (occupationSparseColumn v) =
      diagramFactorizedMoment tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup (occupationSparseMoment tabiaCoreOccupation u)
        (occupationSparseMoment tabiaCoreOccupation v) :=
  diagram_sparse_contraction_eq tabiaInputTransposeSites (tabiaDiagramPermutation d)
    tabiaSiteGroup tabiaCoreOccupation u v

end WernerNPT.Tabia
