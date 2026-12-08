import WernerNPT.TabiaMaskedHistogramTables
import WernerNPT.TabiaQutritSparseContraction

open scoped BigOperators

namespace WernerNPT.Tabia

abbrev TabiaHistograms (d : TabiaDiagram) (phase : Fin 3) :=
  DiagramPartHistograms (χ := Fin 3) tabiaInputTransposeSites
    (tabiaDiagramPermutation d) tabiaSiteGroup phase

abbrev TabiaProfile := Fin 4 → Fin 3 → ℕ

def tabiaPartProfile (d : TabiaDiagram) (phase : Fin 3) (h : TabiaHistograms d phase)
    (side : Bool) : TabiaProfile :=
  diagramPartOccupation tabiaInputTransposeSites (tabiaDiagramPermutation d)
    tabiaSiteGroup phase h side

def tabiaPartMass (d : TabiaDiagram) (phase : Fin 3) (h : TabiaHistograms d phase) : ℤ :=
  ∏ z : {z : TabiaEdge // diagramEdgePart z=phase},
    (histogramMass tabiaInputTransposeSites (tabiaDiagramPermutation d)
      tabiaSiteGroup z.val (h z) : ℤ)

def tabiaMomentAt (d : TabiaDiagram) (phase : Fin 3) (side : Bool)
    (cross : TabiaProfile) (test : TabiaProfile → ℤ) : ℤ :=
  ((tabiaPartHistogramList d phase).map fun h =>
    tabiaPartMass d phase h * test (cross+tabiaPartProfile d phase h side)).sum

/-- Direct executable evaluation of a physical compressed pairing.
The left and right histogram moments are independent for every
fixed crossing table. -/
def tabiaEvaluateContraction (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) : ℤ :=
  ((tabiaPartHistogramList d 0).map fun x =>
    tabiaPartMass d 0 x *
      tabiaMomentAt d 1 false (tabiaPartProfile d 0 x false)
        (occupationSparseMoment tabiaCoreOccupation u) *
      tabiaMomentAt d 2 true (tabiaPartProfile d 0 x true)
        (occupationSparseMoment tabiaCoreOccupation v)).sum

/-- Each evaluation of the Lean contraction program computes the
actual bilinear form of the physical diagram. -/
theorem tabia_evaluate_contraction_eq_physical (d : TabiaDiagram)
    (u v : List (TabiaCoreBasis × ℤ)) :
    tabiaEvaluateContraction d u v =
      diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn u) (occupationSparseColumn v) := by
  rw [tabia_sparse_physical_contraction]
  unfold tabiaEvaluateContraction tabiaMomentAt diagramFactorizedMoment
  simp_rw [tabia_part_histogram_list_sum,tabiaPartMass,tabiaPartProfile]

end WernerNPT.Tabia
