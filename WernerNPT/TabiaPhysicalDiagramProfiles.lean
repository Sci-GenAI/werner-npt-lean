import WernerNPT.TabiaPhysicalWordCoordinates

open scoped BigOperators

namespace WernerNPT.Tabia

private theorem tabia_occupation_compression_color_sum
    {ι χ G m : Type*} [Fintype ι] [Fintype χ] [Fintype G]
    [DecidableEq ι] [DecidableEq χ] [DecidableEq G]
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G)
    (index : m → G → χ → ℕ) (i j : m) :
    diagramOccupationCompression S π label index i j =
      ∑ c : ι → χ,
        let p := diagramSwapSites S (c,c ∘ π)
        if groupedWordOccupation label p.1=index i ∧ groupedWordOccupation label p.2=index j
        then 1 else 0 :=
  diagram_occupation_matrix_entry S π (groupedWordOccupation label) (index i) (index j)

/-- Count each physical coloring in the occupation entry reached after
the input transpose. -/
theorem tabia_core_diagram_grade_sum (d : TabiaDiagram) (r t : TabiaCoreBasis) :
    tabiaCoreDiagram d r t =
      ∑ c : TabiaSite → Fin 3,
        let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation d)
        if tabiaPhysicalGrade (tabiaWordCoordinates p.1)=r ∧
          tabiaPhysicalGrade (tabiaWordCoordinates p.2)=t then 1 else 0 := by
  classical
  change diagramOccupationCompression tabiaInputTransposeSites (tabiaDiagramPermutation d)
    tabiaSiteGroup tabiaCoreOccupation r t = _
  rw [tabia_occupation_compression_color_sum]
  apply Finset.sum_congr rfl
  intro c _
  let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation d)
  change (if groupedWordOccupation tabiaSiteGroup p.1=tabiaCoreOccupation r ∧
    groupedWordOccupation tabiaSiteGroup p.2=tabiaCoreOccupation t then 1 else 0) =
    (if tabiaPhysicalGrade (tabiaWordCoordinates p.1)=r ∧
      tabiaPhysicalGrade (tabiaWordCoordinates p.2)=t then 1 else 0)
  rw [tabia_grouped_word_eq_physical_grade p.1,tabia_grouped_word_eq_physical_grade p.2]
  simp only [tabia_core_occupation_injective.eq_iff]

end WernerNPT.Tabia
