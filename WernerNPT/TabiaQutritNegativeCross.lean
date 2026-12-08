import WernerNPT.TabiaFactoredDiagram
import WernerNPT.TabiaNegativeCross
import WernerNPT.TabiaQutritDiagrams
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

namespace WernerNPT.Tabia

private theorem tabia_site_group_zero_iff (i : TabiaSite) :
    tabiaSiteGroup i=0 ↔ i∈tabiaInputTransposeSites := by
  unfold tabiaSiteGroup tabiaInputTransposeSites
  simp only [Finset.mem_filter,Finset.mem_univ, true_and]
  by_cases h : i.val<12
  · simp [h]
  · by_cases h' : i.val<24 <;> by_cases h'' : i.val=24 <;> simp [h,h',h'']

abbrev TabiaEdge := DiagramEdge (Fin 4)

def tabiaNegativeCrossEdge : TabiaEdge := ((true,0),(false,0))

/-- In the ordered-edge convention the first endpoint of a dual
crossing is on the column side. The row endpoint is second. -/
theorem tabia_negative_cross_is_unique (d : TabiaDiagram) (i : TabiaSite)
    (hi : i∈tabiaInputTransposeSites)
    (hj : (tabiaDiagramPermutation d).symm i∈tabiaInputTransposeSites) :
    diagramEdgeGroups tabiaInputTransposeSites (tabiaDiagramPermutation d)
        (fun p => (p.1,tabiaSiteGroup p.2)) i=tabiaNegativeCrossEdge := by
  simp [diagramEdgeGroups,tabiaNegativeCrossEdge,hi,hj,
    (tabia_site_group_zero_iff _).2 hi,(tabia_site_group_zero_iff _).2 hj]

/-- Every possible edge belongs to exactly one of the four
orientation classes used by the exact count checker. -/
def TabiaAllowedEdge (z : TabiaEdge) : Prop :=
  z=tabiaNegativeCrossEdge ∨
  (z.1.1=false ∧ z.2.1=true ∧ z.1.2≠0 ∧ z.2.2≠0) ∨
  (z.1.1=false ∧ z.2.1=false ∧ z.1.2≠0 ∧ z.2.2=0) ∨
  (z.1.1=true ∧ z.2.1=true ∧ z.1.2=0 ∧ z.2.2≠0)

theorem tabia_diagram_edge_allowed (d : TabiaDiagram) (i : TabiaSite) :
    TabiaAllowedEdge (diagramEdgeGroups tabiaInputTransposeSites (tabiaDiagramPermutation d)
      (fun p => (p.1,tabiaSiteGroup p.2)) i) := by
  have hi := tabia_site_group_zero_iff i
  have hj := tabia_site_group_zero_iff ((tabiaDiagramPermutation d).symm i)
  by_cases h₁ : i∈tabiaInputTransposeSites <;>
    by_cases h₂ : (tabiaDiagramPermutation d).symm i∈tabiaInputTransposeSites
  · exact Or.inl (tabia_negative_cross_is_unique d i h₁ h₂)
  · exact Or.inr (Or.inr (Or.inr (by simp [diagramEdgeGroups,h₁,h₂,hi,hj])))
  · exact Or.inr (Or.inr (Or.inl (by simp [diagramEdgeGroups,h₁,h₂,hi,hj])))
  · exact Or.inr (Or.inl (by simp [diagramEdgeGroups,h₁,h₂,hi,hj]))

/-- Disallowed groups can be deleted from traversals of the
histogram table because they contain no edges. -/
theorem tabia_disallowed_edge_size_zero (d : TabiaDiagram) (z : TabiaEdge)
    (hz : ¬ TabiaAllowedEdge z) :
    diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup z=0 := by
  unfold diagramGroupSize
  haveI : IsEmpty {i : TabiaSite // diagramEdgeGroups tabiaInputTransposeSites
      (tabiaDiagramPermutation d) (fun p => (p.1,tabiaSiteGroup p.2)) i=z} :=
    ⟨fun i => hz (i.property ▸ tabia_diagram_edge_allowed d i.val)⟩
  exact Fintype.card_of_isEmpty

/-- A balanced row has the same charge equation as the histogram
of its crossings. If there is a negative crossing, its table
is determined by the positive crossing counts. -/
theorem tabia_balanced_cross_lookup (d : TabiaDiagram) (positive : Fin 3 → ℕ)
    (negative : DiagramGroupHistogram (χ := Fin 3)
      tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup tabiaNegativeCrossEdge) :
    inferNegativeCross positive ![1,1,0]
      (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaNegativeCrossEdge)=some negative ↔
      ∀ a, positive a=(negative.val a).val+ (![1,1,0] : Fin 3 → ℕ) a :=
  inferNegativeCross_eq_some_iff _ _ _ _

end WernerNPT.Tabia
