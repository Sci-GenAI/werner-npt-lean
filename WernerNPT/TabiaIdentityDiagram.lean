import WernerNPT.TabiaConcreteAnchorDiagram
import WernerNPT.TabiaPhysicalDiagramProfiles

open scoped BigOperators

namespace WernerNPT.Tabia

private theorem tabia_identity_swapped_words (c : TabiaSite → Fin 3) :
    diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation 397)=(c,c) := by
  rw [tabia_identity_diagram]
  apply Prod.ext <;> funext i <;> simp [diagramSwapSites,Function.comp_apply]

private theorem tabia_identity_core_diagram_grade_sum (r t : TabiaCoreBasis) :
    tabiaCoreDiagram 397 r t =
      ∑ c : TabiaSite → Fin 3,
        if tabiaPhysicalGrade (tabiaWordCoordinates c)=r ∧
          tabiaPhysicalGrade (tabiaWordCoordinates c)=t then 1 else 0 := by
  rw [tabia_core_diagram_grade_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [tabia_identity_swapped_words]

private theorem tabia_identity_core_diagonal_via_anchor
    (a b : TabiaSymmetricInput) (o : TabiaOutputColors) :
    tabiaCoreDiagram 397 ((a,b),o) ((a,b),o) =
      tabiaCoreDiagram 24 ((b,b),o) ((a,a),o) := by
  rw [tabia_identity_core_diagram_grade_sum,tabia_core_diagram_grade_sum]
  apply Finset.sum_congr rfl
  intro c _
  let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation 24)
  let w := tabiaWordCoordinates c
  have hc := tabia_anchor_color_words c
  have hL : tabiaWordCoordinates p.1=((w.1.2,w.1.2),w.2) := congrArg Prod.fst hc
  have hR : tabiaWordCoordinates p.2=((w.1.1,w.1.1),w.2) := congrArg Prod.snd hc
  change (if tabiaPhysicalGrade w=((a,b),o) ∧ tabiaPhysicalGrade w=((a,b),o)
      then 1 else 0) =
    (if tabiaPhysicalGrade (tabiaWordCoordinates p.1)=((b,b),o) ∧
      tabiaPhysicalGrade (tabiaWordCoordinates p.2)=((a,a),o) then 1 else 0)
  rw [hL,hR]
  apply if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h,_⟩
    have ha : tabiaInputHistogram w.1.1=a := congrArg (fun r : TabiaCoreBasis => r.1.1) h
    have hb : tabiaInputHistogram w.1.2=b := congrArg (fun r : TabiaCoreBasis => r.1.2) h
    have ho : w.2=o := congrArg (fun r : TabiaCoreBasis => r.2) h
    exact ⟨Prod.ext (Prod.ext hb hb) ho,Prod.ext (Prod.ext ha ha) ho⟩
  · rintro ⟨hb,ha⟩
    have ha' : tabiaInputHistogram w.1.1=a := congrArg (fun r : TabiaCoreBasis => r.1.1) ha
    have hb' : tabiaInputHistogram w.1.2=b := congrArg (fun r : TabiaCoreBasis => r.1.1) hb
    have ho : w.2=o := congrArg (fun r : TabiaCoreBasis => r.2) hb
    exact ⟨Prod.ext (Prod.ext ha' hb') ho,Prod.ext (Prod.ext ha' hb') ho⟩

/-- The identity diagram is diagonal in the unnormalized occupation
basis. Its entries are the products of the input occupation norms. -/
theorem tabia_identity_core_diagram_entry (r t : TabiaCoreBasis) :
    tabiaCoreDiagram 397 r t =
      if r=t then tabiaCoreMultiplicity r.1.1*tabiaCoreMultiplicity r.1.2 else 0 := by
  by_cases h : r=t
  · subst t
    rcases r with ⟨⟨a,b⟩,o⟩
    rw [tabia_identity_core_diagonal_via_anchor,tabia_anchor_core_diagram_entry]
    simp only [eq_self,true_and,ite_true,Nat.mul_comm]
  · rw [tabia_identity_core_diagram_grade_sum,ite_eq_right h]
    apply Finset.sum_eq_zero
    intro c _
    apply ite_eq_right
    exact fun H => h (H.1.symm.trans H.2)

end WernerNPT.Tabia
