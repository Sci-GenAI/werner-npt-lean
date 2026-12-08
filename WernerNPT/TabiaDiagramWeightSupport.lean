import WernerNPT.TabiaDiagramWeight
import WernerNPT.TabiaDominantWeightRows
import WernerNPT.TabiaPhysicalDiagramProfiles
import WernerNPT.TabiaMatchedAssembly

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem input_sites_eq_group_zero (k : TabiaSite) :
    k ∈ tabiaInputTransposeSites ↔ tabiaSiteGroup k = 0 := by
  by_cases h : k.val < 12
  · simp [tabiaInputTransposeSites, tabiaSiteGroup, h]
  · by_cases h' : k.val < 24 <;> by_cases h'' : k.val = 24 <;>
      simp [tabiaInputTransposeSites, tabiaSiteGroup, h, h', h'']

private theorem word_weight_eq_occupation (w : TabiaSite → Fin 3) (a : Fin 3) :
    diagramSignedWeight tabiaInputTransposeSites w a =
      tabiaCoreWeight (tabiaPhysicalGrade (tabiaWordCoordinates w)) a := by
  classical
  change _ = tabiaOccupationCharge
    (tabiaCoreOccupation (tabiaPhysicalGrade (tabiaWordCoordinates w))) a
  rw [← tabia_grouped_word_eq_physical_grade]
  unfold diagramSignedWeight tabiaOccupationCharge groupedWordOccupation
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : w i = a
  · simp only [hi, and_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      input_sites_eq_group_zero]
  · simp [hi]

/-- Each compressed physical diagram has zero entries between
distinct signed occupation weights. -/
theorem tabia_core_diagram_zero_off_weight (d : TabiaDiagram) (r t : TabiaCoreBasis)
    (h : tabiaCoreWeight r ≠ tabiaCoreWeight t) : tabiaCoreDiagram d r t = 0 := by
  classical
  rw [tabia_core_diagram_grade_sum]
  apply Finset.sum_eq_zero
  intro c _
  let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation d)
  have hn : ¬(tabiaPhysicalGrade (tabiaWordCoordinates p.1) = r ∧
      tabiaPhysicalGrade (tabiaWordCoordinates p.2) = t) := by
    rintro ⟨hr,ht⟩
    apply h
    funext a
    have hc := diagram_weight_from_crossing_edges tabiaInputTransposeSites
      (tabiaDiagramPermutation d) c a
    have he : diagramSignedWeight tabiaInputTransposeSites p.1 a =
        diagramSignedWeight tabiaInputTransposeSites p.2 a := hc.1.trans hc.2.symm
    rw [word_weight_eq_occupation, word_weight_eq_occupation, hr, ht] at he
    exact he
  exact if_neg hn

private theorem weighted_core_zero (f : TabiaDiagram → ℤ) (r t : TabiaCoreBasis)
    (h : tabiaCoreWeight r ≠ tabiaCoreWeight t) :
    (∑ d, f d * (tabiaCoreDiagram d r t : ℤ)) = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  rw [tabia_core_diagram_zero_off_weight d r t h, Nat.cast_zero, mul_zero]

/-- All three integer certificate operators preserve the physical
signed weight on both flags. -/
theorem tabia_test_assembly_zero_off_weight (test : Fin 3) (r t : TabiaMatchedBasis)
    (h : tabiaCoreWeight r.2 ≠ tabiaCoreWeight t.2) :
    tabiaMatchedAssemblyMatrix test r t = 0 := by
  rcases r with ⟨f,r⟩
  rcases t with ⟨g,t⟩
  cases f <;> cases g
  all_goals simp only [tabiaMatchedAssemblyMatrix, Matrix.of_apply, Prod.fst, Prod.snd]
  · exact weighted_core_zero (tabiaAssemblyScaledDiagonal test) r t h
  · exact weighted_core_zero (tabiaAssemblyScaledCross test) r t h
  · exact weighted_core_zero (tabiaAssemblyScaledCross test) t r h.symm
  · exact weighted_core_zero (tabiaAssemblyScaledDiagonal test ∘ tabiaAssemblyOutputSwap) r t h

end WernerNPT.Tabia
