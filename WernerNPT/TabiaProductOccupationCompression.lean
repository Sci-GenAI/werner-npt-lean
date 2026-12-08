import WernerNPT.TabiaProductRawDiagrams
import WernerNPT.TabiaPhysicalWordCoordinates
import WernerNPT.TabiaDiagramProductCompression
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped Kronecker

namespace WernerNPT.Tabia

abbrev TabiaPartyWord := TabiaPartySite → Fin 3
abbrev TabiaPartyOccupation := TabiaSymmetricInput × Fin 3

def tabiaPartyInput : Fin 12 → TabiaPartySite :=
  Fin.castLE (by decide)

def tabiaPartyGrade (x : TabiaPartyWord) : TabiaPartyOccupation :=
  (diagramHistogram (x ∘ tabiaPartyInput),x 12)

def tabiaCoreFromParty (r : TabiaPartyOccupation × TabiaPartyOccupation) : TabiaCoreBasis :=
  ((r.1.1,r.2.1),(r.1.2,r.2.2))

private abbrev partyWords := Equiv.sumArrowEquivProdArrow TabiaPartySite TabiaPartySite (Fin 3)

private def tabiaPartyWordJoin : (TabiaPartyWord × TabiaPartyWord) ≃ (TabiaSite → Fin 3) :=
  partyWords.symm.trans (Equiv.arrowCongr tabiaPartySites (Equiv.refl _))

private theorem tabia_party_word_join (x : TabiaPartyWord × TabiaPartyWord) :
    tabiaPartyWordJoin x = partyWords.symm x ∘ tabiaPartySites.symm := rfl

private theorem tabia_party_word_left (x : TabiaPartyWord × TabiaPartyWord) :
    partyWords.symm x ∘ Sum.inl = x.1 := rfl

private theorem tabia_party_word_right (x : TabiaPartyWord × TabiaPartyWord) :
    partyWords.symm x ∘ Sum.inr = x.2 := rfl

private theorem tabia_party_input_site_alice (i : Fin 12) :
    tabiaPartySites (.inl (tabiaPartyInput i)) = tabiaAliceSite i := by
  apply Fin.ext
  change (if h : i.val<12 then (⟨i.val,by omega⟩ : TabiaSite) else 24).val = i.val
  rw [dite_eq_left i.isLt]

private theorem tabia_party_input_site_bob (i : Fin 12) :
    tabiaPartySites (.inr (tabiaPartyInput i)) = tabiaBobSite i := by
  apply Fin.ext
  change (if h : i.val<12 then (⟨12+i.val,by omega⟩ : TabiaSite) else 25).val = 12+i.val
  rw [dite_eq_left i.isLt]

private theorem tabia_party_word_grade (x : TabiaPartyWord × TabiaPartyWord) :
    tabiaPhysicalGrade (tabiaWordCoordinates (tabiaPartyWordJoin x)) =
      tabiaCoreFromParty (tabiaPartyGrade x.1,tabiaPartyGrade x.2) := by
  have joinLeft (i : TabiaPartySite) :
      tabiaPartyWordJoin x (tabiaPartySites (.inl i)) = x.1 i := by
    change partyWords.symm x (tabiaPartySites.symm (tabiaPartySites (.inl i))) = x.1 i
    rw [Equiv.symm_apply_apply]
    rfl
  have joinRight (i : TabiaPartySite) :
      tabiaPartyWordJoin x (tabiaPartySites (.inr i)) = x.2 i := by
    change partyWords.symm x (tabiaPartySites.symm (tabiaPartySites (.inr i))) = x.2 i
    rw [Equiv.symm_apply_apply]
    rfl
  have h₁ : tabiaPartyWordJoin x ∘ tabiaAliceSite = x.1 ∘ tabiaPartyInput := by
    funext i
    simpa only [Function.comp_apply,tabia_party_input_site_alice] using joinLeft (tabiaPartyInput i)
  have h₂ : tabiaPartyWordJoin x ∘ tabiaBobSite = x.2 ∘ tabiaPartyInput := by
    funext i
    simpa only [Function.comp_apply,tabia_party_input_site_bob] using joinRight (tabiaPartyInput i)
  have h₃ : tabiaPartyWordJoin x 24=x.1 12 := joinLeft 12
  have h₄ : tabiaPartyWordJoin x 25=x.2 12 := joinRight 12
  change ((diagramHistogram (tabiaPartyWordJoin x ∘ tabiaAliceSite),
      diagramHistogram (tabiaPartyWordJoin x ∘ tabiaBobSite)),
      (tabiaPartyWordJoin x 24,tabiaPartyWordJoin x 25)) = _
  rw [h₁,h₂,h₃,h₄]
  rfl

private theorem tabia_core_from_party_injective : Function.Injective tabiaCoreFromParty := by
  rintro ⟨⟨a,o⟩,b,p⟩ ⟨⟨a',o'⟩,b',p'⟩ h
  injection h with hi ho
  injection hi with ha hb
  injection ho with hO hP
  subst_vars
  rfl

private theorem tabia_party_columns :
    (diagramOccupationColumns (groupedWordOccupation tabiaSiteGroup)).submatrix tabiaPartyWordJoin
        (tabiaCoreOccupation ∘ tabiaCoreFromParty) =
      diagramOccupationColumns tabiaPartyGrade ⊗ₖ diagramOccupationColumns tabiaPartyGrade := by
  apply Matrix.ext
  intro x r
  have hg : groupedWordOccupation tabiaSiteGroup (tabiaPartyWordJoin x) =
      tabiaCoreOccupation (tabiaCoreFromParty r) ↔ tabiaPartyGrade x.1=r.1 ∧ tabiaPartyGrade x.2=r.2 := by
    rw [tabia_grouped_word_eq_physical_grade,tabia_party_word_grade,
      tabia_core_occupation_injective.eq_iff,tabia_core_from_party_injective.eq_iff]
    exact Prod.ext_iff
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,diagramOccupationColumns,
    Matrix.of_apply,Function.comp_apply,hg]
  by_cases h₁ : tabiaPartyGrade x.1=r.1 <;> by_cases h₂ : tabiaPartyGrade x.2=r.2 <;> simp [h₁,h₂]

noncomputable def tabiaPartyDiagram (S : Finset TabiaPartySite) (swap : Bool) :
    Matrix TabiaPartyOccupation TabiaPartyOccupation ℕ :=
  (diagramOccupationColumns tabiaPartyGrade)ᵀ *
      diagramWordMatrix S (tabiaPartyPermutation swap) * diagramOccupationColumns tabiaPartyGrade

private theorem tabia_party_product_raw (swapAlice swapBob : Bool) :
    (diagramWordMatrix (χ := Fin 3) tabiaInputTransposeSites
      (tabiaDiagramPermutation (tabiaProductDiagramIndex swapAlice swapBob))).submatrix
        tabiaPartyWordJoin tabiaPartyWordJoin =
      (diagramWordMatrix (χ := Fin 3) tabiaAlicePartyTransposeSites (tabiaPartyPermutation swapAlice)) ⊗ₖ
        (diagramWordMatrix (χ := Fin 3) ∅ (tabiaPartyPermutation swapBob)) := by
  apply Matrix.ext
  intro x y
  simpa only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,tabia_party_word_join,
    tabia_party_word_left,tabia_party_word_right] using
    tabia_product_raw_diagram_factorization swapAlice swapBob (partyWords.symm x) (partyWords.symm y)

theorem tabia_party_product_matrix (swapAlice swapBob : Bool) :
    (tabiaCoreDiagram (tabiaProductDiagramIndex swapAlice swapBob)).submatrix
        tabiaCoreFromParty tabiaCoreFromParty =
      tabiaPartyDiagram tabiaAlicePartyTransposeSites swapAlice ⊗ₖ tabiaPartyDiagram ∅ swapBob := by
  simp only [tabiaCoreDiagram,tabiaCoreDiagramOfPermutation,tabiaPartyDiagram]
  exact diagram_occupation_compression_product tabiaInputTransposeSites
    (tabiaDiagramPermutation (tabiaProductDiagramIndex swapAlice swapBob))
    tabiaSiteGroup tabiaCoreOccupation tabiaPartyWordJoin tabiaCoreFromParty
    _ _ _ _ tabia_party_columns (tabia_party_product_raw swapAlice swapBob)

/-- The physical occupation compression respects the Alice--Bob product
for each of the four diagrams in the product Choi operator. -/
theorem tabia_core_product_diagram (swapAlice swapBob : Bool)
    (r t : TabiaPartyOccupation × TabiaPartyOccupation) :
    tabiaCoreDiagram (tabiaProductDiagramIndex swapAlice swapBob)
      (tabiaCoreFromParty r) (tabiaCoreFromParty t) =
    tabiaPartyDiagram tabiaAlicePartyTransposeSites swapAlice r.1 t.1 *
      tabiaPartyDiagram ∅ swapBob r.2 t.2 :=
  submatrix_kronecker_entry _ _ _ _ (tabia_party_product_matrix swapAlice swapBob) r t

end WernerNPT.Tabia
