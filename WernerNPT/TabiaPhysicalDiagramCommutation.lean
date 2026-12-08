import WernerNPT.TabiaCoreRaisingGenerator
import WernerNPT.TabiaOneBodyRelabel
import WernerNPT.TabiaMixedTensorRelabel

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

private abbrev tailSites : Fin 12 ⊕ Fin 2 ≃ Fin 14 := finSumFinEquiv

private abbrev tailSiteWords : (Fin 14 → Fin 3) ≃ ((Fin 12 ⊕ Fin 2) → Fin 3) :=
  tailSites.symm.arrowCongr (Equiv.refl (Fin 3))

private abbrev tailSplit := Equiv.sumArrowEquivProdArrow (Fin 12) (Fin 2) (Fin 3)

private abbrev tailOutputs : TabiaInputWord × (Fin 2 → Fin 3) ≃ TabiaInputWord × TabiaOutputColors :=
  Equiv.prodCongr (Equiv.refl TabiaInputWord) (finTwoArrowEquiv (Fin 3))

private abbrev tailWords : (Fin 14 → Fin 3) ≃ TabiaInputWord × TabiaOutputColors :=
  (tailSiteWords.trans tailSplit).trans tailOutputs

private abbrev splitWords := Equiv.sumArrowEquivProdArrow (Fin 12) (Fin 14) (Fin 3)

/-- Regroup the two pieces of the raw mixed tensor into the actual
Alice input, Bob input, and output registers. -/
def tabiaSplitToPhysical : TabiaSplitWord ≃ TabiaPhysicalWord :=
  (Equiv.prodCongr (Equiv.refl TabiaInputWord) tailWords).trans
    (Equiv.prodAssoc TabiaInputWord TabiaInputWord TabiaOutputColors).symm

private theorem reindex_tensor {a b c d : Type*}
    (e : a ≃ b) (f : c ≃ d) (A : Matrix a a ℂ) (B : Matrix c c ℂ) :
    Matrix.reindex (Equiv.prodCongr e f) (Equiv.prodCongr e f) (A ⊗ₖ B) =
      Matrix.reindex e e A ⊗ₖ Matrix.reindex f f B := by
  apply Matrix.ext
  intro x y
  rfl

private theorem reindex_identity {a b : Type*} [DecidableEq a] [DecidableEq b] (e : a ≃ b) :
    Matrix.reindex e e (1 : Matrix a a ℂ) = 1 := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]

private theorem body_tail (E : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.reindex tailWords tailWords (diagramOneBodySum (ι := Fin 14) E) =
      (diagramOneBodySum (ι := Fin 12) E ⊗ₖ (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ)) +
      ((1 : Matrix TabiaInputWord TabiaInputWord ℂ) ⊗ₖ
        (E ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ E))) := by
  have h : Matrix.reindex tailSiteWords tailSiteWords (diagramOneBodySum (ι := Fin 14) E) =
      diagramOneBodySum (ι := Fin 12 ⊕ Fin 2) E :=
    diagram_one_body_relabel_sites tailSites.symm E
  change Matrix.reindex tailOutputs tailOutputs
      (Matrix.reindex tailSplit tailSplit
        (Matrix.reindex tailSiteWords tailSiteWords (diagramOneBodySum (ι := Fin 14) E))) = _
  rw [h, diagram_one_body_split E]
  have hAdd (A B : Matrix (TabiaInputWord × (Fin 2 → Fin 3)) (TabiaInputWord × (Fin 2 → Fin 3)) ℂ) :
      Matrix.reindex tailOutputs tailOutputs (A+B) =
        Matrix.reindex tailOutputs tailOutputs A + Matrix.reindex tailOutputs tailOutputs B := rfl
  rw [hAdd, reindex_tensor, reindex_tensor, reindex_identity, reindex_identity, diagram_one_body_fin_two]
  rfl

/-- After regrouping the words, the diagram generator is exactly
the generator that intertwines the symmetric occupation columns. -/
theorem tabia_split_generator_reindex (i j : Fin 3) :
    Matrix.reindex tabiaSplitToPhysical tabiaSplitToPhysical (tabiaSplitGenerator (tabiaColorGenerator i j)) =
      tabiaPhysicalWordGenerator i j := by
  let E := tabiaColorGenerator i j
  let B := diagramOneBodySum (ι := Fin 12) E
  let A := diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator j i)
  let O := tabiaOutputPairGenerator i j
  let f := (Equiv.prodAssoc TabiaInputWord TabiaInputWord TabiaOutputColors).symm
  let g := Equiv.prodCongr (Equiv.refl TabiaInputWord) tailWords
  have hT : Matrix.reindex tailWords tailWords (diagramOneBodySum (ι := Fin 14) E) =
      B ⊗ₖ (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ) +
      (1 : Matrix TabiaInputWord TabiaInputWord ℂ) ⊗ₖ O := by
    dsimp only [O]
    rw [tabia_output_pair_generator_eq_kronecker]
    exact body_tail E
  rw [tabia_physical_word_generator_formula]
  change Matrix.reindex f f (Matrix.reindex g g (tabiaSplitGenerator E)) =
    (((1 : Matrix TabiaInputWord TabiaInputWord ℂ) ⊗ₖ B) -
        (A ⊗ₖ (1 : Matrix TabiaInputWord TabiaInputWord ℂ))) ⊗ₖ
        (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ) +
    ((1 : Matrix (TabiaInputWord × TabiaInputWord) (TabiaInputWord × TabiaInputWord) ℂ) ⊗ₖ O)
  unfold tabiaSplitGenerator
  rw [tabia_color_word_transpose i j]
  have hSub (X Y : Matrix TabiaSplitWord TabiaSplitWord ℂ) :
      Matrix.reindex g g (X-Y) = Matrix.reindex g g X - Matrix.reindex g g Y := rfl
  rw [hSub]
  dsimp only [g]
  rw [reindex_tensor, reindex_tensor, reindex_identity, reindex_identity, hT]
  apply Matrix.ext
  rintro ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.mk.injEq, f, Equiv.symm_symm, Equiv.prodAssoc, Equiv.coe_fn_mk, Prod.fst, Prod.snd]
  change ((if a=c then (1 : ℂ) else 0) *
      (B b d * (if x=y then 1 else 0) + (if b=d then 1 else 0)*O x y) -
      A a c * (if b=d ∧ x=y then 1 else 0)) =
    ((if a=c then (1 : ℂ) else 0)*B b d-A a c*(if b=d then 1 else 0)) *
      (if x=y then 1 else 0) + (if a=c ∧ b=d then 1 else 0)*O x y
  by_cases ha : a=c <;> by_cases hb : b=d <;> by_cases hx : x=y <;>
    simp [ha, hb, hx, Prod.mk.injEq] <;> ring

private theorem split_word_coordinates (x : TabiaSplitWord) :
    tabiaWordCoordinates (splitWords.symm x ∘ tabiaSiteJoin.symm) = tabiaSplitToPhysical x := by
  have hA (a : Fin 12) : tabiaAliceSite a = tabiaSiteJoin (Sum.inl a) := rfl
  have hB (b : Fin 12) : tabiaBobSite b = tabiaSiteJoin (Sum.inr (tailSites (Sum.inl b))) := rfl
  have h₀ : (24 : TabiaSite) = tabiaSiteJoin (Sum.inr (tailSites (Sum.inr 0))) := rfl
  have h₁ : (25 : TabiaSite) = tabiaSiteJoin (Sum.inr (tailSites (Sum.inr 1))) := rfl
  apply Prod.ext
  · apply Prod.ext <;> funext a
    · simp only [tabiaWordCoordinates, tabiaSplitPhysicalWord, Equiv.coe_fn_mk, Function.comp_apply,
        hA, Equiv.symm_apply_apply]
      rfl
    · simp only [tabiaWordCoordinates, tabiaSplitPhysicalWord, Equiv.coe_fn_mk, Function.comp_apply,
        hB, Equiv.symm_apply_apply]
      rfl
  · apply Prod.ext
    · simp only [tabiaWordCoordinates, tabiaSplitPhysicalWord, Equiv.coe_fn_mk, Function.comp_apply,
        h₀, Equiv.symm_apply_apply]
      rfl
    · simp only [tabiaWordCoordinates, tabiaSplitPhysicalWord, Equiv.coe_fn_mk, Function.comp_apply,
        h₁, Equiv.symm_apply_apply]
      rfl

/-- The actual raw diagram on the separate Alice and Bob input
words and the two physical output colors. -/
def tabiaPhysicalRawDiagram (d : TabiaDiagram) : Matrix TabiaPhysicalWord TabiaPhysicalWord ℂ :=
  Matrix.of fun r t => (diagramWordMatrix tabiaInputTransposeSites (tabiaDiagramPermutation d)
    (tabiaWordCoordinates.symm r) (tabiaWordCoordinates.symm t) : ℂ)

private theorem tabia_split_raw_reindex (d : TabiaDiagram) :
    Matrix.reindex tabiaSplitToPhysical tabiaSplitToPhysical (tabiaSplitRawDiagram d) =
      tabiaPhysicalRawDiagram d := by
  have hw (r : TabiaPhysicalWord) :
      splitWords.symm (tabiaSplitToPhysical.symm r) ∘ tabiaSiteJoin.symm =
      tabiaWordCoordinates.symm r := by
    apply tabiaWordCoordinates.injective
    rw [split_word_coordinates, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Matrix.ext
  intro r t
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tabiaSplitRawDiagram,
    tabiaPhysicalRawDiagram, Matrix.of_apply, hw]

/-- Each of the typed diagrams commutes with the actual generator
on the Alice and Bob physical words. -/
theorem tabia_physical_raw_diagram_commutes (d : TabiaDiagram) (i j : Fin 3) :
    tabiaPhysicalWordGenerator i j * tabiaPhysicalRawDiagram d =
      tabiaPhysicalRawDiagram d * tabiaPhysicalWordGenerator i j := by
  rw [← tabia_split_generator_reindex i j, ← tabia_split_raw_reindex d]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, tabia_split_raw_diagram_commutes]

end WernerNPT.Tabia
