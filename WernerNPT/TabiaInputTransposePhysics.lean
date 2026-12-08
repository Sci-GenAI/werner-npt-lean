import WernerNPT.TabiaPhysicalWordCoordinates
import WernerNPT.TabiaProductDiagramIndices

open scoped BigOperators

namespace WernerNPT.Tabia

private theorem occupation_compression_colorings
    {ι χ G m : Type*} [Fintype ι] [Fintype χ] [Fintype G]
    [DecidableEq ι] [DecidableEq χ] [DecidableEq G]
    (S T : Finset ι) (π σ : Equiv.Perm ι) (label : ι → G)
    (index : m → G → χ → ℕ) (e : (ι → χ) ≃ (ι → χ)) (r t r' t' : m)
    (h : ∀ c : ι → χ,
      let a := diagramSwapSites S (c,c ∘ π)
      let b := diagramSwapSites T (e c,e c ∘ σ)
      (groupedWordOccupation label a.1 = index r ∧ groupedWordOccupation label a.2 = index t) ↔
        groupedWordOccupation label b.1 = index r' ∧ groupedWordOccupation label b.2 = index t') :
    diagramOccupationCompression S π label index r t =
      diagramOccupationCompression T σ label index r' t' := by
  simp only [diagramOccupationCompression,Matrix.submatrix_apply,diagram_occupation_matrix_entry]
  apply Fintype.sum_equiv e
  intro c
  simp only [h c]

/-- Relabel the sites of a word by a permutation. -/
private def relabelWord (e : Equiv.Perm ι) : (ι → χ) ≃ (ι → χ) :=
  Equiv.arrowCongr e.symm (Equiv.refl χ)

private theorem relabelWord_apply (e : Equiv.Perm ι) (x : ι → χ) :
    relabelWord e x=x ∘ e := rfl

/-- Full matrix transpose replaces the pre-transpose permutation by its
inverse while keeping the chosen sites transposed. -/
theorem diagram_occupation_compression_transpose
    {ι χ G m : Type*} [Fintype ι] [Fintype χ] [Fintype G]
    [DecidableEq ι] [DecidableEq χ] [DecidableEq G]
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G) (index : m → G → χ → ℕ)
    (r t : m) :
    diagramOccupationCompression S π label index r t =
      diagramOccupationCompression S π.symm label index t r := by
  apply occupation_compression_colorings _ _ _ _ _ _ (relabelWord π)
  intro c
  have he : relabelWord π c ∘ π.symm=c := by
    funext i
    simp [relabelWord_apply,Function.comp_apply]
  dsimp only
  rw [he,relabelWord_apply]
  let p := diagramSwapSites S (c,c ∘ π)
  have hp : diagramSwapSites S (c ∘ π,c)=(p.2,p.1) := by
    apply Prod.ext <;> funext i <;>
      by_cases h : i∈S <;> simp [p,diagramSwapSites,h]
  rw [hp]
  exact and_comm

/-- Exchange the two twelve-site input registers, keeping the two
output sites fixed. -/
def tabiaInputSiteSwap : Equiv.Perm TabiaSite where
  toFun := tabiaExchangeInputs
  invFun := tabiaExchangeInputs
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def tabiaAllInputSites : Finset TabiaSite := Finset.univ.filter fun i => i.val<24

private theorem tabia_input_site_swap_alice (i : Fin 12) :
    tabiaInputSiteSwap (tabiaAliceSite i)=tabiaBobSite i := by
  apply Fin.ext
  have h : i.val<12 := i.isLt
  simp [tabiaInputSiteSwap,tabiaExchangeInputs,tabiaAliceSite,tabiaBobSite,h,Nat.add_comm]

private theorem tabia_input_site_swap_bob (i : Fin 12) :
    tabiaInputSiteSwap (tabiaBobSite i)=tabiaAliceSite i := by
  apply Fin.ext
  have ha : ¬12+i.val<12 := by omega
  have hb : 12+i.val<24 := by have h := i.isLt; omega
  simp [tabiaInputSiteSwap,tabiaExchangeInputs,tabiaAliceSite,tabiaBobSite,ha,hb]

private theorem tabia_alice_input_site_mem (i : Fin 12) :
    tabiaAliceSite i∈tabiaAllInputSites := by
  simp only [tabiaAllInputSites,Finset.mem_filter,Finset.mem_univ,true_and]
  change i.val<24
  omega

private theorem tabia_bob_input_site_mem (i : Fin 12) :
    tabiaBobSite i∈tabiaAllInputSites := by
  simp only [tabiaAllInputSites,Finset.mem_filter,Finset.mem_univ,true_and]
  change 12+i.val<24
  omega

private theorem tabia_input_transpose_relabel_sites (i : TabiaSite) :
    i∈tabiaInputTransposeSites ↔
      (tabiaInputSiteSwap i∈tabiaInputTransposeSites ∧ tabiaInputSiteSwap i∉tabiaAllInputSites) ∨
        (tabiaInputSiteSwap i∉tabiaInputTransposeSites ∧ tabiaInputSiteSwap i∈tabiaAllInputSites) := by
  fin_cases i <;> decide +kernel

private def tabiaTransposeRelabelWords (p : (TabiaSite → Fin 3) × (TabiaSite → Fin 3)) :
    (TabiaSite → Fin 3) × (TabiaSite → Fin 3) :=
  let q := diagramSwapSites tabiaAllInputSites p
  (q.1 ∘ tabiaInputSiteSwap,q.2 ∘ tabiaInputSiteSwap)

/-- On the core matrix, transpose both input registers and exchange
their labels, leaving the output register of each index in place. -/
def tabiaInputTransposePair (r t : TabiaCoreBasis) : TabiaCoreBasis × TabiaCoreBasis :=
  (((t.1.2,t.1.1),r.2),((r.1.2,r.1.1),t.2))

theorem tabia_input_transpose_pair_involutive (r t : TabiaCoreBasis) :
    tabiaInputTransposePair (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2 = (r,t) :=
  rfl

private theorem tabia_transpose_relabel_grades
    (p : (TabiaSite → Fin 3) × (TabiaSite → Fin 3)) :
    let q := tabiaTransposeRelabelWords p
    (tabiaPhysicalGrade (tabiaWordCoordinates q.1),tabiaPhysicalGrade (tabiaWordCoordinates q.2)) =
      tabiaInputTransposePair (tabiaPhysicalGrade (tabiaWordCoordinates p.1))
        (tabiaPhysicalGrade (tabiaWordCoordinates p.2)) := by
  have hA₁ : (tabiaTransposeRelabelWords p).1 ∘ tabiaAliceSite = p.2 ∘ tabiaBobSite := by
    funext i
    simp [tabiaTransposeRelabelWords,Function.comp_apply,diagramSwapSites,
      tabia_input_site_swap_alice,tabia_bob_input_site_mem]
  have hB₁ : (tabiaTransposeRelabelWords p).1 ∘ tabiaBobSite = p.2 ∘ tabiaAliceSite := by
    funext i
    simp [tabiaTransposeRelabelWords,Function.comp_apply,diagramSwapSites,
      tabia_input_site_swap_bob,tabia_alice_input_site_mem]
  have hA₂ : (tabiaTransposeRelabelWords p).2 ∘ tabiaAliceSite = p.1 ∘ tabiaBobSite := by
    funext i
    simp [tabiaTransposeRelabelWords,Function.comp_apply,diagramSwapSites,
      tabia_input_site_swap_alice,tabia_bob_input_site_mem]
  have hB₂ : (tabiaTransposeRelabelWords p).2 ∘ tabiaBobSite = p.1 ∘ tabiaAliceSite := by
    funext i
    simp [tabiaTransposeRelabelWords,Function.comp_apply,diagramSwapSites,
      tabia_input_site_swap_bob,tabia_alice_input_site_mem]
  have hout₁ : ((tabiaTransposeRelabelWords p).1 24,(tabiaTransposeRelabelWords p).1 25) =
      (p.1 24,p.1 25) := rfl
  have hout₂ : ((tabiaTransposeRelabelWords p).2 24,(tabiaTransposeRelabelWords p).2 25) =
      (p.2 24,p.2 25) := rfl
  simp only [tabiaWordCoordinates,Equiv.coe_fn_mk,tabiaSplitPhysicalWord,tabiaPhysicalGrade,
    tabiaInputTransposePair,hA₁,hB₁,hA₂,hB₂,hout₁,hout₂]

/-- Conjugate the underlying permutation by exchange of the inputs. -/
def tabiaInputTransposePermutation (π : Equiv.Perm TabiaSite) : Equiv.Perm TabiaSite :=
  tabiaInputSiteSwap.trans (π.trans tabiaInputSiteSwap.symm)

private theorem tabia_transpose_relabel_coloring (π : Equiv.Perm TabiaSite)
    (c : TabiaSite → Fin 3) :
    let w := relabelWord tabiaInputSiteSwap c
    diagramSwapSites tabiaInputTransposeSites (w,w ∘ tabiaInputTransposePermutation π) =
      tabiaTransposeRelabelWords (diagramSwapSites tabiaInputTransposeSites (c,c ∘ π)) := by
  let w := relabelWord tabiaInputSiteSwap c
  have hW : w ∘ tabiaInputTransposePermutation π=(c ∘ π) ∘ tabiaInputSiteSwap := by
    funext i
    simp [w,relabelWord_apply,tabiaInputTransposePermutation,Function.comp_apply]
  have hS (i : TabiaSite) := tabia_input_transpose_relabel_sites i
  change diagramSwapSites tabiaInputTransposeSites (w,w ∘ tabiaInputTransposePermutation π) = _
  rw [hW,show w=c ∘ tabiaInputSiteSwap from relabelWord_apply _ _]
  apply Prod.ext <;> funext i
  all_goals
    by_cases hA : tabiaInputSiteSwap i∈tabiaInputTransposeSites <;>
      by_cases hT : tabiaInputSiteSwap i∈tabiaAllInputSites
    all_goals
      have h := hS i
      simp only [hA,hT,not_true_eq_false,not_false_eq_true,true_and,false_and,and_true,and_false,
        or_true,or_false,false_or,iff_true,iff_false] at h
      simp only [diagramSwapSites,tabiaTransposeRelabelWords,Function.comp_apply,h,hA,hT,
        ite_true,ite_false]

/-- Partial transposition on the physical input registers, then
exchange of those registers, is represented by the indicated
conjugate permutation after occupation compression. -/
theorem tabia_input_transpose_compression (π : Equiv.Perm TabiaSite) (r t : TabiaCoreBasis) :
    tabiaCoreDiagramOfPermutation π r t =
      tabiaCoreDiagramOfPermutation (tabiaInputTransposePermutation π)
        (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2 := by
  simp only [tabiaCoreDiagramOfPermutation]
  apply occupation_compression_colorings _ _ _ _ _ _ (relabelWord tabiaInputSiteSwap)
  intro c
  dsimp only
  rw [tabia_transpose_relabel_coloring]
  simp only [tabia_grouped_word_eq_physical_grade,tabia_core_occupation_injective.eq_iff]
  let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ π)
  let q := tabiaTransposeRelabelWords p
  have h := tabia_transpose_relabel_grades p
  simp only [← Prod.mk.injEq]
  rw [h]
  constructor
  · intro hp
    exact congrArg (fun z : TabiaCoreBasis × TabiaCoreBasis => tabiaInputTransposePair z.1 z.2) hp
  · intro ht
    have hi := congrArg (fun z : TabiaCoreBasis × TabiaCoreBasis => tabiaInputTransposePair z.1 z.2) ht
    simpa only [tabia_input_transpose_pair_involutive] using hi

end WernerNPT.Tabia
