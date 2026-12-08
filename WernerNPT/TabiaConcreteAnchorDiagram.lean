import WernerNPT.TabiaPhysicalWordCoordinates
import WernerNPT.TabiaProductDiagramIndices
import Mathlib.Analysis.Complex.Basic

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem anchor_permutation_alice (i : Fin 12) :
    tabiaDiagramPermutation 24 (tabiaAliceSite i)=tabiaBobSite i := by
  rw [tabia_anchor_diagram]
  simp [tabiaExchangeInputs,tabiaAliceSite,tabiaBobSite,Nat.add_comm]

private theorem anchor_permutation_bob (i : Fin 12) :
    tabiaDiagramPermutation 24 (tabiaBobSite i)=tabiaAliceSite i := by
  rw [tabia_anchor_diagram]
  have ha : ¬(tabiaBobSite i).val<12 := by change ¬12+i.val<12; omega
  have hb : (tabiaBobSite i).val<24 := by change 12+i.val<24; omega
  simp only [tabiaExchangeInputs,ha,hb,dite_false,ite_true]
  apply Fin.ext
  change 12+i.val-12=i.val
  omega

private theorem anchor_alice_transpose (i : Fin 12) : tabiaAliceSite i∈tabiaInputTransposeSites := by
  simp [tabiaInputTransposeSites,tabiaAliceSite,i.isLt]

private theorem anchor_bob_transpose (i : Fin 12) : tabiaBobSite i∉tabiaInputTransposeSites := by
  simp [tabiaInputTransposeSites,tabiaBobSite]

/-- Coloring the physical anchor diagram repeats one input word on
each matrix side and preserves both output colors. -/
theorem tabia_anchor_color_words (c : TabiaSite → Fin 3) :
    let w := tabiaWordCoordinates c
    let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation 24)
    (tabiaWordCoordinates p.1,tabiaWordCoordinates p.2) =
      (((w.1.2,w.1.2),w.2),((w.1.1,w.1.1),w.2)) := by
  let w := tabiaSplitPhysicalWord c
  let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation 24)
  change (tabiaSplitPhysicalWord p.1,tabiaSplitPhysicalWord p.2) =
      (((w.1.2,w.1.2),w.2),((w.1.1,w.1.1),w.2))
  have h24 : tabiaDiagramPermutation 24 24=24 := by decide +kernel
  have h25 : tabiaDiagramPermutation 24 25=25 := by decide +kernel
  have h24' : (24 : TabiaSite)∉tabiaInputTransposeSites := by decide
  have h25' : (25 : TabiaSite)∉tabiaInputTransposeSites := by decide
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> funext i <;>
        simp [p,w,tabiaSplitPhysicalWord,diagramSwapSites,Function.comp_apply,
          anchor_permutation_alice,anchor_alice_transpose,anchor_bob_transpose]
    · apply Prod.ext <;> simp [p,w,tabiaSplitPhysicalWord,diagramSwapSites,h24',h25']
  · apply Prod.ext
    · apply Prod.ext <;> funext i <;>
        simp [p,w,tabiaSplitPhysicalWord,diagramSwapSites,Function.comp_apply,
          anchor_permutation_bob,anchor_alice_transpose,anchor_bob_transpose]
    · apply Prod.ext <;> simp [p,w,tabiaSplitPhysicalWord,diagramSwapSites,
        Function.comp_apply,h24,h25,h24',h25']

def tabiaInputHistogram (w : TabiaInputWord) : TabiaSymmetricInput :=
  diagramHistogram w

/-- Squared norm of an unnormalized symmetric occupation column. -/
def tabiaCoreMultiplicity (a : TabiaSymmetricInput) : ℕ :=
  ∑ w : TabiaInputWord, if tabiaInputHistogram w=a then 1 else 0

theorem tabia_core_multiplicity_formula (a : TabiaSymmetricInput) :
    tabiaCoreMultiplicity a = (12 : ℕ).factorial / (∏ i : Fin 3, ((a.val i).val).factorial) := by
  calc
    _ = Fintype.card {w : TabiaInputWord //
        diagramHistogram w=(show FiniteHistogram (Fin 3) (Fintype.card (Fin 12)) from a)} := by
      rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
      rfl
    _ = _ := diagram_histogram_fiber_card (ι := Fin 12) (χ := Fin 3) a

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

private theorem tabia_anchor_physical_profile_count (r t : TabiaCoreBasis) :
    tabiaCoreDiagram 24 r t =
      ∑ w : TabiaPhysicalWord,
        if tabiaPhysicalGrade ((w.1.2,w.1.2),w.2)=r ∧
          tabiaPhysicalGrade ((w.1.1,w.1.1),w.2)=t then 1 else 0 := by
  classical
  change diagramOccupationCompression tabiaInputTransposeSites (tabiaDiagramPermutation 24)
    tabiaSiteGroup tabiaCoreOccupation r t = _
  rw [tabia_occupation_compression_color_sum]
  apply Fintype.sum_equiv tabiaWordCoordinates
  intro c
  let p := diagramSwapSites tabiaInputTransposeSites (c,c ∘ tabiaDiagramPermutation 24)
  let w := tabiaWordCoordinates c
  have h := tabia_anchor_color_words c
  change (if groupedWordOccupation tabiaSiteGroup p.1=tabiaCoreOccupation r ∧
    groupedWordOccupation tabiaSiteGroup p.2=tabiaCoreOccupation t then 1 else 0) =
    (if tabiaPhysicalGrade ((w.1.2,w.1.2),w.2)=r ∧
      tabiaPhysicalGrade ((w.1.1,w.1.1),w.2)=t then 1 else 0)
  rw [tabia_grouped_word_eq_physical_grade p.1,tabia_grouped_word_eq_physical_grade p.2]
  have hL := congrArg Prod.fst h
  have hR := congrArg Prod.snd h
  change tabiaWordCoordinates p.1=((w.1.2,w.1.2),w.2) at hL
  change tabiaWordCoordinates p.2=((w.1.1,w.1.1),w.2) at hR
  rw [hL,hR]
  simp only [tabia_core_occupation_injective.eq_iff]

/-- The completion diagram is the occupation-weighted rank-one
input anchor tensored with the identity on both output factors. -/
theorem tabia_anchor_core_diagram_entry (r t : TabiaCoreBasis) :
    tabiaCoreDiagram 24 r t =
      if r.1.1=r.1.2 ∧ t.1.1=t.1.2 ∧ r.2=t.2 then
        tabiaCoreMultiplicity r.1.1*tabiaCoreMultiplicity t.1.1 else 0 := by
  classical
  rw [tabia_anchor_physical_profile_count]
  let matched : Prop := r.1.1=r.1.2 ∧ t.1.1=t.1.2 ∧ r.2=t.2
  have he (w : TabiaPhysicalWord) :
      (tabiaPhysicalGrade ((w.1.2,w.1.2),w.2)=r ∧
        tabiaPhysicalGrade ((w.1.1,w.1.1),w.2)=t) ↔
        matched ∧ (tabiaInputHistogram w.1.1=t.1.1 ∧
          tabiaInputHistogram w.1.2=r.1.1 ∧ w.2=r.2) := by
    change (((tabiaInputHistogram w.1.2,tabiaInputHistogram w.1.2),w.2)=r ∧
      ((tabiaInputHistogram w.1.1,tabiaInputHistogram w.1.1),w.2)=t) ↔ _
    constructor
    · rintro ⟨hr,ht⟩
      have hra := congrArg (fun z : TabiaCoreBasis => z.1.1) hr
      have hrb := congrArg (fun z : TabiaCoreBasis => z.1.2) hr
      have hro := congrArg (fun z : TabiaCoreBasis => z.2) hr
      have hta := congrArg (fun z : TabiaCoreBasis => z.1.1) ht
      have htb := congrArg (fun z : TabiaCoreBasis => z.1.2) ht
      have hto := congrArg (fun z : TabiaCoreBasis => z.2) ht
      exact ⟨⟨hra.symm.trans hrb,hta.symm.trans htb,hro.symm.trans hto⟩,hta,hra,hro⟩
    · rintro ⟨⟨hr,ht,ho⟩,ha,hb,hx⟩
      exact ⟨Prod.ext (Prod.ext hb (hb.trans hr)) hx,
        Prod.ext (Prod.ext ha (ha.trans ht)) (hx.trans ho)⟩
  simp_rw [he]
  by_cases h : matched
  · have hm : r.1.1=r.1.2 ∧ t.1.1=t.1.2 ∧ r.2=t.2 := h
    rw [ite_eq_left hm]
    simp only [h,true_and]
    have hf (x y : TabiaInputWord) :
        (∑ o : TabiaOutputColors, if tabiaInputHistogram x=t.1.1 ∧
          tabiaInputHistogram y=r.1.1 ∧ o=r.2 then (1 : ℕ) else 0) =
        (if tabiaInputHistogram x=t.1.1 then 1 else 0)*
          (if tabiaInputHistogram y=r.1.1 then 1 else 0) := by
      by_cases hx : tabiaInputHistogram x=t.1.1 <;> by_cases hy : tabiaInputHistogram y=r.1.1 <;>
        simp only [hx,hy,true_and,false_and,and_false,ite_true,ite_false,
          mul_one,mul_zero,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ]
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ p : TabiaInputWord × TabiaInputWord,
          (if tabiaInputHistogram p.1=t.1.1 then 1 else 0) *
          (if tabiaInputHistogram p.2=r.1.1 then 1 else 0) :=
        Finset.sum_congr rfl (fun p _ => hf p.1 p.2)
      _ = tabiaCoreMultiplicity t.1.1 * tabiaCoreMultiplicity r.1.1 := by
        unfold tabiaCoreMultiplicity
        rw [Fintype.sum_prod_type,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
      _ = _ := Nat.mul_comm _ _
  · have hm : ¬(r.1.1=r.1.2 ∧ t.1.1=t.1.2 ∧ r.2=t.2) := h
    simp [h,hm]

end WernerNPT.Tabia
