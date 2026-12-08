import WernerNPT.TabiaMixedTensorRelabel
import WernerNPT.TabiaProductDiagramIndices
import Mathlib.Tactic.FinCases

open Matrix

namespace WernerNPT.Tabia

/-- A product permutation and its transposition sets act independently
on the two lists of physical sites. -/
theorem diagram_word_matrix_sum_permutation
    {A B χ : Type*} [Fintype A] [Fintype B] [Fintype χ]
    [DecidableEq A] [DecidableEq B] [DecidableEq χ]
    (S : Finset (A ⊕ B)) (S₁ : Finset A) (S₂ : Finset B)
    (h₁ : ∀ i, Sum.inl i∈S ↔ i∈S₁)
    (h₂ : ∀ j, Sum.inr j∈S ↔ j∈S₂)
    (π₁ : Equiv.Perm A) (π₂ : Equiv.Perm B) (x y : A ⊕ B → χ) :
    diagramWordMatrix S (π₁.sumCongr π₂) x y =
      diagramWordMatrix S₁ π₁ (x ∘ Sum.inl) (y ∘ Sum.inl) *
        diagramWordMatrix S₂ π₂ (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  let p := diagramSwapSites S (x,y)
  let p₁ := diagramSwapSites S₁ (x ∘ Sum.inl,y ∘ Sum.inl)
  let p₂ := diagramSwapSites S₂ (x ∘ Sum.inr,y ∘ Sum.inr)
  have hl (i : A) : p.1 (Sum.inl i)=p₁.1 i ∧ p.2 (Sum.inl i)=p₁.2 i := by
    by_cases hi : i∈S₁ <;> simp [p,p₁,diagramSwapSites,Function.comp_apply,h₁,hi]
  have hr (i : B) : p.1 (Sum.inr i)=p₂.1 i ∧ p.2 (Sum.inr i)=p₂.2 i := by
    by_cases hi : i∈S₂ <;> simp [p,p₂,diagramSwapSites,Function.comp_apply,h₂,hi]
  have he : p.2=p.1 ∘ (π₁.sumCongr π₂) ↔
      p₁.2=p₁.1 ∘ π₁ ∧ p₂.2=p₂.1 ∘ π₂ := by
    constructor
    · intro h
      constructor
      · funext i
        exact (hl i).2.symm.trans ((congrFun h (Sum.inl i)).trans (hl (π₁ i)).1)
      · funext i
        exact (hr i).2.symm.trans ((congrFun h (Sum.inr i)).trans (hr (π₂ i)).1)
    · rintro ⟨hL,hR⟩
      funext i
      cases i with
      | inl j => exact (hl j).2.trans ((congrFun hL j).trans (hl (π₁ j)).1.symm)
      | inr j => exact (hr j).2.trans ((congrFun hR j).trans (hr (π₂ j)).1.symm)
  change (if p.2=p.1 ∘ (π₁.sumCongr π₂) then (1 : ℕ) else 0) =
    (if p₁.2=p₁.1 ∘ π₁ then 1 else 0) * (if p₂.2=p₂.1 ∘ π₂ then 1 else 0)
  simp only [he,ite_and]
  split <;> simp

abbrev TabiaPartySite := Fin 13

private def tabiaJoinPartySite : TabiaPartySite ⊕ TabiaPartySite → TabiaSite
  | .inl i => if h : i.val<12 then ⟨i.val,by omega⟩ else 24
  | .inr i => if h : i.val<12 then ⟨12+i.val,by omega⟩ else 25

private def tabiaSplitPartySite (i : TabiaSite) : TabiaPartySite ⊕ TabiaPartySite :=
  if h : i.val<12 then .inl ⟨i.val,by omega⟩
  else if h' : i.val<24 then .inr ⟨i.val-12,by omega⟩
  else if i.val=24 then .inl 12 else .inr 12

/-- Each local input and its output form one factor of the
physical Alice--Bob product. -/
def tabiaPartySites : TabiaPartySite ⊕ TabiaPartySite ≃ TabiaSite where
  toFun := tabiaJoinPartySite
  invFun := tabiaSplitPartySite
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def tabiaAlicePartyTransposeSites : Finset TabiaPartySite :=
  Finset.univ.filter fun i => i.val<12

private def tabiaPartyTransposeSite : TabiaPartySite ⊕ TabiaPartySite → Prop
  | .inl i => i.val<12
  | .inr _ => False

private instance : DecidablePred tabiaPartyTransposeSite
  | .inl i => inferInstanceAs (Decidable (i.val<12))
  | .inr _ => inferInstanceAs (Decidable False)

private def tabiaPartyTransposeSites : Finset (TabiaPartySite ⊕ TabiaPartySite) :=
  Finset.univ.filter tabiaPartyTransposeSite

private theorem tabia_party_transpose_sites (i : TabiaPartySite ⊕ TabiaPartySite) :
    tabiaPartySites i∈tabiaInputTransposeSites ↔ i∈tabiaPartyTransposeSites := by
  rcases i with (i|i)
  · by_cases h : i.val<12 <;>
      simp [tabiaPartySites,tabiaJoinPartySite,tabiaInputTransposeSites,tabiaPartyTransposeSites,tabiaPartyTransposeSite,h]
  · by_cases h : i.val<12 <;>
      simp [tabiaPartySites,tabiaJoinPartySite,tabiaInputTransposeSites,tabiaPartyTransposeSites,tabiaPartyTransposeSite,h] <;> omega

def tabiaPartyPermutation (swap : Bool) : Equiv.Perm TabiaPartySite :=
  if swap then Equiv.swap 11 12 else Equiv.refl TabiaPartySite

def tabiaProductDiagramIndex (swapAlice swapBob : Bool) : TabiaDiagram :=
  if swapAlice then if swapBob then 372 else 374
  else if swapBob then 392 else 397

theorem tabia_product_diagram_split_permutation (swapAlice swapBob : Bool) :
    tabiaPartySites.trans
        ((tabiaDiagramPermutation (tabiaProductDiagramIndex swapAlice swapBob)).trans tabiaPartySites.symm) =
      (tabiaPartyPermutation swapAlice).sumCongr (tabiaPartyPermutation swapBob) := by
  cases swapAlice <;> cases swapBob
  · change tabiaPartySites.trans ((tabiaDiagramPermutation 397).trans tabiaPartySites.symm) = _
    rw [tabia_identity_diagram]
    apply Equiv.ext
    suffices ∀ i : TabiaPartySite ⊕ TabiaPartySite, _ from this
    decide +kernel
  · change tabiaPartySites.trans ((tabiaDiagramPermutation 392).trans tabiaPartySites.symm) = _
    rw [tabia_bob_swap_diagram]
    apply Equiv.ext
    suffices ∀ i : TabiaPartySite ⊕ TabiaPartySite, _ from this
    decide +kernel
  · change tabiaPartySites.trans ((tabiaDiagramPermutation 374).trans tabiaPartySites.symm) = _
    rw [tabia_alice_swap_diagram]
    apply Equiv.ext
    suffices ∀ i : TabiaPartySite ⊕ TabiaPartySite, _ from this
    decide +kernel
  · change tabiaPartySites.trans ((tabiaDiagramPermutation 372).trans tabiaPartySites.symm) = _
    rw [tabia_product_swap_diagram]
    apply Equiv.ext
    suffices ∀ i : TabiaPartySite ⊕ TabiaPartySite, _ from this
    decide +kernel

/-- The four global diagonal Choi diagrams are products of the
Alice and Bob local diagrams on their physical word spaces. -/
theorem tabia_product_raw_diagram_factorization (swapAlice swapBob : Bool)
    (x y : TabiaPartySite ⊕ TabiaPartySite → Fin 3) :
    diagramWordMatrix tabiaInputTransposeSites
      (tabiaDiagramPermutation (tabiaProductDiagramIndex swapAlice swapBob))
      (x ∘ tabiaPartySites.symm) (y ∘ tabiaPartySites.symm) =
      diagramWordMatrix tabiaAlicePartyTransposeSites (tabiaPartyPermutation swapAlice)
        (x ∘ Sum.inl) (y ∘ Sum.inl) *
      diagramWordMatrix ∅ (tabiaPartyPermutation swapBob)
        (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  rw [diagram_word_matrix_relabel_sites tabiaPartySites tabiaInputTransposeSites
    tabiaPartyTransposeSites tabia_party_transpose_sites,
    tabia_product_diagram_split_permutation]
  apply diagram_word_matrix_sum_permutation tabiaPartyTransposeSites
  · intro i
    simp [tabiaPartyTransposeSites,tabiaPartyTransposeSite,tabiaAlicePartyTransposeSites]
  · intro i
    simp [tabiaPartyTransposeSites,tabiaPartyTransposeSite]

end WernerNPT.Tabia
