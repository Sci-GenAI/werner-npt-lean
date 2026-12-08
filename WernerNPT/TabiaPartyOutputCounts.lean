import WernerNPT.TabiaPartyCompression
import WernerNPT.TabiaConcreteAnchorDiagram
import Mathlib.Algebra.BigOperators.Fin

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

abbrev TabiaSpectatorWord := Fin 11 → Fin 3
private abbrev PartyWordParts := TabiaSpectatorWord × (Fin 3 × Fin 3)

private def joinPartyWord (p : PartyWordParts) (i : TabiaPartySite) : Fin 3 :=
  if h : i.val<11 then p.1 ⟨i.val,h⟩ else if i.val=11 then p.2.1 else p.2.2

private def partyWordParts : TabiaPartyWord ≃ PartyWordParts where
  toFun x := (fun i => x ⟨i.val,by omega⟩,(x 11,x 12))
  invFun := joinPartyWord
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      have hi : i.val<11 := i.isLt
      simp [joinPartyWord,hi]
    · rfl

/-- The input occupation of eleven spectators followed by one head. -/
def tabiaAppendedHistogram (w : TabiaSpectatorWord) (a : Fin 3) : TabiaSymmetricInput :=
  diagramHistogram (fun i : Fin 12 => if h : i.val<11 then w ⟨i.val,h⟩ else a)

private theorem party_grade_join (p : PartyWordParts) :
    tabiaPartyGrade (partyWordParts.symm p) = (tabiaAppendedHistogram p.1 p.2.1,p.2.2) := by
  apply Prod.ext
  · apply congrArg diagramHistogram
    funext i
    fin_cases i <;> rfl
  · rfl

private theorem alice_swap_parts (p : PartyWordParts) :
    diagramSwapSites tabiaAlicePartyTransposeSites (partyWordParts.symm p,
      partyWordParts.symm p ∘ tabiaPartyPermutation true) =
        (partyWordParts.symm (p.1,p.2.2,p.2.2),partyWordParts.symm (p.1,p.2.1,p.2.1)) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem bob_swap_parts (p : PartyWordParts) :
    diagramSwapSites ∅ (partyWordParts.symm p,partyWordParts.symm p ∘ tabiaPartyPermutation true) =
        (partyWordParts.symm p,partyWordParts.symm (p.1,p.2.2,p.2.1)) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem sum_fixed_indicator {X : Type*} [Fintype X] [DecidableEq X]
    (P : X → Prop) [DecidablePred P] (x : X) :
    (∑ u : X, if u=x ∧ P u then (1 : ℕ) else 0) = if P x then 1 else 0 := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

private theorem sum_alice_color_pair {X H : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq H] (L : X → H) (r t : H × X) :
    (∑ p : X × X, if (L p.2,p.2)=r ∧ (L p.1,p.1)=t then (1 : ℕ) else 0) =
      if L r.2=r.1 ∧ L t.2=t.1 then 1 else 0 := by
  calc
    _ = ∑ p : X × X, if p=(t.2,r.2) ∧ (L p.2=r.1 ∧ L p.1=t.1) then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Prod.ext_iff]
      congr 1
      apply propext
      aesop
    _ = _ := sum_fixed_indicator _ _

private theorem sum_bob_color_pair {X H : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq H] (L : X → H) (r t : H × X) :
    (∑ p : X × X, if (L p.1,p.2)=r ∧ (L p.2,p.1)=t then (1 : ℕ) else 0) =
      if L t.2=r.1 ∧ L r.2=t.1 then 1 else 0 := by
  calc
    _ = ∑ p : X × X, if p=(t.2,r.2) ∧ (L p.1=r.1 ∧ L p.2=t.1) then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Prod.ext_iff]
      congr 1
      apply propext
      aesop
    _ = _ := sum_fixed_indicator _ _

/-- Alice's compressed swap counts the spectators common to the
row and column when each head equals its output color. -/
theorem tabia_alice_party_swap_count (r t : TabiaPartyOccupation) :
    tabiaPartyDiagram tabiaAlicePartyTransposeSites true r t =
      ∑ w : TabiaSpectatorWord,
        if tabiaAppendedHistogram w r.2=r.1 ∧ tabiaAppendedHistogram w t.2=t.1 then 1 else 0 := by
  unfold tabiaPartyDiagram
  rw [diagram_occupation_matrix_entry]
  calc
    _ = ∑ p : PartyWordParts,
        if (tabiaAppendedHistogram p.1 p.2.2,p.2.2)=r ∧
          (tabiaAppendedHistogram p.1 p.2.1,p.2.1)=t then 1 else 0 := by
      apply Fintype.sum_equiv partyWordParts
      intro c
      let p := partyWordParts c
      have h : partyWordParts.symm p=c := partyWordParts.symm_apply_apply c
      rw [← h]
      simp only [alice_swap_parts,party_grade_join,Equiv.apply_symm_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      exact sum_alice_color_pair (tabiaAppendedHistogram w) r t

/-- Bob's compressed swap counts the same spectators with the two
output colors exchanged between row and column. -/
theorem tabia_bob_party_swap_count (r t : TabiaPartyOccupation) :
    tabiaPartyDiagram ∅ true r t =
      ∑ w : TabiaSpectatorWord,
        if tabiaAppendedHistogram w t.2=r.1 ∧ tabiaAppendedHistogram w r.2=t.1 then 1 else 0 := by
  unfold tabiaPartyDiagram
  rw [diagram_occupation_matrix_entry]
  calc
    _ = ∑ p : PartyWordParts,
        if (tabiaAppendedHistogram p.1 p.2.1,p.2.2)=r ∧
          (tabiaAppendedHistogram p.1 p.2.2,p.2.1)=t then 1 else 0 := by
      apply Fintype.sum_equiv partyWordParts
      intro c
      let p := partyWordParts c
      have h : partyWordParts.symm p=c := partyWordParts.symm_apply_apply c
      rw [← h]
      simp only [bob_swap_parts,party_grade_join,Equiv.apply_symm_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      exact sum_bob_color_pair (tabiaAppendedHistogram w) r t

theorem tabia_bob_party_swap_is_output_transpose (r t : TabiaPartyOccupation) :
    tabiaPartyDiagram ∅ true r t =
      tabiaPartyDiagram tabiaAlicePartyTransposeSites true (r.1,t.2) (t.1,r.2) := by
  rw [tabia_bob_party_swap_count,tabia_alice_party_swap_count]


private def partyInputOutput : TabiaPartyWord ≃ ((Fin 12 → Fin 3) × Fin 3) where
  toFun w := (w ∘ tabiaPartyInput,w 12)
  invFun p i := if h : i.val<12 then p.1 ⟨i.val,h⟩ else p.2
  left_inv w := by funext i; fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      change (if h : i.val<12 then p.1 ⟨i.val,h⟩ else p.2)=p.1 i
      rw [dite_eq_left i.isLt]
    · rfl

private theorem party_input_output_grade (p : (Fin 12 → Fin 3) × Fin 3) :
    tabiaPartyGrade (partyInputOutput.symm p) = (diagramHistogram p.1,p.2) := by
  apply Prod.ext
  · apply congrArg diagramHistogram
    exact congrArg Prod.fst (partyInputOutput.apply_symm_apply p)
  · change (partyInputOutput (partyInputOutput.symm p)).2=p.2
    rw [partyInputOutput.apply_symm_apply]

private theorem party_grade_fiber_card (r : TabiaPartyOccupation) :
    Fintype.card {c : TabiaPartyWord // tabiaPartyGrade c=r} = tabiaCoreMultiplicity r.1 := by
  let e : {c : TabiaPartyWord // tabiaPartyGrade c=r} ≃ {w : TabiaInputWord // tabiaInputHistogram w=r.1} :=
    { toFun := fun c => ⟨(partyInputOutput c.val).1,congrArg Prod.fst c.property⟩
      invFun := fun w => ⟨partyInputOutput.symm (w.val,r.2),
        (party_input_output_grade (w.val,r.2)).trans (Prod.ext w.property rfl)⟩
      left_inv := by
        intro c
        apply Subtype.ext
        apply partyInputOutput.injective
        rw [partyInputOutput.apply_symm_apply]
        exact Prod.ext rfl (congrArg Prod.snd c.property).symm
      right_inv := by
        intro w
        apply Subtype.ext
        exact congrArg Prod.fst (partyInputOutput.apply_symm_apply (w.val,r.2)) }
  calc
    _ = Fintype.card {w : TabiaInputWord // tabiaInputHistogram w=r.1} := Fintype.card_congr e
    _ = _ := by
      rw [tabiaCoreMultiplicity,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]

/-- The identity term contributes precisely the number of words in an
occupation. This is independent of the transpose sites. -/
theorem tabia_party_identity_count (S : Finset TabiaPartySite) (r t : TabiaPartyOccupation) :
    tabiaPartyDiagram S false r t = if r=t then tabiaCoreMultiplicity r.1 else 0 := by
  unfold tabiaPartyDiagram
  rw [diagram_occupation_matrix_entry]
  have hp (c : TabiaPartyWord) :
      diagramSwapSites S (c,c ∘ tabiaPartyPermutation false)=(c,c) := by
    change diagramSwapSites S (c,c ∘ id)=(c,c)
    apply Prod.ext <;> funext i <;> simp [diagramSwapSites]
  simp only [hp]
  by_cases h : r=t
  · subst t
    simp only [eq_self,ite_true,and_self]
    rw [← party_grade_fiber_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun hc => h (hc.1.symm.trans hc.2))

private theorem color_count_as_sum {ι χ : Type*} [Fintype ι] [Fintype χ]
    [DecidableEq ι] [DecidableEq χ] (w : ι → χ) (i : χ) :
    wordColorCount w i = ∑ j, if w j=i then 1 else 0 := by
  rw [wordColorCount,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]

/-- Appending a head adds one to the count of its color. -/
theorem tabia_appended_histogram_count (w : TabiaSpectatorWord) (a i : Fin 3) :
    ((tabiaAppendedHistogram w a).val i).val = wordColorCount w i + if a=i then 1 else 0 := by
  change wordColorCount (fun j : Fin 12 => if h : j.val<11 then w ⟨j.val,h⟩ else a) i = _
  rw [color_count_as_sum,color_count_as_sum,Fin.sum_univ_castSucc]
  have hf (j : Fin 11) : (if h : (Fin.castSucc j).val<11 then w ⟨(Fin.castSucc j).val,h⟩ else a) = w j := by
    have h : (Fin.castSucc j).val<11 := j.isLt
    rw [dite_eq_left h]
    exact congrArg w (Fin.ext (Fin.val_castSucc j))
  simp only [hf,Fin.val_last,lt_self_iff_false,dite_false]

end WernerNPT.Tabia
