import WernerNPT.TabiaQutritMatrix
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace WernerNPT.Tabia

abbrev TabiaInputWord := Fin 12 → Fin 3
abbrev TabiaOutputColors := Fin 3 × Fin 3
abbrev TabiaPhysicalWord := (TabiaInputWord × TabiaInputWord) × TabiaOutputColors

def tabiaAliceSite (a : Fin 12) : TabiaSite := ⟨a.val,by omega⟩

def tabiaBobSite (a : Fin 12) : TabiaSite := ⟨12+a.val,by omega⟩

def tabiaSplitPhysicalWord (w : TabiaSite → Fin 3) : TabiaPhysicalWord :=
  ((w ∘ tabiaAliceSite,w ∘ tabiaBobSite),(w 24,w 25))

def tabiaJoinPhysicalWord (w : TabiaPhysicalWord) (i : TabiaSite) : Fin 3 :=
  if ha : i.val < 12 then w.1.1 ⟨i.val,ha⟩
  else if hb : i.val < 24 then w.1.2 ⟨i.val - 12,by omega⟩
  else if i.val=24 then w.2.1 else w.2.2

/-- Separate the two physical input words and the two output colors. -/
def tabiaWordCoordinates : (TabiaSite → Fin 3) ≃ TabiaPhysicalWord where
  toFun := tabiaSplitPhysicalWord
  invFun := tabiaJoinPhysicalWord
  left_inv w := by
    funext i
    unfold tabiaJoinPhysicalWord tabiaSplitPhysicalWord
    by_cases ha : i.val<12
    · simp [ha,tabiaAliceSite,Function.comp_apply]
    · by_cases hb : i.val<24
      · have hi : tabiaBobSite ⟨i.val-12,by omega⟩=i :=
          Fin.ext (by change 12+(i.val-12)=i.val; omega)
        simp [ha,hb,hi,Function.comp_apply]
      · by_cases hc : i.val=24
        · have hi : (24 : TabiaSite)=i := Fin.ext hc.symm
          simp [ha,hb,hc,hi]
        · have hi : (25 : TabiaSite)=i := Fin.ext (by change 25=i.val; omega)
          simp [ha,hb,hc,hi]
  right_inv w := by
    apply Prod.ext
    · apply Prod.ext <;> funext i
      · have hi : (tabiaAliceSite i).val<12 := i.isLt
        simp [tabiaSplitPhysicalWord,tabiaJoinPhysicalWord,Function.comp_apply,hi,tabiaAliceSite]
      · have hi : ¬ (tabiaBobSite i).val<12 := by change ¬12+i.val<12; omega
        have hj : (tabiaBobSite i).val<24 := by change 12+i.val<24; omega
        have he : (⟨(tabiaBobSite i).val-12,by omega⟩ : Fin 12)=i := by
          apply Fin.ext
          change 12+i.val-12=i.val
          omega
        simp [tabiaSplitPhysicalWord,tabiaJoinPhysicalWord,Function.comp_apply,hi,hj,he]
    · rfl

theorem tabia_group_zero_iff (i : TabiaSite) : tabiaSiteGroup i=0 ↔ i.val<12 := by
  unfold tabiaSiteGroup
  by_cases h₀ : i.val<12 <;> by_cases h₁ : i.val<24 <;> by_cases h₂ : i.val=24 <;>
    simp [h₀,h₁,h₂]

theorem tabia_group_one_iff (i : TabiaSite) : tabiaSiteGroup i=1 ↔ 12≤i.val ∧ i.val<24 := by
  unfold tabiaSiteGroup
  by_cases h₀ : i.val<12 <;> by_cases h₁ : i.val<24 <;> by_cases h₂ : i.val=24 <;>
    simp [h₀,h₁,h₂] <;> omega

theorem tabia_group_two_iff (i : TabiaSite) : tabiaSiteGroup i=2 ↔ i=24 := by
  fin_cases i <;> decide +kernel

theorem tabia_group_three_iff (i : TabiaSite) : tabiaSiteGroup i=3 ↔ i=25 := by
  fin_cases i <;> decide +kernel

private theorem grouped_occupation_card (w : TabiaSite → Fin 3) (g : Fin 4) (a : Fin 3) :
    groupedWordOccupation tabiaSiteGroup w g a =
      Fintype.card {i : TabiaSite // tabiaSiteGroup i = g ∧ w i=a} := by
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  rfl

theorem tabia_alice_occupation (w : TabiaSite → Fin 3) (a : Fin 3) :
    groupedWordOccupation tabiaSiteGroup w 0 a = wordColorCount (w ∘ tabiaAliceSite) a := by
  rw [grouped_occupation_card]
  apply Fintype.card_congr
  refine
    { toFun := fun i => ⟨⟨i.val.val,(tabia_group_zero_iff i.val).1 i.property.1⟩,i.property.2⟩
      invFun := fun i => ⟨tabiaAliceSite i.val,
        ⟨(tabia_group_zero_iff _).2 i.val.isLt,i.property⟩⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }

theorem tabia_bob_occupation (w : TabiaSite → Fin 3) (a : Fin 3) :
    groupedWordOccupation tabiaSiteGroup w 1 a = wordColorCount (w ∘ tabiaBobSite) a := by
  rw [grouped_occupation_card]
  let dst (i : {i : TabiaSite // tabiaSiteGroup i=1 ∧ w i=a}) : Fin 12 :=
    ⟨i.val.val-12,by
      have hi := (tabia_group_one_iff i.val).1 i.property.1
      omega⟩
  have hd (i : {i : TabiaSite // tabiaSiteGroup i=1 ∧ w i=a}) : tabiaBobSite (dst i)=i.val := by
    apply Fin.ext
    have hi := (tabia_group_one_iff i.val).1 i.property.1
    change 12+(i.val.val-12)=i.val.val
    omega
  apply Fintype.card_congr
  refine
    { toFun := fun i => ⟨dst i,by simpa [Function.comp_apply,hd] using i.property.2⟩
      invFun := fun i => ⟨tabiaBobSite i.val,⟨(tabia_group_one_iff _).2 (by
        change 12≤12+i.val.val ∧ 12+i.val.val<24; omega),i.property⟩⟩
      left_inv := fun i => Subtype.ext (hd i)
      right_inv := fun i => Subtype.ext (Fin.ext (by change 12+i.val.val-12=i.val.val; omega)) }

theorem tabia_output_occupation_two (w : TabiaSite → Fin 3) (a : Fin 3) :
    groupedWordOccupation tabiaSiteGroup w 2 a = if w 24=a then 1 else 0 := by
  unfold groupedWordOccupation
  simp only [tabia_group_two_iff]
  calc
    _ = ∑ i : TabiaSite, if i=24 then (if w 24=a then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i=24 <;> simp [hi]
    _ = _ := by simp

theorem tabia_output_occupation_three (w : TabiaSite → Fin 3) (a : Fin 3) :
    groupedWordOccupation tabiaSiteGroup w 3 a = if w 25=a then 1 else 0 := by
  unfold groupedWordOccupation
  simp only [tabia_group_three_iff]
  calc
    _ = ∑ i : TabiaSite, if i=25 then (if w 25=a then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i=25 <;> simp [hi]
    _ = _ := by simp

def tabiaPhysicalGrade (w : TabiaPhysicalWord) : TabiaCoreBasis :=
  ((diagramHistogram w.1.1,diagramHistogram w.1.2),w.2)

/-- Computing the occupation of a raw word through its physical
input and output coordinates gives the diagram occupation profile. -/
theorem tabia_grouped_word_eq_physical_grade (w : TabiaSite → Fin 3) :
    groupedWordOccupation tabiaSiteGroup w =
      tabiaCoreOccupation (tabiaPhysicalGrade (tabiaWordCoordinates w)) := by
  funext g a
  fin_cases g
  · exact tabia_alice_occupation w a
  · exact tabia_bob_occupation w a
  · exact tabia_output_occupation_two w a
  · exact tabia_output_occupation_three w a

theorem tabia_core_occupation_injective : Function.Injective tabiaCoreOccupation := by
  rintro ⟨⟨a,b⟩,x,y⟩ ⟨⟨a',b'⟩,x',y'⟩ h
  have hAt (g : Fin 4) (k : Fin 3) := congrFun (congrFun h g) k
  refine Prod.ext (Prod.ext (Subtype.ext (funext fun k => Fin.ext ?_))
    (Subtype.ext (funext fun k => Fin.ext ?_))) (Prod.ext ?_ ?_)
  · exact hAt 0 k
  · exact hAt 1 k
  · have hx := hAt 2 x
    change (if x=x then 1 else 0)=(if x'=x then 1 else 0) at hx
    by_contra hne
    simp [Ne.symm hne] at hx
  · have hy := hAt 3 y
    change (if y=y then 1 else 0)=(if y'=y then 1 else 0) at hy
    by_contra hne
    simp [Ne.symm hne] at hy

end WernerNPT.Tabia
