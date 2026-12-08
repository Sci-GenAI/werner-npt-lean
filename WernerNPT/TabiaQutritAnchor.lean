import WernerNPT.TabiaWeightedAnchor
import WernerNPT.TabiaConcreteAnchorColumns
import Mathlib.Data.Nat.Factorial.BigOperators

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

abbrev TabiaOccupation12 := FiniteHistogram (Fin 3) 12
abbrev TabiaFlaggedInput := Bool × TabiaOccupation12
abbrev TabiaFlaggedIndex := (TabiaFlaggedInput × TabiaFlaggedInput) × FixedWernerPair

theorem tabia_occupation_twelve_dimension :
    Fintype.card TabiaOccupation12=91 := by decide +kernel

/-- The squared norm of the word sum for one occupation. -/
def tabiaOccupationMultiplicity (a : TabiaOccupation12) : ℕ :=
  Nat.factorial 12 / (∏ i : Fin 3, ((a.val i).val).factorial)

theorem tabia_occupation_multiplicity_positive (a : TabiaOccupation12) :
    0 < tabiaOccupationMultiplicity a := by
  let f (i : Fin 3) := (a.val i).val
  have hf : (∑ i, f i) = 12 := a.property
  have hd := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (Fin 3)) f
  rw [hf] at hd
  exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd)
    (Nat.prod_factorial_pos Finset.univ f)

noncomputable def tabiaAnchorWeight (a : TabiaFlaggedInput) : ℝ :=
  tabiaOccupationMultiplicity a.2

noncomputable def tabiaKernelAnchor : TabiaFlaggedInput × TabiaFlaggedInput → ℂ :=
  occupationAnchor (fun a => (tabiaAnchorWeight a)⁻¹)

noncomputable def tabiaCompletionColumns : Matrix TabiaFlaggedIndex FixedWernerPair ℂ :=
  faisalColumns (star (occupationAnchor tabiaAnchorWeight))

theorem tabia_concrete_anchor_pairing :
    tabiaCompletionColumnsᴴ *
        (faisalColumns (star tabiaKernelAnchor) : Matrix TabiaFlaggedIndex FixedWernerPair ℂ) =
      (182 : ℝ) • (1 : Matrix FixedWernerPair FixedWernerPair ℂ) := by
  have h (a : TabiaFlaggedInput) : tabiaAnchorWeight a ≠ 0 := by
    change (tabiaOccupationMultiplicity a.2 : ℝ) ≠ 0
    exact_mod_cast (tabia_occupation_multiplicity_positive a.2).ne'
  have hcard : Fintype.card TabiaFlaggedInput = 182 := by
    simp [Fintype.card_prod,tabia_occupation_twelve_dimension]
  simpa only [tabiaCompletionColumns,tabiaKernelAnchor,hcard,Nat.cast_ofNat] using
    (occupation_anchor_pairing (n := FixedWernerPair) tabiaAnchorWeight h)

/-- Embed the matched flag basis in the two physical input flags. -/
def tabiaMatchedToFlagged (r : TabiaMatchedBasis) : TabiaFlaggedIndex :=
  (((r.1,r.2.1.1),(r.1,r.2.1.2)),r.2.2)

/-- The completion used to remove the defect kernel restricts to the
columns obtained by counting the physical anchor diagram. -/
theorem tabia_completion_columns_on_matched :
    tabiaCompletionColumns.submatrix tabiaMatchedToFlagged id =
      tabiaMatchedAnchorColumns := by
  ext r o
  rcases r with ⟨f,⟨⟨a,b⟩,c⟩⟩
  simp only [tabiaCompletionColumns,tabiaMatchedAnchorColumns,tabiaMatchedToFlagged,
    tabiaCoreAnchorColumns,Matrix.submatrix_apply,id_eq,Matrix.of_apply,
    faisalColumns,Pi.star_apply,occupationAnchor,Prod.mk.injEq,eq_self,true_and]
  by_cases h : a=b <;> by_cases hc : c=o <;>
    simp only [h,hc,ite_true,ite_false,true_and,false_and,and_false,star_zero,
      tabiaAnchorWeight,tabia_core_multiplicity_formula,tabiaOccupationMultiplicity,
      Complex.ofReal_natCast,star_natCast]

/-- The matched sector of the physical completion is the Gram
operator of the same columns used in the paired-anchor reduction. -/
theorem tabia_matched_completion_diagram :
    ((tabiaCoreDiagram 24).map (fun x : ℕ => (x : ℂ))).submatrix
        (Prod.snd : TabiaMatchedBasis → TabiaCoreBasis) Prod.snd =
      (tabiaCompletionColumns.submatrix tabiaMatchedToFlagged id) *
        (tabiaCompletionColumns.submatrix tabiaMatchedToFlagged id)ᴴ := by
  rw [tabia_completion_columns_on_matched,tabia_matched_anchor_diagram_eq_columns]

end WernerNPT.Tabia
