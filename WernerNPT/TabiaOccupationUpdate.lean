import WernerNPT.TabiaGroupedDiagram

open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ : Type*} [Fintype ι] [Fintype χ] [DecidableEq ι] [DecidableEq χ]

private theorem word_color_count_as_sum (x : ι → χ) (a : χ) :
    wordColorCount x a = ∑ k : ι, if x k=a then 1 else 0 := by
  classical
  rw [wordColorCount,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]

/-- Updating one site changes only its old and new color counts. -/
theorem word_color_count_update_add (x : ι → χ) (k : ι) (a b : χ) :
    wordColorCount (Function.update x k a) b + (if x k=b then 1 else 0) =
      wordColorCount x b + (if a=b then 1 else 0) := by
  classical
  let p (i : ι) : ℕ := if Function.update x k a i=b then 1 else 0
  let q (i : ι) : ℕ := if x i=b then 1 else 0
  have hp : (∑ i ∈ (Finset.univ : Finset ι).erase k, p i) + p k = ∑ i, p i :=
    Finset.sum_erase_add _ p (Finset.mem_univ k)
  have hq : (∑ i ∈ (Finset.univ : Finset ι).erase k, q i) + q k = ∑ i, q i :=
    Finset.sum_erase_add _ q (Finset.mem_univ k)
  have he : (∑ i ∈ (Finset.univ : Finset ι).erase k, p i) =
      ∑ i ∈ (Finset.univ : Finset ι).erase k, q i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [p,q,Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [word_color_count_as_sum,word_color_count_as_sum]
  change (∑ i, p i) + q k = (∑ i, q i) + (if a=b then 1 else 0)
  rw [← hp,← hq,he]
  simp [p,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- The condition that changing an output occurrence of (i) back to
(j) recovers the input histogram. -/
def OccupationMoves (source : FiniteHistogram χ (Fintype.card ι))
    (x : ι → χ) (i j : χ) : Prop :=
  ∀ a, wordColorCount x a + (if j=a then 1 else 0) =
    (source.val a).val + (if i=a then 1 else 0)

private instance (source : FiniteHistogram χ (Fintype.card ι))
    (x : ι → χ) (i j : χ) : Decidable (OccupationMoves source x i j) := by
  unfold OccupationMoves
  infer_instance

/-- The adjoint site update is compatible with any word having the
prescribed target occupation. -/
theorem histogram_update_eq_source_iff
    (source : FiniteHistogram χ (Fintype.card ι))
    (x : ι → χ) (i j : χ) (k : ι) (hk : x k=i) :
    diagramHistogram (Function.update x k j)=source ↔ OccupationMoves source x i j := by
  constructor
  · intro h a
    have ha := congrArg
      (fun t : FiniteHistogram χ (Fintype.card ι) => (t.val a).val) h
    have hc := word_color_count_update_add x k j a
    change wordColorCount (Function.update x k j) a=(source.val a).val at ha
    rw [hk,ha] at hc
    exact hc.symm
  · intro h
    apply Subtype.ext
    funext a
    apply Fin.ext
    change wordColorCount (Function.update x k j) a=(source.val a).val
    have hc := word_color_count_update_add x k j a
    rw [hk,h a] at hc
    exact Nat.add_right_cancel hc

/-- In the unnormalized occupation basis, raising from color (j)
to color (i) contributes one for each occurrence of (i) in the
output word. The same test covers impossible moves with zero. -/
theorem occupation_raising_entry
    (source : FiniteHistogram χ (Fintype.card ι)) (x : ι → χ) (i j : χ) :
    (∑ k : ι, if x k=i ∧ diagramHistogram (Function.update x k j)=source then 1 else 0) =
      if OccupationMoves source x i j then wordColorCount x i else 0 := by
  classical
  by_cases h : OccupationMoves source x i j
  · rw [if_pos h,word_color_count_as_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : x k=i
    · simp [hk,(histogram_update_eq_source_iff source x i j k hk).mpr h]
    · simp [hk]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : x k=i
    · have hb : diagramHistogram (Function.update x k j)≠source :=
        fun he => h ((histogram_update_eq_source_iff source x i j k hk).mp he)
      simp [hk,hb]
    · simp [hk]

theorem occupation_raising_multiplier
    (source : FiniteHistogram χ (Fintype.card ι)) (x : ι → χ) (i j : χ) (hij : i≠j)
    (h : OccupationMoves source x i j) :
    wordColorCount x i=(source.val i).val+1 := by
  have hi := h i
  simpa [Ne.symm hij] using hi

end WernerNPT.Tabia
