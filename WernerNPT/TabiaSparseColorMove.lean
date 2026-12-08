import WernerNPT.TabiaDominantWeightRows

open scoped BigOperators

namespace WernerNPT.Tabia

private def movedCount (s : TabiaSymmetricInput) (i j a : Fin 3) : ℕ :=
  (s.val a).val + (if i=a then 1 else 0) - (if j=a then 1 else 0)

private theorem moved_count_balance (s : TabiaSymmetricInput) (i j a : Fin 3)
    (hj : 0 < (s.val j).val) :
    movedCount s i j a + (if j=a then 1 else 0) =
      (s.val a).val + (if i=a then 1 else 0) := by
  unfold movedCount
  apply Nat.sub_add_cancel
  by_cases he : j=a
  · subst a
    simpa using Nat.succ_le_of_lt (lt_of_lt_of_le hj (Nat.le_add_right _ _))
  · simp [he]

/-- Move one site from its source color to its target color in the
actual occupation label. The source color must occur. -/
def tabiaMoveHistogram (s : TabiaSymmetricInput) (i j : Fin 3)
    (hj : 0 < (s.val j).val) : TabiaSymmetricInput := by
  have hsum : (∑ a : Fin 3, movedCount s i j a) = 12 := by
    have hs := Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) =>
      moved_count_balance s i j a hj)
    have hs0 := s.property
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq, Finset.mem_univ, ite_true, hs0] at hs
    omega
  exact ⟨fun a => ⟨movedCount s i j a, Nat.lt_succ_of_le (by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ a))⟩, hsum⟩

theorem tabia_move_histogram_balance (s : TabiaSymmetricInput) (i j a : Fin 3)
    (hj : 0 < (s.val j).val) :
    ((tabiaMoveHistogram s i j hj).val a).val + (if j=a then 1 else 0) =
      (s.val a).val + (if i=a then 1 else 0) :=
  moved_count_balance s i j a hj

/-- One physical color transition has at most one nonzero
occupation target. -/
theorem tabia_move_histogram_unique (s t : TabiaSymmetricInput) (i j : Fin 3)
    (hj : 0 < (s.val j).val) :
    (∀ a : Fin 3, (t.val a).val + (if j=a then 1 else 0) =
      (s.val a).val + (if i=a then 1 else 0)) ↔ t=tabiaMoveHistogram s i j hj := by
  constructor
  · intro h
    apply Subtype.ext
    funext a
    apply Fin.ext
    exact Nat.add_right_cancel ((h a).trans (tabia_move_histogram_balance s i j a hj).symm)
  · rintro rfl
    exact fun a => tabia_move_histogram_balance s i j a hj

/-- A nontrivial root move requires a site of the source color. -/
theorem tabia_move_histogram_source_pos (s t : TabiaSymmetricInput) (i j : Fin 3)
    (hij : i≠j)
    (hMove : ∀ a : Fin 3, (t.val a).val + (if j=a then 1 else 0) =
      (s.val a).val + (if i=a then 1 else 0)) :
    0 < (s.val j).val := by
  have h := hMove j
  simp [hij] at h
  omega

end WernerNPT.Tabia
