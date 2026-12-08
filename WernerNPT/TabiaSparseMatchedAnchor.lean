import WernerNPT.TabiaBalancedCoordinates
import WernerNPT.TabiaSparseOccupationMoment

namespace WernerNPT.Tabia

private theorem sum_indicator_on_nodup {α : Type*} [DecidableEq α]
    (f : α → ℤ) (xs : List α) (hx : xs.Nodup) (a : α) :
    (xs.map fun x => if x=a then f x else 0).sum = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    by_cases he : x=a
    · subst x
      simp [ih ht,hn]
    · simp [ih ht,he,Ne.symm he]

private theorem input_occupations_nodup : tabiaInputOccupations.Nodup := by
  apply List.Nodup.of_map tabiaOccupationOrder
  have h : (tabiaInputOccupations.map tabiaOccupationOrder).IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp h).imp fun hlt => ne_of_lt hlt

/-- A column supported on identical left and right occupations
for one pair of output labels. -/
def tabiaSparseMatchedAnchor (out : Fin 3 × Fin 3) (f : TabiaSymmetricInput → ℤ) :
    List (TabiaCoreBasis × ℤ) :=
  tabiaInputOccupations.map fun a => (((a,a),out),f a)

/-- Every occupation occurs once in the sparse enumeration, so
evaluating the list agrees with its physical coefficient. -/
theorem tabia_sparse_matched_anchor_entry (out : Fin 3 × Fin 3)
    (f : TabiaSymmetricInput → ℤ) (r : TabiaCoreBasis) :
    occupationSparseColumn (tabiaSparseMatchedAnchor out f) r =
      if r.1.1=r.1.2 ∧ r.2=out then f r.1.1 else 0 := by
  rcases r with ⟨⟨a,b⟩,o⟩
  unfold occupationSparseColumn tabiaSparseMatchedAnchor
  simp only [List.map_map,Function.comp_def,Prod.mk.injEq,Prod.fst,Prod.snd]
  by_cases hab : a=b
  · subst b
    by_cases ho : o=out
    · subst o
      simpa only [eq_self,and_self,and_true,tabia_mem_input_occupations,ite_true] using
        (sum_indicator_on_nodup f tabiaInputOccupations input_occupations_nodup a)
    · simp [ho,Ne.symm ho]
  · have hfalse (x : TabiaSymmetricInput) : ¬ (x=a ∧ x=b) := fun h => hab (h.1.symm.trans h.2)
    simp [hfalse,hab]

end WernerNPT.Tabia
