import WernerNPT.TabiaAnchorTableLookup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators

namespace WernerNPT.Tabia

private def lookupAnchorTerm (terms : List (ℕ × ℤ)) (j : ℕ) : ℤ :=
  (terms.map fun x => if x.1=j then x.2 else 0).sum

private theorem sum_lookup_anchor_term {n : ℕ} (f : ℕ → ℤ)
    (hzero : ∀ j, ¬ j<n → f j=0) (terms : List (ℕ × ℤ)) :
    (∑ j : Fin n, f j.val * lookupAnchorTerm terms j.val) =
      (terms.map fun x => f x.1*x.2).sum := by
  induction terms with
  | nil => simp [lookupAnchorTerm]
  | cons x xs ih =>
    have hhead :
        (∑ i : Fin n, if x.1=i.val then f i.val*x.2 else 0) = f x.1*x.2 := by
      by_cases hx : x.1<n
      · let j : Fin n := ⟨x.1,hx⟩
        have hi (i : Fin n) : x.1=i.val ↔ i=j :=
          ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩
        simp only [hi,Finset.sum_ite_eq',Finset.mem_univ,ite_true,j]
      · have hi (i : Fin n) : x.1≠i.val := fun h => hx (h.symm ▸ i.isLt)
        simp [hi,hzero _ hx]
    simp only [lookupAnchorTerm,List.map_cons,List.sum_cons] at ih ⊢
    simp_rw [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
    rw [hhead,ih]

/-- The sparse table theorem implies the zero equation when each
row is read as a dense sum over all 398 diagram indices. -/
theorem tabia_anchor_table_dense_weighted_zero (c : Fin 2) (i : Fin 716) :
    (∑ d : TabiaDiagram, (tabiaDefectNumerator d+tabiaCrossNumerator d) *
      tabiaAnchorTableEntry c i d) = 0 := by
  simp_rw [← tabia_anchor_coefficient_fast_eq]
  change (∑ d : Fin 398, tabiaAnchorCoefficientFast d.val *
    lookupAnchorTerm (tabiaAnchorRowEntries c i) d.val) = 0
  have hzero (j : ℕ) (hj : ¬ j<398) : tabiaAnchorCoefficientFast j=0 := by
    unfold tabiaAnchorCoefficientFast
    rw [ite_eq_right hj]
  rw [sum_lookup_anchor_term tabiaAnchorCoefficientFast hzero]
  exact tabia_anchor_row_entries_zero c i

end WernerNPT.Tabia
