import WernerNPT.TabiaQutritHistogramEnumeration
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

open scoped BigOperators

namespace WernerNPT.Tabia

/-- Explicit finite enumeration used by the integer evaluator. -/
def qutritHistogramList (n : ℕ) : List (FiniteHistogram (Fin 3) n) :=
  ((List.finRange (n+1)).product (List.finRange (n+1))).filterMap fun p =>
    if h : p.1.val+p.2.val≤n then some (qutritHistogramFromPair ⟨p,h⟩) else none

theorem qutrit_histogram_list_nodup (n : ℕ) : (qutritHistogramList n).Nodup := by
  unfold qutritHistogramList
  apply List.Nodup.filterMap
  · intro a b h ha hb
    change h ∈ (if ha' : a.1.val+a.2.val≤n then
      some (qutritHistogramFromPair ⟨a,ha'⟩) else none) at ha
    change h ∈ (if hb' : b.1.val+b.2.val≤n then
      some (qutritHistogramFromPair ⟨b,hb'⟩) else none) at hb
    by_cases ha' : a.1.val+a.2.val≤n <;> by_cases hb' : b.1.val+b.2.val≤n
    · simp only [dif_pos ha',dif_pos hb',Option.mem_some] at ha hb
      have hEq := (qutritHistogramPairEquiv n).symm.injective (ha.trans hb.symm)
      exact congrArg Subtype.val hEq
    · simp [hb'] at hb
    · simp [ha'] at ha
    · simp [hb'] at hb
  · exact (List.nodup_finRange _).product (List.nodup_finRange _)

theorem qutrit_mem_histogram_list (n : ℕ) (h : FiniteHistogram (Fin 3) n) :
    h ∈ qutritHistogramList n := by
  let p := qutritHistogramToPair h
  unfold qutritHistogramList
  apply List.mem_filterMap.mpr
  refine ⟨p.val,?_,?_⟩
  · simp [List.product]
  · have he : qutritHistogramFromPair p=h := (qutritHistogramPairEquiv n).left_inv h
    simpa only [dif_pos p.property] using congrArg some he

theorem qutrit_histogram_list_sum {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : FiniteHistogram (Fin 3) n → R) :
    ((qutritHistogramList n).map f).sum=∑ h, f h := by
  classical
  rw [← List.sum_toFinset _ (qutrit_histogram_list_nodup n)]
  have he : (qutritHistogramList n).toFinset=Finset.univ := by
    ext h
    simp [qutrit_mem_histogram_list]
  rw [he]

/-- Traverse a family of histogram groups in order, with one
choice per group. The empty group family has one empty table. -/
def qutritHistogramTables : ∀ {n : ℕ} (size : Fin n → ℕ),
    List ((i : Fin n) → FiniteHistogram (Fin 3) (size i))
  | 0,_ => [fun i => Fin.elim0 i]
  | _+1,size => (qutritHistogramList (size 0)).flatMap fun h =>
      (qutritHistogramTables (fun i => size i.succ)).map fun tail => Fin.cons h tail

private theorem histogram_sum_flatMap {R α : Type*} [AddMonoid R]
    (l : List α) (g : α → List R) :
    (l.flatMap g).sum=(l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons,List.sum_append,ih]

/-- The executable enumeration has exactly the same weighted sum
as the dependent product of group histograms. -/
theorem qutrit_histogram_tables_sum {R : Type*} [AddCommMonoid R] {n : ℕ}
    (size : Fin n → ℕ) (f : ((i : Fin n) → FiniteHistogram (Fin 3) (size i)) → R) :
    ((qutritHistogramTables size).map f).sum=∑ h, f h := by
  cases n with
  | zero =>
    haveI : Unique ((i : Fin 0) → FiniteHistogram (Fin 3) (size i)) :=
      ⟨⟨fun i => Fin.elim0 i⟩,fun x => funext fun i => Fin.elim0 i⟩
    simp [qutritHistogramTables]
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n =>
    have ih (f' : ((i : Fin n) → FiniteHistogram (Fin 3) (size i.succ)) → R) :=
      qutrit_histogram_tables_sum (fun i => size i.succ) f'
    rw [qutritHistogramTables]
    rw [List.map_flatMap,histogram_sum_flatMap]
    simp only [List.map_map,Function.comp_def,ih]
    rw [qutrit_histogram_list_sum]
    rw [← Fintype.sum_prod_type
      (fun p : FiniteHistogram (Fin 3) (size 0) ×
        ((i : Fin n) → FiniteHistogram (Fin 3) (size i.succ)) => f (Fin.cons p.1 p.2))]
    exact Fintype.sum_equiv
      (Fin.consEquiv (fun i : Fin (n+1) => FiniteHistogram (Fin 3) (size i))) _ _ (fun _ => rfl)

end WernerNPT.Tabia
