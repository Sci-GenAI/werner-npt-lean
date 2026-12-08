import WernerNPT.TabiaGroupedDiagram

open scoped BigOperators

namespace WernerNPT.Tabia

variable {χ : Type*} [Fintype χ] [DecidableEq χ]

/-- For the qutrit pairing diagrams there is a single negative
crossing edge group. Its occupation is forced once the positive
histograms and the target weight are fixed. -/
def inferNegativeCross (positive target : χ → ℕ) (n : ℕ) :
    Option (FiniteHistogram χ n) :=
  if h : (∀ a, target a ≤ positive a) ∧ (∑ a, (positive a-target a))=n then
    some ⟨fun a => ⟨positive a-target a,Nat.lt_succ_of_le (by
      rw [← h.2]
      exact Finset.single_le_sum (fun x _ => Nat.zero_le (positive x-target x))
        (Finset.mem_univ a))⟩,h.2⟩
  else none

/-- The lookup succeeds exactly at the unique admissible negative
histogram. -/
theorem inferNegativeCross_eq_some_iff (positive target : χ → ℕ) (n : ℕ)
    (hist : FiniteHistogram χ n) :
    inferNegativeCross positive target n=some hist ↔
      ∀ a, positive a=(hist.val a).val+target a := by
  constructor
  · intro h a
    unfold inferNegativeCross at h
    split at h
    next hGood =>
      have he := congrArg (fun q : Option (FiniteHistogram χ n) =>
        q.map (fun v => (v.val a).val)) h
      simp only [Option.map_some,Option.some.injEq] at he
      rw [← he,Nat.sub_add_cancel (hGood.1 a)]
    next hBad => simp at h
  · intro h
    have he (a : χ) : positive a-target a=(hist.val a).val := by
      rw [h a,Nat.add_sub_cancel]
    have hGood : (∀ a, target a ≤ positive a) ∧ (∑ a, (positive a-target a))=n := by
      refine ⟨fun a => ?_,?_⟩
      · rw [h a]
        exact Nat.le_add_left _ _
      · simp_rw [he]
        exact hist.property
    unfold inferNegativeCross
    rw [dif_pos hGood]
    congr 1
    exact Subtype.ext (funext fun a => Fin.ext (he a))

/-- A sum over the negative crossing histogram can be replaced by
one lookup in the feasible case and zero otherwise. -/
theorem sum_inferred_negative_cross {R : Type*} [AddCommMonoid R]
    (positive target : χ → ℕ) (n : ℕ) (f : FiniteHistogram χ n → R) :
    (∑ h : FiniteHistogram χ n,
        (if ∀ a, positive a=(h.val a).val+target a then f h else 0)) =
      (inferNegativeCross positive target n).elim 0 f := by
  classical
  cases he : inferNegativeCross positive target n with
  | none =>
      simp only [Option.elim_none]
      apply Finset.sum_eq_zero
      intro h _
      have hz : ¬∀ a, positive a=(h.val a).val+target a := by
        intro hh
        have hh' := (inferNegativeCross_eq_some_iff positive target n h).mpr hh
        rw [he] at hh'
        contradiction
      simp [hz]
  | some h =>
      simp only [Option.elim_some]
      simp_rw [← inferNegativeCross_eq_some_iff,he,Option.some.injEq]
      simp

end WernerNPT.Tabia
