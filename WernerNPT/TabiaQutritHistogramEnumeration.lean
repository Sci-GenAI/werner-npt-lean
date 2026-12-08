import WernerNPT.TabiaGroupedDiagram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

namespace WernerNPT.Tabia

/-- The first two counts determine the third in a three-color
histogram. Only pairs within the triangular bound are visited. -/
abbrev QutritHistogramPair (n : ℕ) :=
  {p : Fin (n+1) × Fin (n+1) // p.1.val+p.2.val≤n}

def qutritHistogramFromPair {n : ℕ} (p : QutritHistogramPair n) :
    FiniteHistogram (Fin 3) n := by
  let tail : Fin (n+1) := ⟨n-p.val.1.val-p.val.2.val,by omega⟩
  let f (i : Fin 3) := if i=0 then p.val.1 else if i=1 then p.val.2 else tail
  refine ⟨f,?_⟩
  have hp := p.property
  rw [Fin.sum_univ_three]
  change p.val.1.val+p.val.2.val+(n-p.val.1.val-p.val.2.val)=n
  omega

def qutritHistogramToPair {n : ℕ} (h : FiniteHistogram (Fin 3) n) :
    QutritHistogramPair n := by
  refine ⟨(h.val 0,h.val 1),?_⟩
  change (h.val 0).val+(h.val 1).val≤n
  have he := h.property
  rw [Fin.sum_univ_three] at he
  omega

/-- The finite enumeration uses precisely the occupation histograms
of the grouped-diagram formula. -/
def qutritHistogramPairEquiv (n : ℕ) :
    FiniteHistogram (Fin 3) n ≃ QutritHistogramPair n where
  toFun := qutritHistogramToPair
  invFun := qutritHistogramFromPair
  left_inv h := by
    apply Subtype.ext
    funext a
    apply Fin.ext
    have he := h.property
    rw [Fin.sum_univ_three] at he
    fin_cases a
    · rfl
    · rfl
    · change n-(h.val 0).val-(h.val 1).val=(h.val 2).val
      omega
  right_inv p := by
    apply Subtype.ext
    rfl

/-- Replace a sum over all bounded color functions by a finite
triangular double sum over two natural counts. -/
theorem qutrit_histogram_sum_as_pairs {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : FiniteHistogram (Fin 3) n → R) :
    (∑ h, f h) = ∑ p : QutritHistogramPair n, f (qutritHistogramFromPair p) := by
  apply Fintype.sum_equiv (qutritHistogramPairEquiv n)
  intro h
  exact congrArg f ((qutritHistogramPairEquiv n).symm_apply_apply h).symm

/-- A zero-size group contributes the unique all-zero profile. -/
theorem qutrit_histogram_zero_subsingleton : Subsingleton (FiniteHistogram (Fin 3) 0) :=
  ⟨fun x y => Subtype.ext (funext fun a => Fin.ext (by
    have hx := (x.val a).isLt
    have hy := (y.val a).isLt
    omega))⟩

end WernerNPT.Tabia
