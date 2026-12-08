import WernerNPT.TabiaIntegerMargin

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- A finite congruence can be checked in batches of arbitrary row
numbers, with a separate intermediate product for each batch. -/
def tabiaCongruenceRowsCheck {n k : ℕ}
    (W T : Matrix (Fin n) (Fin n) ℤ) (row : Fin k → Fin n) (U : Matrix (Fin k) (Fin n) ℤ) :
    Bool :=
  let totalMass := ∑ i : Fin n, ∑ j : Fin n, |W i j|
  (List.finRange k).all fun a =>
    ((List.finRange n).all fun j => U a j == ∑ t, W (row a) t * T t j) &&
    (let entry (j : Fin n) := ∑ t, U a t * W j t
     let offDiagonal := ∑ j, if row a=j then 0 else |entry j|
     let rowMass := ∑ t, |W (row a) t|
     decide (rowMass * totalMass ≤ 2*(entry (row a)-offDiagonal)))

/-- An accepting batch proves the exact integer congruence inequality
on each selected row, with both matrix products checked. -/
theorem tabia_congruence_margin_of_row_check {n k : ℕ}
    (W T : Matrix (Fin n) (Fin n) ℤ) (row : Fin k → Fin n) (U : Matrix (Fin k) (Fin n) ℤ)
    (h : tabiaCongruenceRowsCheck W T row U = true) (a : Fin k) :
    let X := W*T*Wᵀ
    2*(X (row a) (row a) - ∑ j, if row a=j then 0 else |X (row a) j|) ≥
      (∑ t, |W (row a) t|) * (∑ i, ∑ t, |W i t|) := by
  have ha := (List.all_eq_true.mp h) a (List.mem_finRange a)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  have hp := ha.1
  have hm :
      (∑ t, |W (row a) t|) * (∑ i, ∑ t, |W i t|) ≤
        2*((∑ t, U a t * W (row a) t) -
          ∑ j, if row a=j then 0 else |∑ t, U a t * W j t|) := ha.2
  have hU (j : Fin n) : U a j = (W*T) (row a) j := by
    exact beq_iff_eq.mp (List.all_eq_true.mp hp j (List.mem_finRange j))
  have he (j : Fin n) : (∑ t, U a t * W j t) = (W*T*Wᵀ) (row a) j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun t _ => by rw [hU t, Matrix.transpose_apply])
  simpa only [he] using hm

/-- Combine the arithmetic conclusions of checked batches whose row
lists cover the entire finite balanced matrix. -/
theorem tabia_congruence_margin_of_cover {n : ℕ} {B : Type*}
    (W T : Matrix (Fin n) (Fin n) ℤ) (size : B → ℕ)
    (rows : ∀ b, Fin (size b) → Fin n)
    (U : ∀ b, Matrix (Fin (size b)) (Fin n) ℤ)
    (hChecked : ∀ b, tabiaCongruenceRowsCheck W T (rows b) (U b) = true)
    (hCover : ∀ i : Fin n, ∃ b a, rows b a=i) (i : Fin n) :
    let X := W*T*Wᵀ
    2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥ (∑ t, |W i t|)*(∑ j, ∑ t, |W j t|) := by
  obtain ⟨b,a,ha⟩ := hCover i
  subst i
  exact tabia_congruence_margin_of_row_check W T (rows b) (U b) (hChecked b) a

end WernerNPT.Tabia
