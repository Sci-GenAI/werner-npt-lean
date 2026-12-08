import WernerNPT.TabiaBalancedPhysicalEntries
import WernerNPT.TabiaBalancedDyadicMatrix
import WernerNPT.TabiaIntegerRounding

open Matrix

namespace WernerNPT.Tabia

private def balancedEntryDenominator (test : Fin 3) (r t : Bool × Fin 716) : ℤ :=
  (tabiaBalancedTestDenominator test : ℤ) *
    2^tabiaBalancedDyadicExponent r * 2^tabiaBalancedDyadicExponent t

/-- Compute a column of rounded integer certificate entries directly
from the physical diagrams and the fixed dyadic scaling. -/
def tabiaRoundedPhysicalColumn (test : Fin 3) (j : Fin 1432) : Fin 1432 → ℤ :=
  let t := tabiaBalancedUnflatten j
  let col := tabiaPhysicalBalancedNumeratorColumn test t
  fun i =>
    let r := tabiaBalancedUnflatten i
    tabiaRoundRational (col r*2^50) (balancedEntryDenominator test r t)

set_option maxRecDepth 10000 in
theorem tabia_rounded_physical_column_error (test : Fin 3) (i j : Fin 1432) :
    ‖tabiaExactBalancedDyadicTest test i j - (tabiaRoundedPhysicalColumn test j i : ℂ)‖ ≤ 1/2 := by
  let r := tabiaBalancedUnflatten i
  let t := tabiaBalancedUnflatten j
  let a := tabiaMatchedAssemblyMatrix test (tabiaBalancedMatchedIndex r) (tabiaBalancedMatchedIndex t)
  let q := balancedEntryDenominator test r t
  have hDen : (0:ℤ)<(tabiaBalancedTestDenominator test : ℤ) := by
    exact_mod_cast tabia_balanced_test_denominator_pos test
  have hPos : 0<q := by
    unfold q balancedEntryDenominator
    positivity
  have he := tabia_round_rational_error (a*2^50) q hPos
  simpa only [tabiaExactBalancedDyadicTest, Matrix.of_apply, tabiaRoundedPhysicalColumn,
    tabia_physical_balanced_numerator_entry, tabiaBalancedMatchedIndex, r, t, a, q, balancedEntryDenominator,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] using he

/-- Exact entry comparison is independent across columns of the
stored integer certificate. -/
def tabiaCheckRoundedPhysicalColumn (test : Fin 3)
    (T : Matrix (Fin 1432) (Fin 1432) ℤ) (j : Fin 1432) : Bool :=
  let col := tabiaRoundedPhysicalColumn test j
  (List.finRange 1432).all fun i => T i j == col i

theorem tabia_rounded_physical_error_of_column_check (test : Fin 3)
    (T : Matrix (Fin 1432) (Fin 1432) ℤ) (j : Fin 1432)
    (h : tabiaCheckRoundedPhysicalColumn test T j = true) (i : Fin 1432) :
    ‖tabiaExactBalancedDyadicTest test i j - (T i j : ℂ)‖ ≤ 1/2 := by
  have hEntry : T i j=tabiaRoundedPhysicalColumn test j i :=
    beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
  rw [hEntry]
  exact tabia_rounded_physical_column_error test i j

end WernerNPT.Tabia
