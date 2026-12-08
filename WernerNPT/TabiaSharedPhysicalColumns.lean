import WernerNPT.TabiaRoundedPhysicalTest
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

private def denominator (test : Fin 3) (r t : Bool × Fin 716) : ℤ :=
  (tabiaBalancedTestDenominator test : ℤ) *
    2^tabiaBalancedDyadicExponent r * 2^tabiaBalancedDyadicExponent t

def tabiaCheckSharedPhysicalColumn
    (test : Fin 3) (T : Matrix (Fin 1432) (Fin 1432) ℤ) (g : Bool) (k : Fin 716)
    (column : Vector (Fin 716 → ℤ) 398) : Bool :=
  (List.finRange 1432).all fun i =>
    let r := tabiaBalancedUnflatten i
    let q := denominator test r (g,k)
    T i (tabiaBalancedFlatIndex (g,k)) ==
      tabiaRoundRational (tabiaPhysicalBalancedNumeratorOfPrepared test g column r * 2^50) q

theorem tabia_check_shared_physical_column_eq
    (test : Fin 3) (T : Matrix (Fin 1432) (Fin 1432) ℤ) (g : Bool) (k : Fin 716) :
    tabiaCheckSharedPhysicalColumn test T g k (tabiaPreparePhysicalBalancedColumn k) =
    tabiaCheckRoundedPhysicalColumn test T (tabiaBalancedFlatIndex (g,k)) := by
  simp only [tabiaCheckSharedPhysicalColumn,tabiaCheckRoundedPhysicalColumn,tabiaRoundedPhysicalColumn,
    tabia_balanced_unflatten_flatten,tabiaPhysicalBalancedNumeratorColumn]
  rfl

/-- In the batch checker one prepared set of physical occupation
counts is shared by all six columns at a core coordinate. -/
def tabiaCheckSharedPhysicalColumns (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ)
    (k : Fin 716) : Bool :=
  let column := tabiaPreparePhysicalBalancedColumn k
  (List.finRange 3).all fun test =>
    tabiaCheckSharedPhysicalColumn test (T test) false k column &&
      tabiaCheckSharedPhysicalColumn test (T test) true k column

private theorem flatten_unflatten (i : Fin 1432) :
    tabiaBalancedFlatIndex (tabiaBalancedUnflatten i) = i := by
  apply Fin.ext
  have h := i.isLt
  by_cases hi : 716 ≤ i.val
  · simp only [tabiaBalancedFlatIndex,tabiaBalancedUnflatten,hi,decide_true,
      ite_true]
    omega
  · simp only [tabiaBalancedFlatIndex,tabiaBalancedUnflatten,hi,decide_false,
      Bool.false_eq_true,ite_false,zero_add]
    omega

/-- Coverage of the core coordinates covers every numbered physical
column in each of the three exact tests. -/
theorem tabia_rounded_columns_of_shared_checks
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ)
    (checks : ∀ k, tabiaCheckSharedPhysicalColumns T k = true) (test : Fin 3) (j : Fin 1432) :
    tabiaCheckRoundedPhysicalColumn test (T test) j = true := by
  let u := tabiaBalancedUnflatten j
  have h := (List.all_eq_true.mp (checks u.2)) test (List.mem_finRange test)
  simp only [Bool.and_eq_true] at h
  have hg : tabiaCheckSharedPhysicalColumn test (T test) u.1 u.2
      (tabiaPreparePhysicalBalancedColumn u.2) = true := by
    cases hh : u.1
    · exact h.1
    · exact h.2
  rw [tabia_check_shared_physical_column_eq] at hg
  rwa [show tabiaBalancedFlatIndex (u.1,u.2)=j from flatten_unflatten j] at hg

/-- Reuse both the histogram data and the two weight vectors across
all row lookups of the numbered physical column. -/
def tabiaCheckFastPhysicalColumn (test : Fin 3) (T : Matrix (Fin 1432) (Fin 1432) ℤ)
    (g : Bool) (k : Fin 716) (count : Vector (Fin 716 → ℤ) 398) : Bool :=
  let wf := tabiaPreparePhysicalWeights test false g
  let wt := tabiaPreparePhysicalWeights test true g
  (List.finRange 1432).all fun i =>
    let r := tabiaBalancedUnflatten i
    let w := if r.1 then wt else wf
    T i (tabiaBalancedFlatIndex (g,k)) ==
      tabiaRoundRational (tabiaPreparedWeightedNumerator w count r.2 * 2^50)
        (denominator test r (g,k))

theorem tabia_check_fast_physical_column_eq
    (test : Fin 3) (T : Matrix (Fin 1432) (Fin 1432) ℤ) (g : Bool) (k : Fin 716)
    (count : Vector (Fin 716 → ℤ) 398) :
    tabiaCheckFastPhysicalColumn test T g k count =
      tabiaCheckSharedPhysicalColumn test T g k count := by
  unfold tabiaCheckFastPhysicalColumn tabiaCheckSharedPhysicalColumn
  apply congrArg (List.all (List.finRange 1432))
  funext i
  rcases h : tabiaBalancedUnflatten i with ⟨f,j⟩
  cases f <;> simp only [Prod.fst,Prod.snd,ite_true,ite_false,Bool.false_eq_true,
    tabia_prepared_weighted_entry_eq]


private def denseWeightedNumerator (weights count : Vector ℤ 398) : ℤ :=
  ((List.finRange 398).map fun d => weights.get d * count.get d).sum

@[noinline] def tabiaCheckDensePhysicalColumn (test : Fin 3)
    (T : Matrix (Fin 1432) (Fin 1432) ℤ) (g : Bool) (k : Fin 716)
    (counts : Vector (Vector ℤ 398) 716) : Bool :=
  let wf := tabiaPreparePhysicalWeights test false g
  let wt := tabiaPreparePhysicalWeights test true g
  (List.finRange 1432).all fun i =>
    let r := tabiaBalancedUnflatten i
    let w := if r.1 then wt else wf
    T i (tabiaBalancedFlatIndex (g,k)) ==
      tabiaRoundRational (denseWeightedNumerator w (counts.get r.2) * 2^50)
        (denominator test r (g,k))

theorem tabia_check_dense_physical_column_eq (test : Fin 3)
    (T : Matrix (Fin 1432) (Fin 1432) ℤ) (g : Bool) (k : Fin 716)
    (data : Vector TabiaCachedPhysicalDiagram 398) :
    tabiaCheckDensePhysicalColumn test T g k (tabiaDensePhysicalCounts k data) =
      tabiaCheckFastPhysicalColumn test T g k (tabiaReadStoredPhysicalColumn k data) := by
  simp only [tabiaCheckDensePhysicalColumn,tabiaCheckFastPhysicalColumn,
    denseWeightedNumerator,tabiaPreparedWeightedNumerator,tabia_dense_physical_counts_get]

end WernerNPT.Tabia
