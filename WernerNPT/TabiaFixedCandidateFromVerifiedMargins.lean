import WernerNPT.TabiaFixedStateCertificate
import WernerNPT.TabiaPhysicalReplayTables
import WernerNPT.TabiaVerifiedPhysicalAnchor
import WernerNPT.TabiaReplayCase0Margins
import WernerNPT.TabiaReplayCase1Margins
import WernerNPT.TabiaReplayCase2Margins
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem replayChange0 : tabiaReplayChangeTables (0 : Fin 3) = tabiaReplayCase0Change := rfl
private theorem replayChange1 : tabiaReplayChangeTables (1 : Fin 3) = tabiaReplayCase1Change := rfl
private theorem replayChange2 : tabiaReplayChangeTables (2 : Fin 3) = tabiaReplayCase2Change := rfl
private theorem replayRounded0 : tabiaReplayRoundedTables (0 : Fin 3) = tabiaReplayCase0Rounded := rfl
private theorem replayRounded1 : tabiaReplayRoundedTables (1 : Fin 3) = tabiaReplayCase1Rounded := rfl
private theorem replayRounded2 : tabiaReplayRoundedTables (2 : Fin 3) = tabiaReplayCase2Rounded := rfl

private theorem three_cases {P : Fin 3 → Prop}
    (zero : P 0) (one : P 1) (two : P 2) (q : Fin 3) : P q := by
  fin_cases q
  · exact zero
  · exact one
  · exact two

private theorem triangle_all (q : Fin 3) :
    tabiaIntegerLowerTriangularCheck (tabiaReplayChangeTables q) = true := by
  refine three_cases
    (P := fun test => tabiaIntegerLowerTriangularCheck (tabiaReplayChangeTables test) = true)
    ?_ ?_ ?_ q
  · rw [replayChange0]
    exact tabia_replay_case_0_triangular
  · rw [replayChange1]
    exact tabia_replay_case_1_triangular
  · rw [replayChange2]
    exact tabia_replay_case_2_triangular

private def row_margin (T W : Matrix (Fin 1432) (Fin 1432) ℤ) (i : Fin 1432) : Prop :=
  let X := W * T * Wᵀ
  2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥
    (∑ t, |W i t|) * (∑ j, ∑ t, |W j t|)

private theorem margin_all (q : Fin 3) (i : Fin 1432) :
    row_margin (tabiaReplayRoundedTables q) (tabiaReplayChangeTables q) i := by
  refine three_cases
    (P := fun test => row_margin (tabiaReplayRoundedTables test) (tabiaReplayChangeTables test) i)
    ?_ ?_ ?_ q
  · rw [replayChange0, replayRounded0]
    exact tabia_replay_case_0_margin i
  · rw [replayChange1, replayRounded1]
    exact tabia_replay_case_1_margin i
  · rw [replayChange2, replayRounded2]
    exact tabia_replay_case_2_margin i

/-- The verified congruence bounds and physical kernel reduce the
fixed Werner certificate to the exact physical column comparisons. -/
theorem fixedWernerAllCopyOfVerifiedPhysicalColumns
    (hColumns : ∀ k, tabiaCheckSharedPhysicalColumns tabiaReplayRoundedTables k = true) :
    AllCopyFixedCandidate :=
  tabia_fixed_candidate_of_exact_checks tabiaReplayRoundedTables tabiaReplayChangeTables
    hColumns triangle_all margin_all tabia_core_anchor_equation_native

end WernerNPT.Tabia
