import WernerNPT.TabiaIdentityDiagram
import WernerNPT.TabiaSparseMatrixContraction

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

def tabiaIdentityOrCompletion (completion : Bool) : TabiaDiagram :=
  if completion then 24 else 397

private def tabiaFactorialMultiplicity (a : TabiaSymmetricInput) : ℕ :=
  (12 : ℕ).factorial / ∏ j : Fin 3, ((a.val j).val).factorial

/-- Executable entry formulas for the identity and completion diagrams. -/
def tabiaIdentityOrCompletionEntry (completion : Bool) (r t : TabiaCoreBasis) : ℕ :=
  if completion then
    if r.1.1=r.1.2 ∧ t.1.1=t.1.2 ∧ r.2=t.2 then
      tabiaFactorialMultiplicity r.1.1 * tabiaFactorialMultiplicity t.1.1
    else 0
  else
    if r=t then tabiaFactorialMultiplicity r.1.1 * tabiaFactorialMultiplicity r.1.2 else 0

theorem tabia_identity_or_completion_entry_eq (completion : Bool) (r t : TabiaCoreBasis) :
    tabiaCoreDiagram (tabiaIdentityOrCompletion completion) r t =
      tabiaIdentityOrCompletionEntry completion r t := by
  cases completion
  · change tabiaCoreDiagram 397 r t = _
    rw [tabia_identity_core_diagram_entry]
    simp only [tabiaIdentityOrCompletionEntry,tabiaFactorialMultiplicity,Bool.false_eq_true,
      ite_false,tabia_core_multiplicity_formula]
  · change tabiaCoreDiagram 24 r t = _
    rw [tabia_anchor_core_diagram_entry]
    simp only [tabiaIdentityOrCompletionEntry,tabiaFactorialMultiplicity,ite_true,
      tabia_core_multiplicity_formula]

/-- Use the closed entry formulas to verify these two diagram
contractions without enumerating edge colorings. -/
theorem tabia_identity_or_completion_sparse_contraction (completion : Bool)
    (u v : List (TabiaCoreBasis × ℤ)) :
    diagramOccupationBilinear tabiaInputTransposeSites
      (tabiaDiagramPermutation (tabiaIdentityOrCompletion completion))
      tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn u) (occupationSparseColumn v) =
      (u.map fun p =>
        p.2 * (v.map fun q =>
          q.2 * (tabiaIdentityOrCompletionEntry completion p.1 q.1 : ℤ)).sum).sum := by
  let A := (tabiaCoreDiagram (tabiaIdentityOrCompletion completion)).map (fun x : ℕ => (x : ℤ))
  change (∑ i, ∑ j, occupationSparseColumn u i * A i j * occupationSparseColumn v j) = _
  rw [sparse_matrix_contraction]
  simp only [A,Matrix.map_apply,tabia_identity_or_completion_entry_eq]

end WernerNPT.Tabia
