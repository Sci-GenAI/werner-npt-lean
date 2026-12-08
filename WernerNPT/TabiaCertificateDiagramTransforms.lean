import WernerNPT.TabiaInputTransposePhysics
import WernerNPT.TabiaOutputSwapPhysical

open scoped BigOperators

namespace WernerNPT.Tabia

def tabiaInputTransposeCountsCheck (d : TabiaDiagram) : Bool :=
  tabiaPermutationCountsCheck (tabiaDiagramPermutation (tabiaAssemblyInputTranspose d))
    (tabiaInputTransposePermutation (tabiaDiagramPermutation d)) tabiaSiteGroup tabiaSiteGroup

def tabiaAdjointCountsCheck (d : TabiaDiagram) : Bool :=
  tabiaPermutationCountsCheck (tabiaDiagramPermutation (tabiaAssemblyAdjoint d))
    (tabiaDiagramPermutation d).symm tabiaSiteGroup tabiaSiteGroup

private theorem tabia_core_permutation_check
    (π σ : Equiv.Perm TabiaSite)
    (check : tabiaPermutationCountsCheck π σ tabiaSiteGroup tabiaSiteGroup = true)
    (r t : TabiaCoreBasis) :
    tabiaCoreDiagramOfPermutation π r t = tabiaCoreDiagramOfPermutation σ r t := by
  simp only [tabiaCoreDiagramOfPermutation]
  exact diagram_occupation_compression_of_same_group_sizes _ π σ _ _ r t
    (funext (tabia_permutation_counts_of_check _ _ _ _ check))

/-- A checked lookup index implements the physical partial transpose
on both inputs followed by exchange of the two input registers. -/
theorem tabia_input_transpose_diagram_of_check (d : TabiaDiagram)
    (check : tabiaInputTransposeCountsCheck d = true) (r t : TabiaCoreBasis) :
    tabiaCoreDiagram (tabiaAssemblyInputTranspose d) r t =
      tabiaCoreDiagram d (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2 := by
  have h := tabia_input_transpose_compression (tabiaDiagramPermutation d)
    (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2
  rw [tabia_input_transpose_pair_involutive] at h
  exact (tabia_core_permutation_check _ _ check r t).trans h.symm

/-- A checked adjoint index exchanges the two physical occupation
indices of the real diagram matrix. -/
theorem tabia_adjoint_diagram_of_check (d : TabiaDiagram)
    (check : tabiaAdjointCountsCheck d = true) (r t : TabiaCoreBasis) :
    tabiaCoreDiagram (tabiaAssemblyAdjoint d) r t = tabiaCoreDiagram d t r :=
  (tabia_core_permutation_check _ _ check r t).trans
    (diagram_occupation_compression_transpose tabiaInputTransposeSites
      (tabiaDiagramPermutation d) tabiaSiteGroup tabiaCoreOccupation t r).symm

set_option maxRecDepth 15000 in
theorem tabia_input_transpose_index_involutive :
    Function.Involutive tabiaAssemblyInputTranspose := by
  change ∀ d : TabiaDiagram, tabiaAssemblyInputTranspose (tabiaAssemblyInputTranspose d)=d
  decide +kernel

set_option maxRecDepth 15000 in
theorem tabia_adjoint_index_involutive :
    Function.Involutive tabiaAssemblyAdjoint := by
  change ∀ d : TabiaDiagram, tabiaAssemblyAdjoint (tabiaAssemblyAdjoint d)=d
  decide +kernel

private def inputTransposeEquiv : Equiv.Perm TabiaDiagram where
  toFun := tabiaAssemblyInputTranspose
  invFun := tabiaAssemblyInputTranspose
  left_inv := tabia_input_transpose_index_involutive
  right_inv := tabia_input_transpose_index_involutive

private def adjointEquiv : Equiv.Perm TabiaDiagram where
  toFun := tabiaAssemblyAdjoint
  invFun := tabiaAssemblyAdjoint
  left_inv := tabia_adjoint_index_involutive
  right_inv := tabia_adjoint_index_involutive

/-- Reweighting by the input-transpose index has the same effect
as the physical operation on the weighted occupation matrix. -/
theorem tabia_weighted_input_transpose_of_checks
    (checks : ∀ d, tabiaInputTransposeCountsCheck d = true)
    (w : TabiaDiagram → ℤ) (r t : TabiaCoreBasis) :
    (∑ d, w d * (tabiaCoreDiagram d (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2 : ℤ)) =
      ∑ d, w (tabiaAssemblyInputTranspose d) * (tabiaCoreDiagram d r t : ℤ) := by
  apply Fintype.sum_equiv inputTransposeEquiv
  intro d
  change w d * (tabiaCoreDiagram d (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2 : ℤ) =
    w (tabiaAssemblyInputTranspose (tabiaAssemblyInputTranspose d)) *
      (tabiaCoreDiagram (tabiaAssemblyInputTranspose d) r t : ℤ)
  rw [tabia_input_transpose_index_involutive,tabia_input_transpose_diagram_of_check d (checks d)]

theorem tabia_weighted_adjoint_of_checks
    (checks : ∀ d, tabiaAdjointCountsCheck d = true)
    (w : TabiaDiagram → ℤ) (r t : TabiaCoreBasis) :
    (∑ d, w d * (tabiaCoreDiagram d t r : ℤ)) =
      ∑ d, w (tabiaAssemblyAdjoint d) * (tabiaCoreDiagram d r t : ℤ) := by
  apply Fintype.sum_equiv adjointEquiv
  intro d
  change w d * (tabiaCoreDiagram d t r : ℤ) = w (tabiaAssemblyAdjoint (tabiaAssemblyAdjoint d)) *
    (tabiaCoreDiagram (tabiaAssemblyAdjoint d) r t : ℤ)
  rw [tabia_adjoint_index_involutive,tabia_adjoint_diagram_of_check d (checks d)]

end WernerNPT.Tabia
