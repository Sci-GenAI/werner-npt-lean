import WernerNPT.TabiaAssemblyCoefficients
import WernerNPT.TabiaMaskedHistogramTables
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace WernerNPT.Tabia

/-- Exchange the two output groups and fix the two input groups. -/
abbrev tabiaSwapOutputGroup : Equiv.Perm (Fin 4) := Equiv.swap 2 3

private def edgeCodes (π : Equiv.Perm TabiaSite) (label : TabiaSite → Fin 4) : List (Fin 64) :=
  (List.finRange 26).map fun i =>
    tabiaEdgeEquiv.symm
      (diagramEdgeGroups tabiaInputTransposeSites π (fun x => (x.1,label x.2)) i)

private theorem edge_code_count (π : Equiv.Perm TabiaSite) (label : TabiaSite → Fin 4)
    (z : TabiaEdge) :
    (edgeCodes π label).count (tabiaEdgeEquiv.symm z) =
      diagramGroupSize tabiaInputTransposeSites π label z := by
  unfold edgeCodes diagramGroupSize
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,Fintype.card_subtype]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 26).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  congr 1
  ext i
  simp [Function.comp_apply,tabiaEdgeEquiv.symm.injective.eq_iff]

private def insertEdgeCode (i : Fin 64) : List (Fin 64) → List (Fin 64)
  | [] => [i]
  | j :: js => if i≤j then i :: j :: js else j :: insertEdgeCode i js

private def sortEdgeCodes : List (Fin 64) → List (Fin 64)
  | [] => []
  | i :: is => insertEdgeCode i (sortEdgeCodes is)

private theorem insert_edge_code_perm (i : Fin 64) (xs : List (Fin 64)) :
    (insertEdgeCode i xs).Perm (i::xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertEdgeCode]
    split
    · rfl
    · exact (List.Perm.cons x ih).trans (List.Perm.swap i x xs)

private theorem sort_edge_codes_perm (xs : List (Fin 64)) : (sortEdgeCodes xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (insert_edge_code_perm x (sortEdgeCodes xs)).trans (List.Perm.cons x ih)

/-- Compare the 26 oriented edge tags of two qutrit permutations
with the given grouping of their sites. -/
def tabiaPermutationCountsCheck (π σ : Equiv.Perm TabiaSite) (label label' : TabiaSite → Fin 4) : Bool :=
  sortEdgeCodes (edgeCodes π label) == sortEdgeCodes (edgeCodes σ label')

theorem tabia_permutation_counts_of_check (π σ : Equiv.Perm TabiaSite)
    (label label' : TabiaSite → Fin 4)
    (h : tabiaPermutationCountsCheck π σ label label' = true) (z : TabiaEdge) :
    diagramGroupSize tabiaInputTransposeSites π label z =
      diagramGroupSize tabiaInputTransposeSites σ label' z := by
  let a := edgeCodes π label
  let b := edgeCodes σ label'
  have hh : sortEdgeCodes a = sortEdgeCodes b := beq_iff_eq.mp h
  have hb : (sortEdgeCodes a).Perm b := by
    rw [hh]
    exact sort_edge_codes_perm b
  have hp := (sort_edge_codes_perm a).symm.trans hb
  exact (edge_code_count π label z).symm.trans
    ((hp.count_eq (tabiaEdgeEquiv.symm z)).trans (edge_code_count σ label' z))

/-- The output-swap lookup is checked on the physical edge tags. -/
def tabiaOutputSwapCountsCheck (d : TabiaDiagram) : Bool :=
  tabiaPermutationCountsCheck (tabiaDiagramPermutation d) (tabiaDiagramPermutation (tabiaAssemblyOutputSwap d))
    (tabiaSwapOutputGroup ∘ tabiaSiteGroup) tabiaSiteGroup

theorem tabia_output_swap_counts_of_check (d : TabiaDiagram)
    (h : tabiaOutputSwapCountsCheck d = true) (z : TabiaEdge) :
    diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
      (tabiaSwapOutputGroup ∘ tabiaSiteGroup) z =
    diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation (tabiaAssemblyOutputSwap d))
      tabiaSiteGroup z :=
  tabia_permutation_counts_of_check _ _ _ _ h z

end WernerNPT.Tabia
