import WernerNPT.TabiaOutputSwapCounts
import WernerNPT.TabiaQutritMatrix
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem occupation_compression_from_profile_equiv
    {ι χ G m : Type*} [Fintype ι] [Fintype χ] [Fintype G]
    [DecidableEq ι] [DecidableEq χ] [DecidableEq G]
    (S : Finset ι) (π : Equiv.Perm ι) (label label' : ι → G)
    (index : m → G → χ → ℕ) (changeRow : m → m)
    (h : ∀ w r, groupedWordOccupation label' w=index r ↔
      groupedWordOccupation label w=index (changeRow r)) (r t : m) :
    diagramOccupationCompression S π label' index r t =
      diagramOccupationCompression S π label index (changeRow r) (changeRow t) := by
  unfold diagramOccupationCompression
  simp only [Matrix.submatrix_apply,diagram_occupation_matrix_entry,h]

private theorem swapped_label_occupation (w : TabiaSite → Fin 3) (g : Fin 4) (a : Fin 3) :
    groupedWordOccupation (tabiaSwapOutputGroup ∘ tabiaSiteGroup) w g a =
      groupedWordOccupation tabiaSiteGroup w (tabiaSwapOutputGroup g) a := by
  unfold groupedWordOccupation
  apply Finset.sum_congr rfl
  intro i _
  have he : tabiaSwapOutputGroup (tabiaSiteGroup i)=g ↔ tabiaSiteGroup i=tabiaSwapOutputGroup g := by
    constructor <;> intro hh <;>
      simpa only [Equiv.swap_apply_self] using congrArg tabiaSwapOutputGroup hh
  simp only [Function.comp_apply,he]

private theorem swapped_core_occupation (r : TabiaCoreBasis) (g : Fin 4) (a : Fin 3) :
    tabiaCoreOccupation (tabiaCoreOutputSwap r) g a =
      tabiaCoreOccupation r (tabiaSwapOutputGroup g) a := by
  have h0 : tabiaSwapOutputGroup 0 = 0 := by decide
  have h1 : tabiaSwapOutputGroup 1 = 1 := by decide
  have h2 : tabiaSwapOutputGroup 2 = 3 := Equiv.swap_apply_left 2 3
  have h3 : tabiaSwapOutputGroup 3 = 2 := Equiv.swap_apply_right 2 3
  fin_cases g <;> simp [tabiaCoreOccupation,tabiaCoreOutputSwap,h0,h1,h2,h3]
  · split <;> simp_all
  · split <;> simp_all

private theorem swapped_occupation_profile (w : TabiaSite → Fin 3) (r : TabiaCoreBasis) :
    groupedWordOccupation (tabiaSwapOutputGroup ∘ tabiaSiteGroup) w=tabiaCoreOccupation r ↔
      groupedWordOccupation tabiaSiteGroup w=tabiaCoreOccupation (tabiaCoreOutputSwap r) := by
  constructor
  · intro h
    funext g a
    have hh := congrFun (congrFun h (tabiaSwapOutputGroup g)) a
    rwa [swapped_label_occupation,Equiv.swap_apply_self,← swapped_core_occupation] at hh
  · intro h
    funext g a
    have hh := congrFun (congrFun h (tabiaSwapOutputGroup g)) a
    rwa [swapped_core_occupation,Equiv.swap_apply_self,← swapped_label_occupation] at hh

private noncomputable def factorialFromSizes {G χ : Type*}
    [Fintype G] [Fintype χ] [DecidableEq G] [DecidableEq χ]
    (n : DiagramEdge G → ℕ) (r t : G → χ → ℕ) : ℕ :=
  ∑ h : (∀ z : DiagramEdge G, FiniteHistogram χ (n z)),
    (∏ z, ((n z).factorial / ∏ a, ((h z).val a).val.factorial)) *
      (if (∀ (g : G) (a : χ), r g a =
          ∑ z : DiagramEdge G,
            ((if z.1=(false,g) then ((h z).val a).val else 0) +
             (if z.2=(false,g) then ((h z).val a).val else 0))) ∧
          (∀ (g : G) (a : χ), t g a =
            ∑ z : DiagramEdge G,
              ((if z.1=(true,g) then ((h z).val a).val else 0) +
               (if z.2=(true,g) then ((h z).val a).val else 0))) then 1 else 0)

private theorem diagram_compression_from_sizes {ι χ G m : Type*}
    [Fintype ι] [Fintype χ] [Fintype G] [Fintype m] [DecidableEq ι] [DecidableEq χ] [DecidableEq G]
    (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G) (index : m → G → χ → ℕ) (r t : m) :
    diagramOccupationCompression S π label index r t =
      factorialFromSizes (diagramGroupSize S π label) (index r) (index t) := by
  rw [diagram_occupation_compression_factorial]
  rfl

/-- The physical occupation compression depends only on the
multiplicities of its oriented edge tags. -/
theorem diagram_occupation_compression_of_same_group_sizes
    {ι χ G m : Type*} [Fintype ι] [Fintype χ] [Fintype G] [Fintype m]
    [DecidableEq ι] [DecidableEq χ] [DecidableEq G]
    (S : Finset ι) (π σ : Equiv.Perm ι) (label : ι → G)
    (index : m → G → χ → ℕ) (r t : m)
    (h : diagramGroupSize S π label=diagramGroupSize S σ label) :
    diagramOccupationCompression S π label index r t =
      diagramOccupationCompression S σ label index r t := by
  rw [diagram_compression_from_sizes,diagram_compression_from_sizes,h]

private theorem core_compression_from_sizes (d : TabiaDiagram)
    (label : TabiaSite → Fin 4) (r t : TabiaCoreBasis) :
    diagramOccupationCompression tabiaInputTransposeSites (tabiaDiagramPermutation d)
      label tabiaCoreOccupation r t =
      factorialFromSizes (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) label)
        (tabiaCoreOccupation r) (tabiaCoreOccupation t) :=
  diagram_compression_from_sizes tabiaInputTransposeSites (tabiaDiagramPermutation d)
    label tabiaCoreOccupation r t

/-- Equality of the checked oriented edge counts identifies the
output-swapped matrix without enumerating the physical word space. -/
theorem tabia_output_swap_diagram_of_check (d : TabiaDiagram)
    (h : tabiaOutputSwapCountsCheck d = true) (r t : TabiaCoreBasis) :
    tabiaCoreDiagram (tabiaAssemblyOutputSwap d) r t =
      tabiaCoreDiagram d (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) := by
  have hSize := funext (tabia_output_swap_counts_of_check d h)
  calc
    _ = factorialFromSizes (diagramGroupSize tabiaInputTransposeSites
          (tabiaDiagramPermutation (tabiaAssemblyOutputSwap d)) tabiaSiteGroup)
          (tabiaCoreOccupation r) (tabiaCoreOccupation t) :=
      core_compression_from_sizes (tabiaAssemblyOutputSwap d) tabiaSiteGroup r t
    _ = factorialFromSizes (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
          (tabiaSwapOutputGroup ∘ tabiaSiteGroup)) (tabiaCoreOccupation r) (tabiaCoreOccupation t) :=
      congrArg (fun n => factorialFromSizes n (tabiaCoreOccupation r) (tabiaCoreOccupation t)) hSize.symm
    _ = diagramOccupationCompression tabiaInputTransposeSites (tabiaDiagramPermutation d)
          (tabiaSwapOutputGroup ∘ tabiaSiteGroup) tabiaCoreOccupation r t :=
      (core_compression_from_sizes d _ r t).symm
    _ = _ :=
      occupation_compression_from_profile_equiv tabiaInputTransposeSites
        (tabiaDiagramPermutation d) tabiaSiteGroup (tabiaSwapOutputGroup ∘ tabiaSiteGroup)
        tabiaCoreOccupation tabiaCoreOutputSwap swapped_occupation_profile r t

end WernerNPT.Tabia
