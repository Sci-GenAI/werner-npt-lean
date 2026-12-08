import WernerNPT.TabiaHistogramLists
import WernerNPT.TabiaQutritNegativeCross
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace WernerNPT.Tabia

private def qutritZeroHistogram : FiniteHistogram (Fin 3) 0 :=
  qutritHistogramFromPair ⟨(0,0),by decide⟩

private def transportHistogram {n m : ℕ} (h : n=m) :
    FiniteHistogram (Fin 3) n → FiniteHistogram (Fin 3) m :=
  fun v => h ▸ v

private theorem transport_histogram_cancel {n m : ℕ} (h : n=m)
    (q : FiniteHistogram (Fin 3) n) :
    transportHistogram h.symm (transportHistogram h q)=q := by
  subst m
  rfl

/-- Inactive groups with size zero carry a unique histogram. They
can be added to the executable table without counting extra choices. -/
def qutritHistogramMaskEquiv {α : Type*} (size : α → ℕ)
    (p : α → Prop) [DecidablePred p] :
    ((a : α) → FiniteHistogram (Fin 3) (if p a then size a else 0)) ≃
      ((a : {a : α // p a}) → FiniteHistogram (Fin 3) (size a.val)) where
  toFun q a := transportHistogram (if_pos a.property) (q a.val)
  invFun q a := if ha : p a then transportHistogram (if_pos ha).symm (q ⟨a,ha⟩)
    else transportHistogram (if_neg ha).symm qutritZeroHistogram
  left_inv q := by
    funext a
    dsimp only
    split
    next ha => exact transport_histogram_cancel (if_pos ha) (q a)
    next ha =>
      have h0 : (if p a then size a else 0)=0 := if_neg ha
      haveI := qutrit_histogram_zero_subsingleton
      have he :
          transportHistogram h0 (q a)=qutritZeroHistogram := Subsingleton.elim _ _
      rw [← he]
      exact transport_histogram_cancel h0 (q a)
  right_inv q := by
    funext a
    dsimp only
    rw [dif_pos a.property]
    exact transport_histogram_cancel (if_pos a.property).symm (q a)

def qutritPartHistogramEquiv {α : Type*} {n : ℕ} (e : Fin n ≃ α)
    (size : α → ℕ) (p : α → Prop) [DecidablePred p] :
    ((i : Fin n) → FiniteHistogram (Fin 3) (if p (e i) then size (e i) else 0)) ≃
      ((a : {a : α // p a}) → FiniteHistogram (Fin 3) (size a.val)) :=
  (Equiv.piCongrLeft (fun a => FiniteHistogram (Fin 3) (if p a then size a else 0)) e).trans
    (qutritHistogramMaskEquiv size p)

/-- List evaluation of the histograms in one of the three parts.
The enumeration is made before the proof-level reindexing. -/
def qutritPartHistogramList {α : Type*} {n : ℕ} (e : Fin n ≃ α)
    (size : α → ℕ) (p : α → Prop) [DecidablePred p] :
    List ((a : {a : α // p a}) → FiniteHistogram (Fin 3) (size a.val)) :=
  (qutritHistogramTables (fun i => if p (e i) then size (e i) else 0)).map
    (qutritPartHistogramEquiv e size p)

/-- Replacing sums over the three dependent Pi types by lists
preserves signed contraction with any function of the histograms. -/
theorem qutrit_part_histogram_list_sum {α R : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid R] {n : ℕ} (e : Fin n ≃ α)
    (size : α → ℕ) (p : α → Prop) [DecidablePred p]
    (f : ((a : {a : α // p a}) → FiniteHistogram (Fin 3) (size a.val)) → R) :
    ((qutritPartHistogramList e size p).map f).sum=∑ q, f q := by
  unfold qutritPartHistogramList
  rw [List.map_map,qutrit_histogram_tables_sum]
  exact Fintype.sum_equiv (qutritPartHistogramEquiv e size p) _ _ (fun _ => rfl)

private def tabiaEndpointEquiv : Fin 8 ≃ Bool × Fin 4 :=
  finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr (Equiv.refl (Fin 4)))

def tabiaEdgeEquiv : Fin 64 ≃ TabiaEdge :=
  finProdFinEquiv.symm.trans (tabiaEndpointEquiv.prodCongr tabiaEndpointEquiv)

def tabiaPartHistogramList (d : TabiaDiagram) (phase : Fin 3) :
    List (DiagramPartHistograms (χ := Fin 3) tabiaInputTransposeSites
      (tabiaDiagramPermutation d) tabiaSiteGroup phase) :=
  qutritPartHistogramList tabiaEdgeEquiv
    (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup)
    (fun z => diagramEdgePart z=phase)

theorem tabia_part_histogram_list_sum {R : Type*} [AddCommMonoid R]
    (d : TabiaDiagram) (phase : Fin 3)
    (f : DiagramPartHistograms (χ := Fin 3) tabiaInputTransposeSites
      (tabiaDiagramPermutation d) tabiaSiteGroup phase → R) :
    ((tabiaPartHistogramList d phase).map f).sum=∑ q, f q :=
  qutrit_part_histogram_list_sum tabiaEdgeEquiv
    (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup)
    (fun z => diagramEdgePart z=phase) f

end WernerNPT.Tabia
