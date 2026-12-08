import WernerNPT.TabiaQutritContractionEvaluator
import WernerNPT.TabiaBalancedCoordinates

open scoped BigOperators

namespace WernerNPT.Tabia

/-- The charge of a crossing table, which is independent of the
histograms chosen within either matrix side. -/
def tabiaCrossingCharge (d : TabiaDiagram) (x : TabiaHistograms d 0) (a : Fin 3) : ℤ :=
  ∑ z : TabiaEdge, if h : diagramEdgePart z=0 then
    (if z=tabiaNegativeCrossEdge then -1 else 1) * ((x ⟨z,h⟩).val a).val else 0

def tabiaCrossingIsBalanced (d : TabiaDiagram) (x : TabiaHistograms d 0) : Prop :=
  ∀ a, tabiaCrossingCharge d x a=tabiaBalancedCharge a

instance (d : TabiaDiagram) (x : TabiaHistograms d 0) :
    Decidable (tabiaCrossingIsBalanced d x) := by
  unfold tabiaCrossingIsBalanced
  infer_instance

theorem tabia_charge_of_part_profiles (d : TabiaDiagram) (x : TabiaHistograms d 0)
    (l : TabiaHistograms d 1) (r : TabiaHistograms d 2) (side : Bool) (a : Fin 3) :
    tabiaOccupationCharge (tabiaPartProfile d 0 x side +
      (if side then tabiaPartProfile d 2 r true else tabiaPartProfile d 1 l false)) a =
      tabiaCrossingCharge d x a := by
  classical
  let H (z : TabiaEdge) := DiagramGroupHistogram (χ := Fin 3) tabiaInputTransposeSites
    (tabiaDiagramPermutation d) tabiaSiteGroup z
  let e := histogramPartitionEquiv diagramEdgePart H
  let h := e.symm (x,l,r)
  have he : e h=(x,l,r) := e.apply_symm_apply _
  have hs := diagram_histogram_split_occupation tabiaInputTransposeSites
    (tabiaDiagramPermutation d) tabiaSiteGroup h side
  change tabiaHistogramOccupation d h side =
    tabiaPartProfile d 0 (e h).1 side +
      (if side then tabiaPartProfile d 2 (e h).2.2 true
       else tabiaPartProfile d 1 (e h).2.1 false) at hs
  rw [he] at hs
  rw [← hs,tabia_occupation_charge_from_crossings]
  unfold tabiaCrossingCharge
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : diagramEdgePart z=0
  · have hx : h z=x ⟨z,hz⟩ := congrFun (congrArg Prod.fst he) ⟨z,hz⟩
    simp [hz,hx]
  · simp [hz]

def TabiaBalancedColumn (u : List (TabiaCoreBasis × ℤ)) : Prop :=
  ∀ p∈u, ∀ a, tabiaOccupationCharge (tabiaCoreOccupation p.1) a=tabiaBalancedCharge a

/-- A profile outside the balanced sector cannot hit the lookup
of a sparse column supported in that sector. -/
theorem tabia_sparse_moment_off_balance
    (u : List (TabiaCoreBasis × ℤ)) (hu : TabiaBalancedColumn u) (q : TabiaProfile)
    (a : Fin 3) (hq : tabiaOccupationCharge q a≠tabiaBalancedCharge a) :
    occupationSparseMoment tabiaCoreOccupation u q=0 := by
  induction u with
  | nil => rfl
  | cons p t ih =>
    have ht : TabiaBalancedColumn t := fun z hz => hu z (List.mem_cons_of_mem p hz)
    have hp : tabiaCoreOccupation p.1≠q := by
      intro he
      exact hq (he ▸ hu p (List.mem_cons_self) a)
    simp [occupationSparseMoment,hp,show
      (t.map fun p => if tabiaCoreOccupation p.1=q then p.2 else 0).sum=0 from ih ht]

private def tabiaAllColorTwo (d : TabiaDiagram) (phase : Fin 3) : TabiaHistograms d phase :=
  fun z => qutritHistogramFromPair ⟨(0,0),by simp⟩

/-- Evaluate same-side moments only if the crossings can meet the
weight of the sparse physical columns. -/
def tabiaEvaluateBalancedContraction (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) : ℤ :=
  ((tabiaPartHistogramList d 0).map fun x =>
    if tabiaCrossingIsBalanced d x then tabiaPartMass d 0 x *
      tabiaMomentAt d 1 false (tabiaPartProfile d 0 x false)
        (occupationSparseMoment tabiaCoreOccupation u) *
      tabiaMomentAt d 2 true (tabiaPartProfile d 0 x true)
        (occupationSparseMoment tabiaCoreOccupation v)
    else 0).sum

theorem tabia_evaluate_balanced_contraction_eq (d : TabiaDiagram)
    (u v : List (TabiaCoreBasis × ℤ)) (hu : TabiaBalancedColumn u) :
    tabiaEvaluateBalancedContraction d u v=tabiaEvaluateContraction d u v := by
  unfold tabiaEvaluateBalancedContraction tabiaEvaluateContraction
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases hx : tabiaCrossingIsBalanced d x
  · simp [hx]
  · have hx' : ¬ ∀ a, tabiaCrossingCharge d x a=tabiaBalancedCharge a := hx
    rcases not_forall.mp hx' with ⟨a,ha⟩
    have hzero : tabiaMomentAt d 1 false (tabiaPartProfile d 0 x false)
        (occupationSparseMoment tabiaCoreOccupation u)=0 := by
      unfold tabiaMomentAt
      rw [tabia_part_histogram_list_sum]
      apply Finset.sum_eq_zero
      intro l _
      have hs := tabia_charge_of_part_profiles d x l (tabiaAllColorTwo d 2) false a
      have hr : tabiaOccupationCharge (tabiaPartProfile d 0 x false+tabiaPartProfile d 1 l false) a ≠
          tabiaBalancedCharge a := fun c => ha (hs.symm.trans c)
      rw [tabia_sparse_moment_off_balance u hu _ a hr,mul_zero]
    simp [hx,hzero]

end WernerNPT.Tabia
