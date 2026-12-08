import WernerNPT.TabiaBalancedContractionFilter

open scoped BigOperators

namespace WernerNPT.Tabia

abbrev TabiaCrossEdge := {z : TabiaEdge // diagramEdgePart z=0}

private def negativeCrossIndex : TabiaCrossEdge :=
  ⟨tabiaNegativeCrossEdge,by decide⟩

abbrev TabiaPositiveCross := {z : TabiaCrossEdge // z ≠ negativeCrossIndex}

abbrev TabiaCrossGroupHistogram (d : TabiaDiagram) (z : TabiaCrossEdge) :=
  DiagramGroupHistogram (χ := Fin 3) tabiaInputTransposeSites (tabiaDiagramPermutation d)
    tabiaSiteGroup z.val

abbrev TabiaPositiveTable (d : TabiaDiagram) :=
  (z : TabiaPositiveCross) → TabiaCrossGroupHistogram d z.val

abbrev TabiaNegativeHistogram (d : TabiaDiagram) :=
  TabiaCrossGroupHistogram d negativeCrossIndex

def tabiaJoinCrossTables (d : TabiaDiagram) (p : TabiaPositiveTable d)
    (n : TabiaNegativeHistogram d) : TabiaHistograms d 0 :=
  fun z => if h : z=negativeCrossIndex then h.symm ▸ n else p ⟨z,h⟩

/-- Isolate the single negative histogram so it can be inferred
after the positive crossing table has been enumerated. -/
def tabiaCrossTableEquiv (d : TabiaDiagram) :
    TabiaHistograms d 0 ≃ TabiaPositiveTable d × TabiaNegativeHistogram d where
  toFun x := (fun z => x z.val,x negativeCrossIndex)
  invFun p := tabiaJoinCrossTables d p.1 p.2
  left_inv x := by
    funext z
    by_cases h : z=negativeCrossIndex
    · subst z
      simp [tabiaJoinCrossTables]
    · simp [tabiaJoinCrossTables,h]
  right_inv p := by
    rcases p with ⟨x,n⟩
    refine Prod.ext (funext fun z => ?_) ?_
    · change tabiaJoinCrossTables d x n z.val=x z
      simp [tabiaJoinCrossTables,z.property]
    · change tabiaJoinCrossTables d x n negativeCrossIndex=n
      simp [tabiaJoinCrossTables]

def tabiaPositiveColors (d : TabiaDiagram) (p : TabiaPositiveTable d) (a : Fin 3) : ℕ :=
  ∑ z : TabiaPositiveCross, ((p z).val a).val

private theorem sum_dite_zero_as_subtype {α R : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (p : α → Prop) [DecidablePred p] (f : {z // p z} → R) :
    (∑ z, if h : p z then f ⟨z,h⟩ else 0) = ∑ z : {z // p z}, f z := by
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero,add_zero]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => by simp)) _ _ (fun _ => rfl)

theorem tabia_crossing_charge_as_subtype (d : TabiaDiagram) (x : TabiaHistograms d 0)
    (a : Fin 3) :
    tabiaCrossingCharge d x a =
      ∑ z : TabiaCrossEdge,
        (if z.val=tabiaNegativeCrossEdge then -1 else 1) * (((x z).val a).val : ℤ) := by
  unfold tabiaCrossingCharge
  exact sum_dite_zero_as_subtype (fun z : TabiaEdge => diagramEdgePart z=0)
    (fun z => (if z.val=tabiaNegativeCrossEdge then -1 else 1)*(((x z).val a).val : ℤ))

theorem tabia_join_crossing_charge (d : TabiaDiagram) (p : TabiaPositiveTable d)
    (n : TabiaNegativeHistogram d) (a : Fin 3) :
    tabiaCrossingCharge d (tabiaJoinCrossTables d p n) a =
      (tabiaPositiveColors d p a : ℤ) - ((n.val a).val : ℤ) := by
  classical
  rw [tabia_crossing_charge_as_subtype]
  let f (z : TabiaCrossEdge) : ℤ :=
    (if z.val=tabiaNegativeCrossEdge then -1 else 1) *
      ((((tabiaJoinCrossTables d p n) z).val a).val : ℤ)
  change (∑ z, f z) = _
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ negativeCrossIndex)]
  have hr :
      (∑ z ∈ (Finset.univ : Finset TabiaCrossEdge).erase negativeCrossIndex, f z) =
        ∑ z : TabiaPositiveCross, f z.val := by
    exact Finset.sum_subtype _ (fun _ => by simp) _
  rw [hr]
  have hneg : f negativeCrossIndex= -((n.val a).val : ℤ) := by
    simp [f,negativeCrossIndex,tabiaJoinCrossTables]
  have hpos (z : TabiaPositiveCross) : f z.val = ((p z).val a).val := by
    have hz : z.val.val≠tabiaNegativeCrossEdge := fun h => z.property (Subtype.ext h)
    simp [f,tabiaJoinCrossTables,z.property,hz]
  simp_rw [hneg,hpos]
  simp [tabiaPositiveColors,Nat.cast_sum,sub_eq_add_neg]

/-- Infer the dual crossing histogram instead of enumerating all
negative choices, using the signed physical weight equation. -/
theorem tabia_sum_balanced_cross_as_positive {R : Type*} [AddCommMonoid R]
    (d : TabiaDiagram) (f : TabiaHistograms d 0 → R) :
    (∑ x : TabiaHistograms d 0, if tabiaCrossingIsBalanced d x then f x else 0) =
      ∑ p : TabiaPositiveTable d,
        (inferNegativeCross (tabiaPositiveColors d p)
          (fun a => (tabiaBalancedCharge a).toNat)
          (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
            tabiaSiteGroup tabiaNegativeCrossEdge)).elim 0 (fun n => f (tabiaJoinCrossTables d p n)) := by
  classical
  let e := tabiaCrossTableEquiv d
  calc
    _ = ∑ q : TabiaPositiveTable d × TabiaNegativeHistogram d,
        if tabiaCrossingIsBalanced d (e.symm q) then f (e.symm q) else 0 := by
      apply Fintype.sum_equiv e
      intro x
      rw [e.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      have he (n : TabiaNegativeHistogram d) :
          tabiaCrossingIsBalanced d (e.symm (p,n)) ↔
            ∀ a, (tabiaPositiveColors d p a : ℤ)-((n.val a).val : ℤ) =
              (((tabiaBalancedCharge a).toNat : ℕ) : ℤ) := by
        unfold tabiaCrossingIsBalanced
        change (∀ a, tabiaCrossingCharge d (tabiaJoinCrossTables d p n) a=tabiaBalancedCharge a) ↔ _
        simp only [tabia_join_crossing_charge]
        have hn (a : Fin 3) : 0≤tabiaBalancedCharge a := by unfold tabiaBalancedCharge; split <;> decide
        simp only [Int.toNat_of_nonneg (hn _)]
      rw [← sum_inferred_signed_cross]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : tabiaCrossingIsBalanced d (e.symm (p,n))
      · rw [if_pos hn,if_pos ((he n).1 hn)]
        rfl
      · rw [if_neg hn,if_neg (fun h => hn ((he n).2 h))]

private def positiveCrossPredicate (z : TabiaEdge) : Prop :=
  diagramEdgePart z=0 ∧ z≠tabiaNegativeCrossEdge

private instance (z : TabiaEdge) : Decidable (positiveCrossPredicate z) := by
  unfold positiveCrossPredicate
  infer_instance

private def positiveCrossEquiv :
    TabiaPositiveCross ≃ {z : TabiaEdge // positiveCrossPredicate z} where
  toFun z := ⟨z.val.val,z.val.property,fun he => z.property (Subtype.ext he)⟩
  invFun z := ⟨⟨z.val,z.property.1⟩,fun he => z.property.2 (congrArg Subtype.val he)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private abbrev positiveSize (d : TabiaDiagram) :=
  diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup

private def restrictPositiveTable (d : TabiaDiagram)
    (p : (z : {z : TabiaEdge // positiveCrossPredicate z}) →
      FiniteHistogram (Fin 3) (positiveSize d z.val)) : TabiaPositiveTable d :=
  fun z => p (positiveCrossEquiv z)

def tabiaPositiveTableList (d : TabiaDiagram) : List (TabiaPositiveTable d) :=
  (qutritPartHistogramList tabiaEdgeEquiv (positiveSize d) positiveCrossPredicate).map
    (restrictPositiveTable d)

theorem tabia_positive_table_list_sum {R : Type*} [AddCommMonoid R]
    (d : TabiaDiagram) (f : TabiaPositiveTable d → R) :
    ((tabiaPositiveTableList d).map f).sum=∑ p, f p := by
  unfold tabiaPositiveTableList
  rw [List.map_map,qutrit_part_histogram_list_sum]
  let e := Equiv.piCongrLeft
    (fun z : {z : TabiaEdge // positiveCrossPredicate z} =>
      FiniteHistogram (Fin 3) (positiveSize d z.val)) positiveCrossEquiv
  exact Fintype.sum_equiv e.symm _ _ (fun t => rfl)

private def tabiaBalancedCrossTerm (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ))
    (x : TabiaHistograms d 0) : ℤ :=
  tabiaPartMass d 0 x *
    tabiaMomentAt d 1 false (tabiaPartProfile d 0 x false)
      (occupationSparseMoment tabiaCoreOccupation u) *
    tabiaMomentAt d 2 true (tabiaPartProfile d 0 x true)
      (occupationSparseMoment tabiaCoreOccupation v)

/-- Enumerate only the ordinary crossings. Every such table has
at most one continuation with the balanced physical charge. -/
def tabiaEvaluatePositiveCross (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) : ℤ :=
  ((tabiaPositiveTableList d).map fun p =>
    (inferNegativeCross (tabiaPositiveColors d p)
      (fun a => (tabiaBalancedCharge a).toNat) (positiveSize d tabiaNegativeCrossEdge)).elim 0
      (fun n => tabiaBalancedCrossTerm d u v (tabiaJoinCrossTables d p n))).sum

theorem tabia_evaluate_positive_cross_eq (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) :
    tabiaEvaluatePositiveCross d u v=tabiaEvaluateBalancedContraction d u v := by
  unfold tabiaEvaluatePositiveCross tabiaEvaluateBalancedContraction
  rw [tabia_positive_table_list_sum,← tabia_sum_balanced_cross_as_positive,tabia_part_histogram_list_sum]
  rfl

end WernerNPT.Tabia
