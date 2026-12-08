import WernerNPT.TabiaDiagramCounts

open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ : Type*} [Fintype ι] [Fintype χ] [DecidableEq ι] [DecidableEq χ]

/-- Charge of a color, with negative sign on the dual input sites. -/
def diagramSignedWeight (S : Finset ι) (w : ι → χ) (a : χ) : ℤ :=
  ∑ i : ι, if w i=a then (if i ∈ S then -1 else 1) else 0

/-- Only edges with one endpoint on each side of the partially
transposed matrix contribute to its weight. -/
def diagramCrossWeight (S : Finset ι) (π : Equiv.Perm ι) (c : ι → χ) (a : χ) : ℤ :=
  ∑ i : ι, if c i=a then
    (if i ∈ S then
      if π.symm i ∈ S then -1 else 0
    else
      if π.symm i ∈ S then 0 else 1) else 0

theorem diagram_weight_from_crossing_edges (S : Finset ι) (π : Equiv.Perm ι)
    (c : ι → χ) (a : χ) :
    let p := diagramSwapSites S (c,c ∘ π)
    diagramSignedWeight S p.1 a=diagramCrossWeight S π c a ∧
      diagramSignedWeight S p.2 a=diagramCrossWeight S π c a := by
  classical
  dsimp only
  let δ (i : ι) : ℤ := if c i=a then 1 else 0
  let pos (i : ι) : ℤ := if i ∈ S then 0 else δ i
  let neg (i : ι) : ℤ := if i ∈ S then -δ i else 0
  let pos' (i : ι) : ℤ := if i ∈ S then 0 else δ (π i)
  let neg' (i : ι) : ℤ := if i ∈ S then -δ (π i) else 0
  have hpos' : (∑ i, pos' i) = ∑ i : ι, (if π.symm i ∈ S then 0 else δ i) := by
    apply Fintype.sum_equiv π
    simp [pos']
  have hneg' : (∑ i, neg' i) = ∑ i : ι, (if π.symm i ∈ S then -δ i else 0) := by
    apply Fintype.sum_equiv π
    simp [neg']
  unfold diagramSignedWeight diagramCrossWeight
  constructor
  · calc
      _ = ∑ i, (pos i+neg' i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> by_cases ha : c (π i)=a <;>
          simp [diagramSwapSites,hi,ha,Function.comp_apply,pos,neg',δ]
      _ = _ := by
        rw [Finset.sum_add_distrib,hneg',← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> by_cases hj : π.symm i ∈ S <;> by_cases ha : c i=a <;>
          simp [hi,hj,ha,pos,δ]
  · calc
      _ = ∑ i, (neg i+pos' i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> by_cases ha : c i=a <;>
          simp [diagramSwapSites,hi,ha,Function.comp_apply,neg,pos',δ]
      _ = _ := by
        rw [Finset.sum_add_distrib,hpos',← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> by_cases hj : π.symm i ∈ S <;> by_cases ha : c i=a <;>
          simp [hi,hj,ha,neg,δ]

/-- The diagram connects only words of the same signed weight. -/
theorem diagram_zero_between_weights (S : Finset ι) (π : Equiv.Perm ι)
    (x y : ι → χ) (a : χ)
    (h : diagramSignedWeight S x a≠diagramSignedWeight S y a) :
    diagramWordMatrix S π x y=0 := by
  classical
  unfold diagramWordMatrix
  let p := diagramSwapSites S (x,y)
  change (if p.2=p.1 ∘ π then 1 else 0)=0
  by_cases hp : p.2=p.1 ∘ π
  · have he : (p.1,p.1 ∘ π)=p := Prod.ext rfl hp.symm
    have hn := diagram_weight_from_crossing_edges S π p.1 a
    rw [he,show diagramSwapSites S p=(x,y) from diagramSwapSites_involutive S _] at hn
    exact False.elim (h (hn.1.trans hn.2.symm))
  · simp [hp]

end WernerNPT.Tabia
