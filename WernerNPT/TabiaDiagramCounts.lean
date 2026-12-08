import WernerNPT.TabiaGroupedCounts
import Mathlib.Data.Matrix.Mul

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ G : Type*} [Fintype ι] [Fintype χ] [DecidableEq ι] [DecidableEq χ]

/-- Exchange the row and column colors of each transposed site. -/
def diagramSwapSites (S : Finset ι) (p : (ι → χ) × (ι → χ)) :
    (ι → χ) × (ι → χ) :=
  (fun i => if i ∈ S then p.2 i else p.1 i,
    fun i => if i ∈ S then p.1 i else p.2 i)

omit [Fintype ι] [Fintype χ] [DecidableEq χ] in
theorem diagramSwapSites_involutive (S : Finset ι) :
    Function.Involutive (diagramSwapSites (χ := χ) S) := by
  intro p
  apply Prod.ext <;> funext i <;>
    by_cases h : i ∈ S <;> simp [diagramSwapSites,h]

/-- A partially transposed permutation diagram is a zero-one matrix
on the uncompressed word basis. -/
def diagramWordMatrix (S : Finset ι) (π : Equiv.Perm ι) :
    Matrix (ι → χ) (ι → χ) ℕ :=
  Matrix.of fun a b =>
    let p := diagramSwapSites S (a,b)
    if p.2 = p.1 ∘ π then 1 else 0

/-- Every nonzero diagram entry is uniquely specified by coloring
one endpoint of each pairing edge. -/
theorem diagram_word_weighted_sum (S : Finset ι) (π : Equiv.Perm ι)
    (f : (ι → χ) × (ι → χ) → ℕ) :
    (∑ a : ι → χ, ∑ b : ι → χ, diagramWordMatrix S π a b * f (a,b)) =
      ∑ c : ι → χ, f (diagramSwapSites S (c,c ∘ π)) := by
  classical
  let e : ((ι → χ) × (ι → χ)) ≃ ((ι → χ) × (ι → χ)) :=
    { toFun := diagramSwapSites S
      invFun := diagramSwapSites S
      left_inv := diagramSwapSites_involutive S
      right_inv := diagramSwapSites_involutive S }
  calc
    _ = ∑ p : (ι → χ) × (ι → χ), diagramWordMatrix S π p.1 p.2 * f p :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ p : (ι → χ) × (ι → χ),
        (if p.2 = p.1 ∘ π then 1 else 0) * f (diagramSwapSites S p) := by
      apply Fintype.sum_equiv e
      intro p
      change diagramWordMatrix S π p.1 p.2 * f p =
        (if (diagramSwapSites S p).2 = (diagramSwapSites S p).1 ∘ π then 1 else 0) *
          f (diagramSwapSites S (diagramSwapSites S p))
      rw [diagramSwapSites_involutive S p]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [ite_mul]

/-- The columns are unnormalized coherent sums over words with a
prescribed occupation. -/
def diagramOccupationColumns {H : Type*} [DecidableEq H] (grade : (ι → χ) → H) :
    Matrix (ι → χ) H ℕ :=
  Matrix.of fun a g => if grade a=g then 1 else 0

theorem diagram_occupation_matrix_entry {H : Type*} [DecidableEq H]
    (S : Finset ι) (π : Equiv.Perm ι) (grade : (ι → χ) → H) (r t : H) :
    (((diagramOccupationColumns grade)ᵀ * diagramWordMatrix S π) *
        diagramOccupationColumns grade : Matrix H H ℕ) r t =
      ∑ c : ι → χ,
        let p := diagramSwapSites S (c,c ∘ π)
        if grade p.1=r ∧ grade p.2=t then 1 else 0 := by
  classical
  calc
    _ = ∑ a : ι → χ, ∑ b : ι → χ, diagramWordMatrix S π a b *
          (if grade a=r ∧ grade b=t then 1 else 0) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha : grade a=r <;> by_cases hb : grade b=t <;>
        simp [diagramOccupationColumns,ha,hb]
    _ = _ := diagram_word_weighted_sum S π
      (fun p => if grade p.1=r ∧ grade p.2=t then 1 else 0)

variable [Fintype G] [DecidableEq G]

/-- Count colors at the tagged physical endpoints after transposition. -/
def endpointOccupation (tag : Bool × ι → G) (p : (ι → χ) × (ι → χ))
    (g : G) (a : χ) : ℕ :=
  (∑ i : ι, (if tag (false,i)=g ∧ p.1 i=a then 1 else 0)) +
    ∑ i : ι, (if tag (true,i)=g ∧ p.2 i=a then 1 else 0)

/-- Each edge is grouped by the tags of its two physical endpoints. -/
def diagramEdgeGroups (S : Finset ι) (π : Equiv.Perm ι) (tag : Bool × ι → G)
    (i : ι) : G × G :=
  (tag (decide (i ∈ S),i), tag (!decide (π.symm i ∈ S),π.symm i))

omit [Fintype χ] [Fintype G] in
theorem endpoint_occupation_eq_edge_counts (S : Finset ι) (π : Equiv.Perm ι)
    (tag : Bool × ι → G) (c : ι → χ) (g : G) (a : χ) :
    endpointOccupation tag (diagramSwapSites S (c,c ∘ π)) g a =
      (∑ i : ι, (if (diagramEdgeGroups S π tag i).1=g ∧ c i=a then 1 else 0)) +
      ∑ i : ι, (if (diagramEdgeGroups S π tag i).2=g ∧ c i=a then 1 else 0) := by
  classical
  have reindex :
      (∑ i : ι, (if tag (!decide (π.symm i ∈ S),π.symm i)=g ∧ c i=a then 1 else 0)) =
        ∑ j : ι, (if tag (!decide (j ∈ S),j)=g ∧ c (π j)=a then 1 else 0) := by
    apply Fintype.sum_equiv π.symm
    simp
  unfold endpointOccupation diagramEdgeGroups
  rw [reindex,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [diagramSwapSites,hi,Function.comp_apply,add_comm]

/-- The table of edge histograms determines both output occupations.
Rows and columns sharing a histogram can therefore use the same
product of multinomial counts. -/
theorem endpoint_occupation_grouped_histogram (S : Finset ι) (π : Equiv.Perm ι)
    (tag : Bool × ι → G) (c : ι → χ) (g : G) (a : χ) :
    endpointOccupation tag (diagramSwapSites S (c,c ∘ π)) g a =
      ∑ z : G × G,
        ((if z.1=g then Fintype.card {i : {i : ι // diagramEdgeGroups S π tag i=z} //
          c i.val=a} else 0) +
        (if z.2=g then Fintype.card {i : {i : ι // diagramEdgeGroups S π tag i=z} //
          c i.val=a} else 0)) := by
  classical
  let e := diagramEdgeGroups S π tag
  have count (side : G × G → G) :
      (∑ i : ι, (if side (e i)=g ∧ c i=a then 1 else 0)) =
        ∑ z : G × G, if side z=g then
          Fintype.card {i : {i : ι // e i=z} // c i.val=a} else 0 := by
    calc
      _ = ∑ p : (Σ z : G × G, {i : ι // e i=z}),
          (if side p.1=g ∧ c p.2.val=a then 1 else 0) := by
        apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv e).symm
        intro i
        rfl
      _ = ∑ z : G × G, ∑ i : {i : ι // e i=z},
          (if side z=g ∧ c i.val=a then 1 else 0) := Fintype.sum_sigma _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : side z=g
        · simp [hz, Fintype.card_subtype]
        · simp [hz]
  rw [endpoint_occupation_eq_edge_counts,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (count Prod.fst) (count Prod.snd)

end WernerNPT.Tabia
