import WernerNPT.TabiaGroupedDiagram

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ G : Type*} [Fintype ι] [Fintype χ] [Fintype G]
  [DecidableEq ι] [DecidableEq χ] [DecidableEq G]

/-- Counts on one physical word, grouped by the sites belonging to
the same symmetric power. -/
def groupedWordOccupation (label : ι → G) (word : ι → χ) (g : G) (a : χ) : ℕ :=
  ∑ i : ι, if label i=g ∧ word i=a then 1 else 0

omit [Fintype χ] [Fintype G] [DecidableEq ι] in
theorem endpoint_occupation_side (label : ι → G) (p : (ι → χ) × (ι → χ))
    (s : Bool) (g : G) (a : χ) :
    endpointOccupation (fun x : Bool × ι => (x.1,label x.2)) p (s,g) a =
      groupedWordOccupation label (if s then p.2 else p.1) g a := by
  cases s <;> simp [endpointOccupation,groupedWordOccupation]

/-- The grouped factorial formula, kept as a named evaluation
expression so concrete word spaces do not expand during elaboration. -/
def diagramOccupationFactorialEntry (S : Finset ι) (π : Equiv.Perm ι)
    (label : ι → G) (r t : G → χ → ℕ) : ℕ :=
      let e := diagramEdgeGroups S π (fun x : Bool × ι => (x.1,label x.2))
      let n (z : (Bool × G) × (Bool × G)) := Fintype.card {i : ι // e i=z}
      ∑ h : (∀ z : (Bool × G) × (Bool × G), FiniteHistogram χ (n z)),
        (∏ z, ((n z).factorial / ∏ a, ((h z).val a).val.factorial)) *
          (if (∀ (g : G) (a : χ), r g a =
              ∑ z : (Bool × G) × (Bool × G),
                ((if z.1=(false,g) then ((h z).val a).val else 0) +
                 (if z.2=(false,g) then ((h z).val a).val else 0))) ∧
              (∀ (g : G) (a : χ), t g a =
                ∑ z : (Bool × G) × (Bool × G),
                  ((if z.1=(true,g) then ((h z).val a).val else 0) +
                   (if z.2=(true,g) then ((h z).val a).val else 0))) then 1 else 0)

/-- Matrix entries in the unnormalized occupation basis are exactly
the grouped multinomial expansion with fixed row and column counts. -/
theorem diagram_grouped_occupation_entry (S : Finset ι) (π : Equiv.Perm ι)
    (label : ι → G) (r t : G → χ → ℕ) :
    (((diagramOccupationColumns (groupedWordOccupation label))ᵀ *
          diagramWordMatrix S π) * diagramOccupationColumns (groupedWordOccupation label) :
          Matrix (G → χ → ℕ) (G → χ → ℕ) ℕ) r t =
      diagramOccupationFactorialEntry S π label r t := by
  classical
  unfold diagramOccupationFactorialEntry
  dsimp only
  let tag (x : Bool × ι) := (x.1,label x.2)
  let f (z : (Bool × G) → χ → ℕ) : ℕ :=
    if (∀ g a, r g a=z (false,g) a) ∧ (∀ g a, t g a=z (true,g) a) then 1 else 0
  rw [diagram_occupation_matrix_entry]
  calc
    _ = ∑ c : ι → χ, f (endpointOccupation tag (diagramSwapSites S (c,c ∘ π))) := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [f,tag,endpoint_occupation_side,Bool.false_eq_true,ite_false,ite_true]
      congr 1
      apply propext
      constructor
      · rintro ⟨hr,ht⟩
        exact ⟨fun g a => (congrFun (congrFun hr g) a).symm,
          fun g a => (congrFun (congrFun ht g) a).symm⟩
      · rintro ⟨hr,ht⟩
        exact ⟨funext fun g => funext fun a => (hr g a).symm,
          funext fun g => funext fun a => (ht g a).symm⟩
    _ = _ := sum_grouped_diagram_histograms S π tag f

end WernerNPT.Tabia
