import WernerNPT.TabiaDiagramCounts
import WernerNPT.TabiaHistogramCount

open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ G : Type*} [Fintype ι] [Fintype χ] [DecidableEq ι] [DecidableEq χ]

/-- A histogram whose color multiplicities sum to the number of sites. -/
abbrev FiniteHistogram (χ : Type*) [Fintype χ] (n : ℕ) :=
  {h : χ → Fin (n+1) // (∑ a, (h a).val)=n}

/-- Count all colors in a word. -/
def diagramHistogram (c : ι → χ) : FiniteHistogram χ (Fintype.card ι) :=
  ⟨fun a => ⟨wordColorCount c a,Nat.lt_succ_of_le
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)⟩,
    by
      have he := Fintype.card_congr (Equiv.sigmaFiberEquiv c)
      rw [Fintype.card_sigma] at he
      exact he⟩

theorem diagram_histogram_fiber_card (h : FiniteHistogram χ (Fintype.card ι)) :
    Fintype.card {c : ι → χ // diagramHistogram c=h} =
      (Fintype.card ι).factorial / ∏ a, (h.val a).val.factorial := by
  classical
  let X := {c : ι → χ // diagramHistogram c=h}
  let Y := {c : ι → χ // ∀ a, wordColorCount c a=(h.val a).val}
  let E : X ≃ Y :=
    { toFun := fun c => ⟨c.val,fun a => congrArg
        (fun h' : FiniteHistogram χ (Fintype.card ι) => (h'.val a).val) c.property⟩
      invFun := fun c => ⟨c.val,Subtype.ext (funext fun a => Fin.ext (c.property a))⟩
      left_inv := fun c => Subtype.ext rfl
      right_inv := fun c => Subtype.ext rfl }
  rw [Fintype.card_congr E]
  exact word_histogram_eq_factorial_quotient (ι := ι) (fun a => (h.val a).val) h.property

private def edgeColorEquiv [DecidableEq G] (e : ι → G × G) :
    (ι → χ) ≃ (∀ z : G × G, {i : ι // e i=z} → χ) where
  toFun c _ i := c i.val
  invFun c i := c (e i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv c := by
    funext z i
    obtain ⟨i,h⟩ := i
    subst z
    rfl

variable [Fintype G] [DecidableEq G]

/-- The exact grouped edge expansion used to compute the compressed
diagram entries. Every bounded table contributes the product of its
multinomial multiplicities. -/
theorem sum_grouped_diagram_histograms (S : Finset ι) (π : Equiv.Perm ι)
    (tag : Bool × ι → G) (f : (G → χ → ℕ) → ℕ) :
    (∑ c : ι → χ, f (endpointOccupation tag (diagramSwapSites S (c,c ∘ π)))) =
      let e := diagramEdgeGroups S π tag
      let n (z : G × G) := Fintype.card {i : ι // e i=z}
      ∑ h : (∀ z : G × G, FiniteHistogram χ (n z)),
        (∏ z, ((n z).factorial / ∏ a, ((h z).val a).val.factorial)) *
          f (fun g a => ∑ z : G × G,
            ((if z.1=g then ((h z).val a).val else 0) +
             (if z.2=g then ((h z).val a).val else 0))) := by
  classical
  dsimp only
  let e := diagramEdgeGroups S π tag
  let E (z : G × G) := {i : ι // e i=z}
  let H (z : G × G) := FiniteHistogram χ (Fintype.card (E z))
  let g (h : ∀ z : G × G, H z) : G → χ → ℕ :=
    fun t a => ∑ z : G × G,
      ((if z.1=t then ((h z).val a).val else 0) +
       (if z.2=t then ((h z).val a).val else 0))
  let hist (z : G × G) (c : E z → χ) : H z := diagramHistogram c
  calc
    _ = ∑ c : (∀ z : G × G, E z → χ), f (g (fun z => hist z (c z))) := by
      apply Fintype.sum_equiv (edgeColorEquiv e)
      intro c
      congr 1
      funext t a
      rw [endpoint_occupation_grouped_histogram]
      rfl
    _ = ∑ h : (∀ z : G × G, H z),
        (∏ z, Fintype.card {c : E z → χ // hist z c=h z}) * f (g h) :=
      sum_grouped_count_fibers (fun z => E z → χ) H hist (f ∘ g)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      congr 1
      apply Finset.prod_congr rfl
      intro z _
      exact diagram_histogram_fiber_card (h z)

end WernerNPT.Tabia
