import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Sum

open scoped BigOperators

namespace WernerNPT.Tabia

/-- Pairing edges in distinct groups can be colored independently.
Grouping by occupation counts multiplies the sizes of the fibers. -/
theorem sum_grouped_count_fibers {G : Type*} [Fintype G] [DecidableEq G]
    (C H : G → Type*) [∀ g, Fintype (C g)] [∀ g, Fintype (H g)] [∀ g, DecidableEq (H g)]
    (hist : ∀ g, C g → H g) (w : (∀ g, H g) → ℕ) :
    (∑ c : (∀ g, C g), w (fun g => hist g (c g))) =
      ∑ h : (∀ g, H g), (∏ g, Fintype.card {c : C g // hist g c = h g}) * w h := by
  classical
  let f (c : ∀ g, C g) (g : G) := hist g (c g)
  let split (h : ∀ g, H g) :
      {c : ∀ g, C g // f c=h} ≃ (∀ g, {c : C g // hist g c=h g}) :=
    { toFun := fun c g => ⟨c.val g,congrFun c.property g⟩
      invFun := fun c => ⟨fun g => (c g).val,funext fun g => (c g).property⟩
      left_inv := fun c => Subtype.ext rfl
      right_inv := fun c => funext fun g => Subtype.ext rfl }
  calc
    _ = ∑ a : (Σ h : (∀ g, H g), {c : ∀ g, C g // f c=h}), w a.1 := by
      apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv f).symm
      intro c
      rfl
    _ = ∑ h : (∀ g, H g), ∑ _ : {c : ∀ g, C g // f c=h}, w h :=
      Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr (split h),Fintype.card_pi]
      rfl

end WernerNPT.Tabia
