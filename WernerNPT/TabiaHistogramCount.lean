import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Basic

open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ : Type*} [Fintype ι] [Fintype χ] [DecidableEq ι] [DecidableEq χ]

/-- The number of sites of a given color. -/
def wordColorCount (c : ι → χ) (a : χ) : ℕ :=
  Fintype.card {i : ι // c i=a}

private def colorFiberCongr (f g : ι → χ) (e : Equiv.Perm ι)
    (h : g ∘ e=f) (a : χ) : {i : ι // f i=a} ≃ {i : ι // g i=a} where
  toFun x := ⟨e x.val,(congrFun h x.val).trans x.property⟩
  invFun y := ⟨e.symm y.val,by
    have he := congrFun h (e.symm y.val)
    simpa [Function.comp_apply,y.property] using he.symm⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

private def colorTransportEquiv (f g : ι → χ) :
    {e : Equiv.Perm ι // g ∘ e=f} ≃
      (∀ a : χ, {i : ι // f i=a} ≃ {i : ι // g i=a}) where
  toFun e a := colorFiberCongr f g e.val e.property a
  invFun p := ⟨Equiv.ofFiberEquiv p,funext (Equiv.ofFiberEquiv_map p)⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change Equiv.ofFiberEquiv (colorFiberCongr f g e.val e.property) i=e.val i
    rw [Equiv.ofFiberEquiv_apply]
    rfl
  right_inv p := by
    funext a
    apply Equiv.ext
    rintro ⟨i,hi⟩
    apply Subtype.ext
    subst a
    change Equiv.ofFiberEquiv p i=(p (f i) ⟨i,rfl⟩).val
    rw [Equiv.ofFiberEquiv_apply]
    rfl

/-- Every nonnegative histogram with the correct total has a word. -/
theorem exists_word_with_color_counts (h : χ → ℕ)
    (ht : (∑ a, h a)=Fintype.card ι) :
    ∃ f : ι → χ, ∀ a, wordColorCount f a=h a := by
  classical
  have hn : Fintype.card ι = Fintype.card (Σ a, Fin (h a)) := by
    simp [Fintype.card_sigma,ht]
  let e : ι ≃ (Σ a, Fin (h a)) := Fintype.equivOfCardEq hn
  let f (i : ι) := (e i).fst
  refine ⟨f,fun a => ?_⟩
  let ef : {i : ι // f i=a} ≃ {s : (Σ t, Fin (h t)) // s.fst=a} :=
    { toFun := fun i => ⟨e i.val,i.property⟩
      invFun := fun s => ⟨e.symm s.val,by simpa [f] using s.property⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun s => Subtype.ext (e.apply_symm_apply s.val) }
  let fiber : {s : (Σ t, Fin (h t)) // s.fst=a} ≃ Fin (h a) :=
    { toFun := fun s => s.property ▸ s.val.snd
      invFun := fun j => ⟨⟨a,j⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨t,j⟩,hEq⟩
        change t=a at hEq
        subst t
        rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr (ef.trans fiber)).trans (Fintype.card_fin _)

/-- Multiplication by the factorials of the fiber sizes counts
all permutations of the sites. This is the multinomial identity used
for the integer edge counts. -/
theorem word_histogram_factorial_identity (h : χ → ℕ)
    (ht : (∑ a, h a)=Fintype.card ι) :
    Fintype.card {f : ι → χ // ∀ a, wordColorCount f a=h a} *
      (∏ a, (h a).factorial) = (Fintype.card ι).factorial := by
  classical
  obtain ⟨f,hf⟩ := exists_word_with_color_counts (ι := ι) h ht
  let rearrange (e : Equiv.Perm ι) :
      {g : ι → χ // ∀ a, wordColorCount g a=h a} :=
    ⟨f ∘ e.symm,fun a => by
      let fiber : {i : ι // (f ∘ e.symm) i=a} ≃ {i : ι // f i=a} :=
        colorFiberCongr _ _ e.symm rfl a
      exact (Fintype.card_congr fiber).trans (hf a)⟩
  let E : Equiv.Perm ι ≃
      (Σ g : {g : ι → χ // ∀ a, wordColorCount g a=h a},
        {e : Equiv.Perm ι // g.val ∘ e=f}) :=
    { toFun := fun e => ⟨rearrange e,⟨e,by funext i; simp [rearrange,Function.comp_apply]⟩⟩
      invFun := fun x => x.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨g,hg⟩,⟨e,he⟩⟩
        have hge : g=f ∘ e.symm := by
          funext i
          simpa [Function.comp_apply] using congrFun he (e.symm i)
        subst g
        rfl }
  have hc (g : {g : ι → χ // ∀ a, wordColorCount g a=h a}) :
      Fintype.card {e : Equiv.Perm ι // g.val ∘ e=f} = ∏ a, (h a).factorial := by
    rw [Fintype.card_congr (colorTransportEquiv f g.val),Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro a _
    have he : Fintype.card {i : ι // f i=a} = Fintype.card {i : ι // g.val i=a} :=
      (hf a).trans (g.property a).symm
    rw [Fintype.card_equiv (Fintype.equivOfCardEq he)]
    exact congrArg Nat.factorial (hf a)
  have he := Fintype.card_congr E
  rw [Fintype.card_perm,Fintype.card_sigma] at he
  simp only [hc,Finset.sum_const,Finset.card_univ] at he
  exact he.symm

/-- The grouped color count is the factorial quotient used by
the exact certificate reader. -/
theorem word_histogram_eq_factorial_quotient (h : χ → ℕ)
    (ht : (∑ a, h a)=Fintype.card ι) :
    Fintype.card {f : ι → χ // ∀ a, wordColorCount f a=h a} =
      (Fintype.card ι).factorial / ∏ a, (h a).factorial := by
  have hp (s : Finset χ) : 0 < ∏ a ∈ s, (h a).factorial := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.mul_pos (Nat.factorial_pos _) ih
  rw [← word_histogram_factorial_identity h ht,Nat.mul_div_cancel _ (hp Finset.univ)]

end WernerNPT.Tabia
