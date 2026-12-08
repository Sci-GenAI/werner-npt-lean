import WernerNPT.TabiaScaledSwapMoments
import WernerNPT.TabiaOutputOccupationMoments

open scoped BigOperators

namespace WernerNPT.Tabia

/-- Identity entry on one occupation and one output register. -/
def tabiaPartyIdentityEntry (r t : TabiaPartyOccupation) : ℕ :=
  if r=t then 1 else 0

theorem tabia_identity_identity_moment (r t : Fin 3 × Fin 3) :
    (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
      tabiaPartyIdentityEntry (g,r.1) (h,t.1) * tabiaPartyIdentityEntry (h,r.2) (g,t.2)) =
      if r=t then 91 else 0 := by
  rcases r with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  by_cases hx : x=z <;> by_cases hy : y=w
  · subst z
    subst w
    simp only [tabiaPartyIdentityEntry,Prod.mk.injEq,eq_self,true_and,and_true,if_true]
    have h (g : TabiaSymmetricInput) :
        (∑ h : TabiaSymmetricInput, (if g=h then (1 : ℕ) else 0) *
          (if h=g then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne
        simp [hne]
      · simp
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      tabia_output_occupation_moments.1]
    rfl
  all_goals simp [tabiaPartyIdentityEntry,Prod.mk.injEq,hx,hy]

theorem tabia_swap_identity_moment (r t : Fin 3 × Fin 3) :
    (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
      tabiaScaledSwapEntry (g,r.1) (h,t.1) * tabiaPartyIdentityEntry (h,r.2) (g,t.2)) =
      if r=t then 364 else 0 := by
  rcases r with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  by_cases hy : y=w
  · subst w
    have h (g : TabiaSymmetricInput) :
        (∑ h : TabiaSymmetricInput,
          tabiaScaledSwapEntry (g,x) (h,z) * tabiaPartyIdentityEntry (h,y) (g,y)) =
          tabiaScaledSwapEntry (g,x) (g,z) := by
      rw [Finset.sum_eq_single g]
      · simp [tabiaPartyIdentityEntry]
      · intro h _ hne
        simp [tabiaPartyIdentityEntry,hne]
      · simp
    simp only [Prod.fst,Prod.snd,h,Prod.mk.injEq,eq_self,and_true]
    by_cases hx : x=z
    · subst z
      simpa only [tabia_scaled_swap_entry_diag,Prod.fst,Prod.snd,if_true] using
        tabia_occupation_first_moment x
    · simp [hx,tabia_scaled_swap_same_input_zero _ x z hx]
  · simp [hy,tabiaPartyIdentityEntry,Prod.mk.injEq]

theorem tabia_identity_swap_moment (r t : Fin 3 × Fin 3) :
    (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
      tabiaPartyIdentityEntry (g,r.1) (h,t.1) * tabiaScaledSwapEntry (h,r.2) (g,t.2)) =
      if r=t then 364 else 0 := by
  let f (g h : TabiaSymmetricInput) :=
    tabiaPartyIdentityEntry (g,r.1) (h,t.1) * tabiaScaledSwapEntry (h,r.2) (g,t.2)
  change (∑ g, ∑ h, f g h) = _
  rw [Finset.sum_comm]
  have e : r.swap=t.swap ↔ r=t := (Equiv.prodComm (Fin 3) (Fin 3)).injective.eq_iff
  have h := tabia_swap_identity_moment r.swap t.swap
  change (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
    tabiaScaledSwapEntry (g,r.2) (h,t.2) * tabiaPartyIdentityEntry (h,r.1) (g,t.1)) =
      (if r.swap=t.swap then 364 else 0) at h
  simpa only [f,e,mul_comm] using h

/-- The normalized double swap has only an identity coefficient and
a flip coefficient. Equal output colors receive both coefficients. -/
theorem tabia_swap_swap_moment
    (spectatorMoment : ∀ x y : Fin 3, x≠y →
      (∑ u : TabiaSpectatorHistogram, ((u.val x).val+1)*((u.val y).val+1))=1365)
    (r t : Fin 3 × Fin 3) :
    (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
      tabiaScaledSwapEntry (g,r.1) (h,t.1) * tabiaScaledSwapEntry (h,r.2) (g,t.2)) =
      (if r=t then 1001 else 0) + (if r=t.swap then 1365 else 0) := by
  rcases r with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  by_cases hd : (x,y)=(z,w)
  · have hx : z=x := (congrArg Prod.fst hd).symm
    have hy : w=y := (congrArg Prod.snd hd).symm
    simp only [hx,hy,Prod.fst,Prod.snd,Prod.swap_prod_mk,tabia_scaled_swap_diagonal_sum,
      eq_self,ite_true]
    by_cases he : x=y
    · simp only [← he,eq_self,ite_true]
      exact tabia_occupation_square_moment x
    · have hf : (x,y)≠(y,x) := fun h => he (congrArg Prod.fst h)
      simpa only [if_neg hf,add_zero] using tabia_occupation_mixed_moment x y he
  · by_cases hf : (x,y)=(w,z)
    · have hx : w=x := (congrArg Prod.fst hf).symm
      have hy : z=y := (congrArg Prod.snd hf).symm
      have hne : (x,y)≠(y,x) := by simpa only [hx,hy] using hd
      have he : x≠y := fun h => hne (by rw [h])
      simp only [hx,hy,Prod.fst,Prod.snd,Prod.swap_prod_mk,ite_eq_right hne,eq_self,ite_true,
        zero_add,tabia_scaled_swap_exchange_sum]
      exact spectatorMoment x y he
    · simp only [Prod.fst,Prod.snd,Prod.swap_prod_mk,if_neg hd,if_neg hf,zero_add,
        tabia_scaled_swaps_zero _ _ x y z w hd hf,Finset.sum_const_zero]

end WernerNPT.Tabia
