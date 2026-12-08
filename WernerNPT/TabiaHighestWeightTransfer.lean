import Mathlib.Analysis.Complex.Order
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push

open scoped BigOperators

namespace WernerNPT.Tabia

/-- A finite weight decomposition with commuting raising maps moves
a nonzero eigenvector to one killed by every raising map. -/
theorem exists_highest_weight_eigenvector
    {W E A : Type*} [Fintype W] [AddCommMonoid E] [Module ℂ E]
    (H : E →ₗ[ℂ] E) (P : W → E →ₗ[ℂ] E) (raise : A → E →ₗ[ℂ] E)
    (score : W → ℤ)
    (hSum : ∀ v : E, (∑ w, P w v)=v)
    (hProj : ∀ w v, P w (P w v)=P w v)
    (hP : ∀ w v, H (P w v)=P w (H v))
    (hRaise : ∀ a v, H (raise a v)=raise a (H v))
    (hWeight : ∀ a i v, P i v=v → raise a v≠0 →
      ∃ j, score i < score j ∧ P j (raise a v)=raise a v)
    (eigenvalue : ℂ) (x : E) (hx : x≠0) (hHx : H x=eigenvalue • x) :
    ∃ i v, v≠0 ∧ H v=eigenvalue • v ∧ P i v=v ∧ ∀ a, raise a v=0 := by
  classical
  let s := (Finset.univ : Finset W).filter fun w =>
    ∃ v : E, v≠0 ∧ H v=eigenvalue • v ∧ P w v=v
  have hSome : ∃ w, P w x≠0 := by
    by_contra! hz
    apply hx
    rw [← hSum x]
    simp [hz]
  obtain ⟨w,hw⟩ := hSome
  have hs : s.Nonempty := by
    refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P w x,hw,?_,hProj w x⟩⟩
    rw [hP,hHx,map_smul]
  obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image s score hs
  obtain ⟨v,hv,hHv,hiv⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨i,v,hv,hHv,hiv,fun a => ?_⟩
  by_contra! hn
  obtain ⟨j,hij,hj⟩ := hWeight a i v hiv hn
  have hEj : H (raise a v)=eigenvalue • raise a v := by rw [hRaise,hHv,map_smul]
  have hj' : j∈s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,raise a v,hn,hEj,hj⟩
  exact hij.not_ge (hMax j hj')

end WernerNPT.Tabia
