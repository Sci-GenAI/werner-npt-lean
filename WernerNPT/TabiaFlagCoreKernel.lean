import Mathlib.Data.Matrix.Basic

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

def tabiaFlagCoreMatrix {m : Type*} (A B : Matrix m m ℤ) (s : Equiv.Perm m) :
    Matrix (Bool × m) (Bool × m) ℤ :=
  Matrix.of fun r t =>
    match r.1,t.1 with
    | false,false => A r.2 t.2
    | false,true => B r.2 t.2
    | true,false => B t.2 r.2
    | true,true => A (s r.2) (s t.2)

theorem tabia_flag_core_mulVec_zero {m : Type*} [Fintype m]
    (A B : Matrix m m ℤ) (s : Equiv.Perm m) (u v : m → ℤ)
    (hB : ∀ r t, B t r=B (s r) (s t))
    (hu : (A+B)*ᵥ u=0) (hv : (A+B)*ᵥ v=0) (hs : u ∘ s.symm=v) :
    tabiaFlagCoreMatrix A B s *ᵥ (u ∘ Prod.snd) = 0 := by
  have hShift := Matrix.submatrix_mulVec_equiv (A+B) u s s
  rw [hs,hv] at hShift
  have hShift' : (A+B).submatrix s s *ᵥ u=0 := by
    rw [hShift]
    rfl
  funext p
  rcases p with ⟨f,r⟩
  cases f
  · have h := congrFun hu r
    simp only [Matrix.mulVec,dotProduct,Matrix.add_apply,add_mul,Finset.sum_add_distrib,Pi.zero_apply] at h
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,tabiaFlagCoreMatrix,
      Matrix.of_apply,Function.comp_apply,Prod.fst,Prod.snd,Pi.zero_apply,add_comm] using h
  · have h := congrFun hShift' r
    simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Matrix.add_apply,add_mul,
      Finset.sum_add_distrib,Pi.zero_apply] at h
    change (∑ p : Bool × m, tabiaFlagCoreMatrix A B s (true,r) p * u p.2) = 0
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ t, A (s r) (s t) * u t) + (∑ t, B t r * u t) = 0
    have he : (∑ t, B t r * u t) = ∑ t, B (s r) (s t) * u t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hB r t]
    rw [he]
    exact h


end WernerNPT.Tabia
