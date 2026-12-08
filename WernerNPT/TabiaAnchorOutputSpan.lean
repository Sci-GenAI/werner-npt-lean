import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

/-- The generator acts in either of the two physical output factors. -/
def tabiaOutputPairGenerator (i j : Fin 3) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun x y =>
    (if y.1=j ∧ x=(i,y.2) then 1 else 0) +
    (if y.2=j ∧ x=(y.1,i) then 1 else 0)

theorem tabia_output_pair_generator_eq_kronecker (i j : Fin 3) :
    tabiaOutputPairGenerator i j =
      let e : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of fun a b => if a=i ∧ b=j then 1 else 0
      e ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ e) := by
  ext x y
  simp only [tabiaOutputPairGenerator,Matrix.of_apply,Matrix.add_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite,
    zero_mul,mul_zero,mul_one,← ite_and]
  congr 1 <;> simp only [Prod.ext_iff,Prod.fst,Prod.snd,and_comm,and_left_comm,and_assoc]

private theorem output_pair_generator_apply {m : Type*}
    (Y : Matrix m (Fin 3 × Fin 3) ℂ) (k : m) (i j a b : Fin 3) :
    (Y * tabiaOutputPairGenerator i j) k (a,b) =
      (if a=j then Y k (i,b) else 0) + (if b=j then Y k (a,i) else 0) := by
  simp only [Matrix.mul_apply,tabiaOutputPairGenerator,Matrix.of_apply,
    mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,mul_one,ite_and]
  by_cases ha : a=j <;> by_cases hb : b=j <;>
    simp [ha,hb,Finset.sum_ite_eq']

/-- Intertwining the output generators propagates zero columns from
the two balanced outputs to all nine output coordinates. -/
theorem tabia_zero_on_anchor_output_span {m : Type*} [Fintype m]
    (Y : Matrix m (Fin 3 × Fin 3) ℂ) (T : Fin 3 → Fin 3 → Matrix m m ℂ)
    (hT : ∀ i j, T i j * Y = Y * tabiaOutputPairGenerator i j)
    (h01 : ∀ k, Y k (0,1)=0) (h10 : ∀ k, Y k (1,0)=0) :
    Y=0 := by
  have move (a b : Fin 3) (hab : a≠b) (h : ∀ k, Y k (a,b)=0) (i : Fin 3) :
      (∀ k, Y k (i,b)=0) ∧ (∀ k, Y k (a,i)=0) := by
    constructor
    · intro k
      have hk := congrArg (fun Z : Matrix m (Fin 3 × Fin 3) ℂ => Z k (a,b)) (hT i a)
      rw [output_pair_generator_apply] at hk
      simpa [Matrix.mul_apply,h,Ne.symm hab] using hk.symm
    · intro k
      have hk := congrArg (fun Z : Matrix m (Fin 3 × Fin 3) ℂ => Z k (a,b)) (hT i b)
      rw [output_pair_generator_apply] at hk
      simpa [Matrix.mul_apply,h,hab] using hk.symm
  have m01 := move 0 1 (by decide) h01
  have m10 := move 1 0 (by decide) h10
  have m21 := move 2 1 (by decide) (m01 2).1
  ext k x
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b
  · exact (m01 0).2 k
  · exact h01 k
  · exact (m01 2).2 k
  · exact h10 k
  · exact (m01 1).1 k
  · exact (m10 2).2 k
  · exact (m10 2).1 k
  · exact (m01 2).1 k
  · exact (m21 2).2 k

/-- If the defect commutes with the physical generators, the two
balanced anchor columns suffice to verify the full kernel equation. -/
theorem tabia_anchor_kernel_of_two_output_columns {m : Type*} [Fintype m]
    (D : Matrix m m ℂ) (U : Matrix m (Fin 3 × Fin 3) ℂ)
    (T : Fin 3 → Fin 3 → Matrix m m ℂ)
    (hComm : ∀ i j, T i j * D = D * T i j)
    (hU : ∀ i j, T i j * U = U * tabiaOutputPairGenerator i j)
    (h01 : ∀ k, (D*U) k (0,1)=0) (h10 : ∀ k, (D*U) k (1,0)=0) :
    D*U=0 := by
  refine tabia_zero_on_anchor_output_span (D*U) T ?_ h01 h10
  intro i j
  rw [← Matrix.mul_assoc,hComm,Matrix.mul_assoc,hU,← Matrix.mul_assoc]

end WernerNPT.Tabia
