import WernerNPT.TabiaConcreteAnchorDiagram
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- One completion column for each output color pair. -/
def tabiaCoreAnchorColumns : Matrix TabiaCoreBasis TabiaOutputColors ℂ :=
  Matrix.of fun r o =>
    if r.1.1=r.1.2 ∧ r.2=o then (tabiaCoreMultiplicity r.1.1 : ℂ) else 0

/-- The physical completion diagram is exactly the Gram matrix of the
occupation-weighted columns. -/
theorem tabia_anchor_core_diagram_eq_columns :
    (tabiaCoreDiagram 24).map (fun x : ℕ => (x : ℂ)) =
      tabiaCoreAnchorColumns * tabiaCoreAnchorColumnsᴴ := by
  classical
  ext r t
  rw [Matrix.map_apply,tabia_anchor_core_diagram_entry,Matrix.mul_apply]
  simp only [tabiaCoreAnchorColumns,Matrix.of_apply,Matrix.conjTranspose_apply]
  by_cases hr : r.1.1=r.1.2
  · by_cases ht : t.1.1=t.1.2
    · simp only [hr,ht,true_and,apply_ite (star : ℂ → ℂ),star_zero,star_natCast]
      by_cases hrt : r.2=t.2
      · simp only [hrt,eq_self,ite_true,Nat.cast_mul,ite_mul,mul_ite,mul_zero,zero_mul,
          ← ite_and,and_self,Finset.sum_ite_eq,Finset.mem_univ]
      · rw [ite_eq_right hrt,Nat.cast_zero]
        symm
        apply Finset.sum_eq_zero
        intro o _
        by_cases ho : r.2=o
        · have hto : t.2≠o := fun h => hrt (ho.trans h.symm)
          simp only [ho,hto,ite_true,ite_false,mul_zero]
        · simp only [ho,ite_false,zero_mul]
    · simp only [ht,false_and,and_false,ite_false,Nat.cast_zero,star_zero,mul_zero,Finset.sum_const_zero]
  · simp only [hr,false_and,ite_false,Nat.cast_zero,zero_mul,Finset.sum_const_zero]

/-- A common output column has the same value on both matched flags. -/
def tabiaMatchedAnchorColumns : Matrix TabiaMatchedBasis TabiaOutputColors ℂ :=
  tabiaCoreAnchorColumns.submatrix Prod.snd id

/-- The matched flag block of the completion has the same physical
core entry for each choice of row and column flag. -/
theorem tabia_matched_anchor_diagram_eq_columns :
    ((tabiaCoreDiagram 24).map (fun x : ℕ => (x : ℂ))).submatrix
        (Prod.snd : TabiaMatchedBasis → TabiaCoreBasis) Prod.snd =
      tabiaMatchedAnchorColumns * tabiaMatchedAnchorColumnsᴴ := by
  rw [tabia_anchor_core_diagram_eq_columns]
  ext r t
  simp only [tabiaMatchedAnchorColumns,Matrix.submatrix_apply,Matrix.conjTranspose_apply,
    Matrix.mul_apply,id_eq]

end WernerNPT.Tabia
