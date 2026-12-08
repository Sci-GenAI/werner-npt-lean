import WernerNPT.TabiaGroupedDiagram
import WernerNPT.TabiaLocalGram

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- A column of the occupation map is the sum of all words having
that occupation. -/
def occupationColumns {X Y : Type*} [DecidableEq Y] (f : X → Y) :
    Matrix X Y ℂ :=
  Matrix.of fun x y => if f x=y then 1 else 0

theorem occupation_columns_gram {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) :
    (occupationColumns f)ᴴ * occupationColumns f =
      Matrix.diagonal (fun y => (Fintype.card {x : X // f x=y} : ℂ)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,occupationColumns,Matrix.of_apply,
      Matrix.diagonal_apply_eq]
    calc
      _ = ∑ x : X, if f x=i then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : f x=i <;> simp [hx]
      _ = _ := by
        rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
        simp only [Nat.cast_sum,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : f x=i <;> simp [hx]
  · simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,occupationColumns,Matrix.of_apply,
      Matrix.diagonal_apply,ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hj : f x=j
    · simp [hj,Ne.symm h]
    · simp [hj]

/-- Occupation compression preserves a positive scalar lower bound
when every occupation vector has a representative word. -/
theorem occupation_compression_floor {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Surjective f)
    (A : Matrix X X ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hA : (A-c • 1).PosSemidef) :
    ((occupationColumns f)ᴴ * A * occupationColumns f-c • 1).PosSemidef := by
  let C := occupationColumns f
  have hC : (Cᴴ*C-1).PosSemidef := by
    rw [show Cᴴ*C=diagonal (fun y => (Fintype.card {x : X // f x=y} : ℂ))
      from occupation_columns_gram f]
    apply occupation_diagonal_floor (fun y => Fintype.card {x : X // f x=y})
    intro y
    obtain ⟨x,hx⟩ := hf y
    have : Nonempty {x : X // f x=y} := ⟨⟨x,hx⟩⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card {x : X // f x=y})
  have h := (hA.conjTranspose_mul_mul_same C).add (hC.smul hc)
  convert h using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, smul_sub]
  abel

private def swapMatrix {X : Type*} [DecidableEq X] (e : Equiv.Perm X) :
    Matrix X X ℂ :=
  Matrix.of fun x y => if x=e y then 1 else 0

/-- A transposition of two physical factors is a Hermitian
involution. The negative swap coefficient leaves a scalar PSD floor. -/
theorem one_plus_negative_swap_floor {X : Type*} [Fintype X] [DecidableEq X]
    (e : Equiv.Perm X) (he : ∀ x, e (e x)=x) (b : ℝ) (hb : b ≤ 0) :
    (1+b • swapMatrix e-(1+b) • (1 : Matrix X X ℂ)).PosSemidef := by
  let P := swapMatrix e
  have hP : Pᴴ=P := by
    ext i j
    have hh : j=e i ↔ i=e j := ⟨fun h => by rw [h,he],fun h => by rw [h,he]⟩
    simp [P,swapMatrix,Matrix.conjTranspose_apply,apply_ite,hh]
  have hPP : P*P=1 := by
    ext i j
    simp [P,swapMatrix,Matrix.mul_apply,mul_ite,Matrix.one_apply,Finset.sum_ite_eq',he]
  have hGram : (1-P : Matrix X X ℂ).PosSemidef := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (1-P)).smul
      (by norm_num : (0 : ℝ) ≤ 1/2)
    convert h using 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,hP]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hPP]
    module
  convert hGram.smul (neg_nonneg.mpr hb) using 1
  module

abbrev TabiaLocalWord := (Unit ⊕ Fin 11) → Fin 3
abbrev TabiaLocalOccupation := FiniteHistogram (Fin 3) (Fintype.card (Unit ⊕ Fin 11))
abbrev TabiaLocalRaw := TabiaLocalWord × Fin 3
abbrev TabiaLocalIndex := TabiaLocalOccupation × Fin 3

private def tabiaLocalGrade (p : TabiaLocalRaw) : TabiaLocalIndex :=
  (diagramHistogram p.1,p.2)

theorem tabia_local_grade_surjective : Function.Surjective tabiaLocalGrade := by
  intro p
  obtain ⟨w,hw⟩ := exists_word_with_color_counts (ι := Unit ⊕ Fin 11)
    (fun a => (p.1.val a).val) p.1.property
  refine ⟨(w,p.2),Prod.ext ?_ rfl⟩
  exact Subtype.ext (funext fun a => Fin.ext (hw a))

private def tabiaHead : Unit ⊕ Fin 11 := Sum.inl ()

private def tabiaLocalSwap : Equiv.Perm TabiaLocalRaw where
  toFun p := (Function.update p.1 tabiaHead p.2,p.1 tabiaHead)
  invFun p := (Function.update p.1 tabiaHead p.2,p.1 tabiaHead)
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      by_cases h : i=tabiaHead <;> simp [h]
    · simp
  right_inv := by
    intro p
    apply Prod.ext
    · funext i
      by_cases h : i=tabiaHead <;> simp [h]
    · simp

/-- Raw rank-one local term, with the other eleven inputs as
spectators. -/
noncomputable def tabiaRawRankOne : Matrix TabiaLocalRaw TabiaLocalRaw ℂ :=
  occupationGram (fun _ : Fin 11 → Fin 3 => 1) (fun w p =>
    if (fun j => p.1 (Sum.inr j))=w ∧ p.1 tabiaHead=p.2 then 1 else 0)

/-- Symmetric compression of the two physical local Choi maps. -/
noncomputable def tabiaLocalL (c : ℝ) : Matrix TabiaLocalIndex TabiaLocalIndex ℂ :=
  let C := occupationColumns tabiaLocalGrade
  Cᴴ * (1+c • tabiaRawRankOne) * C

noncomputable def tabiaLocalM (b : ℝ) : Matrix TabiaLocalIndex TabiaLocalIndex ℂ :=
  let C := occupationColumns tabiaLocalGrade
  Cᴴ * (1+b • swapMatrix tabiaLocalSwap) * C

theorem tabia_symmetric_local_choi_floors (b c : ℝ)
    (hb0 : b ≤ 0) (hb1 : -1 ≤ b) (hc : 0 ≤ c) :
    (tabiaLocalL c-(1+b) • 1).PosSemidef ∧
      (tabiaLocalM b-(1+b) • 1).PosSemidef := by
  have hFloor : 0 ≤ 1+b := by linarith
  refine ⟨?_,?_⟩
  · apply occupation_compression_floor _ tabia_local_grade_surjective _ _ hFloor
    have hGram : tabiaRawRankOne.PosSemidef :=
      occupation_gram_psd _ _ (fun _ => by norm_num)
    have h := (hGram.smul hc).add (Matrix.PosSemidef.one.smul (neg_nonneg.mpr hb0))
    convert h using 1
    module
  · apply occupation_compression_floor _ tabia_local_grade_surjective _ _ hFloor
    exact one_plus_negative_swap_floor tabiaLocalSwap tabiaLocalSwap.left_inv b hb0

end WernerNPT.Tabia
