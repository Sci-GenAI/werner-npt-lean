import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace WernerNPT.Tabia

variable {E : Type*} [Fintype E] (kind : E → Fin 3)
  (H : E → Type*) [∀ e, Fintype (H e)]

abbrev PartitionHistogram (phase : Fin 3) :=
  ∀ e : {e : E // kind e=phase}, H e.val

private theorem partition_last (e : E) (h0 : kind e≠0) (h1 : kind e≠1) :
    kind e=2 := by
  generalize he : kind e = k at *
  fin_cases k <;> simp_all

/-- Join histograms for crossing edges and the two same-side parts. -/
def joinPartitionHistogram
    (x : PartitionHistogram kind H 0) (l : PartitionHistogram kind H 1)
    (r : PartitionHistogram kind H 2) (e : E) : H e :=
  if h0 : kind e=0 then x ⟨e,h0⟩
  else if h1 : kind e=1 then l ⟨e,h1⟩
  else r ⟨e,partition_last kind e h0 h1⟩

/-- Split the edge occupations into crossing, left, and right parts. -/
def histogramPartitionEquiv :
    (∀ e, H e) ≃ (PartitionHistogram kind H 0) ×
      (PartitionHistogram kind H 1) × (PartitionHistogram kind H 2) where
  toFun h := (fun e => h e.val, fun e => h e.val, fun e => h e.val)
  invFun q := joinPartitionHistogram kind H q.1 q.2.1 q.2.2
  left_inv h := by
    funext e
    change joinPartitionHistogram kind H (fun z => h z.val) (fun z => h z.val)
      (fun z => h z.val) e = h e
    unfold joinPartitionHistogram
    split
    · rfl
    · split <;> rfl
  right_inv q := by
    rcases q with ⟨x,l,r⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext e
      change joinPartitionHistogram kind H x l r e.val=x e
      simp [joinPartitionHistogram,e.property]
    · funext e
      change joinPartitionHistogram kind H x l r e.val=l e
      simp [joinPartitionHistogram,e.property]
    · funext e
      change joinPartitionHistogram kind H x l r e.val=r e
      simp [joinPartitionHistogram,e.property]

variable {R : Type*} [CommSemiring R]

/-- The multiplicity of a full histogram is the product of the
crossing, left, and right multiplicities. -/
theorem partition_histogram_weight (w : ∀ e, H e → R)
    (x : PartitionHistogram kind H 0) (l : PartitionHistogram kind H 1)
    (r : PartitionHistogram kind H 2) :
    (∏ e, w e (joinPartitionHistogram kind H x l r e)) =
      (∏ e : {e : E // kind e=0}, w e.val (x e)) *
      (∏ e : {e : E // kind e=1}, w e.val (l e)) *
      (∏ e : {e : E // kind e=2}, w e.val (r e)) := by
  classical
  calc
    _ = ∏ z : (Σ t : Fin 3, {e : E // kind e=t}),
          w z.2.val (joinPartitionHistogram kind H x l r z.2.val) := by
      apply Fintype.prod_equiv (Equiv.sigmaFiberEquiv kind).symm
      intro e
      rfl
    _ = ∏ t : Fin 3, ∏ e : {e : E // kind e=t},
          w e.val (joinPartitionHistogram kind H x l r e.val) := Fintype.prod_sigma _
    _ = _ := by
      have h0 : (∏ e : {e : E // kind e=0}, w e.val
          (joinPartitionHistogram kind H x l r e.val)) = ∏ e, w e.val (x e) := by
        apply Finset.prod_congr rfl
        intro e _
        simp [joinPartitionHistogram,e.property]
      have h1 : (∏ e : {e : E // kind e=1}, w e.val
          (joinPartitionHistogram kind H x l r e.val)) = ∏ e, w e.val (l e) := by
        apply Finset.prod_congr rfl
        intro e _
        simp [joinPartitionHistogram,e.property]
      have h2 : (∏ e : {e : E // kind e=2}, w e.val
          (joinPartitionHistogram kind H x l r e.val)) = ∏ e, w e.val (r e) := by
        apply Finset.prod_congr rfl
        intro e _
        simp [joinPartitionHistogram,e.property]
      simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
      change (∏ e : {e : E // kind e=0}, w e.val (joinPartitionHistogram kind H x l r e.val)) *
        ((∏ e : {e : E // kind e=1}, w e.val (joinPartitionHistogram kind H x l r e.val)) *
          ∏ e : {e : E // kind e=2}, w e.val (joinPartitionHistogram kind H x l r e.val)) = _
      rw [h0,h1,h2,mul_assoc]

variable [DecidableEq E]

/-- With the crossing histograms fixed, the two matrix margins
contract independently. The resulting product is the exact bilinear
compression used by the sparse checker. -/
theorem factorized_histogram_contraction
    (w : ∀ e, H e → R)
    (cross : PartitionHistogram kind H 0 → R)
    (left : PartitionHistogram kind H 0 → PartitionHistogram kind H 1 → R)
    (right : PartitionHistogram kind H 0 → PartitionHistogram kind H 2 → R) :
    (∑ h : (∀ e, H e), let q := histogramPartitionEquiv kind H h
      ((∏ e, w e (h e)) * cross q.1 * left q.1 q.2.1 * right q.1 q.2.2)) =
    ∑ a : PartitionHistogram kind H 0,
      ((∏ e : {e : E // kind e=0}, w e.val (a e)) * cross a) *
        (∑ l : PartitionHistogram kind H 1,
          ((∏ e : {e : E // kind e=1}, w e.val (l e)) * left a l)) *
        (∑ r : PartitionHistogram kind H 2,
          ((∏ e : {e : E // kind e=2}, w e.val (r e)) * right a r)) := by
  classical
  let A := PartitionHistogram kind H 0
  let B := PartitionHistogram kind H 1
  let C := PartitionHistogram kind H 2
  let e := histogramPartitionEquiv kind H
  let c (a : A) := (∏ i : {i : E // kind i=0}, w i.val (a i)) * cross a
  let l (a : A) (b : B) := (∏ i : {i : E // kind i=1}, w i.val (b i)) * left a b
  let r (a : A) (d : C) := (∏ i : {i : E // kind i=2}, w i.val (d i)) * right a d
  change _ = ∑ a, c a * (∑ b, l a b) * ∑ d, r a d
  calc
    _ = ∑ q : A × B × C, c q.1*l q.1 q.2.1*r q.1 q.2.2 := by
      apply Fintype.sum_equiv e
      intro h
      let q := e h
      have hh : joinPartitionHistogram kind H q.1 q.2.1 q.2.2=h := e.symm_apply_apply h
      change ((∏ i, w i (h i)) * cross q.1 * left q.1 q.2.1 * right q.1 q.2.2) =
        c q.1*l q.1 q.2.1*r q.1 q.2.2
      have hFactors := partition_histogram_weight kind H w q.1 q.2.1 q.2.2
      rw [hh] at hFactors
      rw [hFactors]
      dsimp [c,l,r]
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
      simp only [Finset.mul_sum]

end WernerNPT.Tabia
