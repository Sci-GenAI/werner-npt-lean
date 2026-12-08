import WernerNPT.TabiaBalancedIndexEquiv
import WernerNPT.TabiaPhysicalWeightPSD
import WernerNPT.TabiaMatchedFlags
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

private theorem supported_quadratic_of_principal {m : Type*} [Fintype m] [DecidableEq m]
    (p : m → Prop) [DecidablePred p] (H : Matrix m m ℂ)
    (hPSD : (H.submatrix (fun i : {i : m // p i} => i.val) (fun j : {i : m // p i} => j.val)).PosSemidef)
    (x : m → ℂ) (hx : ∀ i, ¬p i → x i=0) :
    0 ≤ (dotProduct (star x) (H *ᵥ x)).re := by
  let A : Matrix m m ℂ := Matrix.of fun i j => if p i ∧ p j then H i j else 0
  have hA : A.PosSemidef := by
    apply psd_from_supported_principal_block p A
    · intro i j hij
      exact if_neg hij
    · have hsub : A.submatrix (fun i : {i : m // p i} => i.val) (fun j : {i : m // p i} => j.val) =
          H.submatrix (fun i : {i : m // p i} => i.val) (fun j : {i : m // p i} => j.val) := by
        apply Matrix.ext
        intro i j
        simp only [A, Matrix.submatrix_apply, Matrix.of_apply, i.property, j.property,
          and_self, ite_true]
      rwa [hsub]
  have hProduct : dotProduct (star x) (A *ᵥ x) = dotProduct (star x) (H *ᵥ x) := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p i
    · congr 1
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p j
      · simp only [A, Matrix.of_apply, hi, hj, and_self, ite_true]
      · simp only [hx j hj,mul_zero]
    · simp only [Pi.star_apply,hx i hi,star_zero,zero_mul]
  rw [← hProduct]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

/-- The 1432 physical rows of the canonical balanced principal
matrix, with the existing Lean certificate numbering. -/
def tabiaBalancedMatchedIndex (r : Bool × Fin 716) : TabiaMatchedBasis :=
  (r.1,tabiaBalancedCore r.2)

noncomputable def tabiaBalancedIntegerTest (test : Fin 3) :
    Matrix (Bool × Fin 716) (Bool × Fin 716) ℂ :=
  (tabiaIntegerTestComplex test).submatrix tabiaBalancedMatchedIndex tabiaBalancedMatchedIndex

private theorem balanced_charge_vector : (![1,1,0] : Fin 3 → ℤ) = tabiaBalancedCharge := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 12000 in
/-- Positivity of the finite canonically numbered principal matrix
gives the physical balanced-vector hypothesis of the PSD reduction. -/
theorem tabia_balanced_integer_test_quadratic (test : Fin 3)
    (hPSD : (tabiaBalancedIntegerTest test).PosSemidef)
    (x : TabiaMatchedBasis → ℂ)
    (hx : ∀ r : TabiaMatchedBasis, tabiaCoreWeight r.2 ≠ ![1,1,0] → x r=0) :
    0 ≤ (dotProduct (star x) (tabiaIntegerTestComplex test *ᵥ x)).re := by
  classical
  let p (r : TabiaMatchedBasis) := tabiaCoreWeight r.2=![1,1,0]
  let j (r : {r : TabiaMatchedBasis // p r}) : Bool × Fin 716 :=
    (r.val.1, tabiaBalancedIndexEquiv.symm ⟨r.val.2, fun a => by
      have h := congrFun r.property a
      rw [balanced_charge_vector] at h
      exact h⟩)
  have hIndex (r : {r : TabiaMatchedBasis // p r}) : tabiaBalancedMatchedIndex (j r)=r.val := by
    apply Prod.ext
    · rfl
    · let b : TabiaBalancedBasis := ⟨r.val.2,fun a => by
        have h := congrFun r.property a
        rw [balanced_charge_vector] at h
        exact h⟩
      change tabiaBalancedCore (tabiaBalancedIndexEquiv.symm b)=b.val
      rw [← tabia_balanced_index_equiv_apply]
      exact congrArg Subtype.val (tabiaBalancedIndexEquiv.apply_symm_apply b)
  have hSub := hPSD.submatrix j
  have h1 : (tabiaBalancedIntegerTest test).submatrix j j =
      (tabiaIntegerTestComplex test).submatrix (fun r : {r : TabiaMatchedBasis // p r} => r.val)
        (fun r : {r : TabiaMatchedBasis // p r} => r.val) := by
    apply Matrix.ext
    intro a b
    simp only [tabiaBalancedIntegerTest, Matrix.submatrix_apply, hIndex]
  rw [h1] at hSub
  exact supported_quadratic_of_principal p _ hSub x hx

end WernerNPT.Tabia
