import WernerNPT.TabiaOccupationGeneratorBracket
import WernerNPT.TabiaBalancedDescent
import WernerNPT.TabiaIntegerCoreGenerator

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

noncomputable local instance instDecidableEqMatchedColorAction : DecidableEq TabiaMatchedBasis := Classical.decEq _

/-- The two matched flags carry identical, independent color actions. -/
def tabiaLiftMatchedOperator (A : Matrix TabiaCoreBasis TabiaCoreBasis ℂ) :
    Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ A

theorem tabia_lift_matched_mul (A B : Matrix TabiaCoreBasis TabiaCoreBasis ℂ) :
    tabiaLiftMatchedOperator (A*B) = tabiaLiftMatchedOperator A * tabiaLiftMatchedOperator B := by
  unfold tabiaLiftMatchedOperator
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem tabia_lift_matched_sub (A B : Matrix TabiaCoreBasis TabiaCoreBasis ℂ) :
    tabiaLiftMatchedOperator (A-B) = tabiaLiftMatchedOperator A - tabiaLiftMatchedOperator B := by
  apply Matrix.ext
  intro r t
  simp only [tabiaLiftMatchedOperator, Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

theorem tabia_lift_matched_adjoint (A : Matrix TabiaCoreBasis TabiaCoreBasis ℂ) :
    (tabiaLiftMatchedOperator A)ᴴ = tabiaLiftMatchedOperator Aᴴ := by
  simp only [tabiaLiftMatchedOperator, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem tabia_lift_matched_operator_entry (A : Matrix TabiaCoreBasis TabiaCoreBasis ℂ)
    (r t : TabiaMatchedBasis) :
    tabiaLiftMatchedOperator A r t = if r.1=t.1 then A r.2 t.2 else 0 := by
  simp only [tabiaLiftMatchedOperator, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]

theorem tabia_lift_matched_diagonal (a : TabiaCoreBasis → ℂ) :
    tabiaLiftMatchedOperator (diagonal a) =
      (diagonal fun r : TabiaMatchedBasis => a r.2) := by
  apply Matrix.ext
  rintro ⟨f,r⟩ ⟨g,t⟩
  by_cases h : r=t <;> cases f <;> cases g <;>
    simp [tabia_lift_matched_operator_entry, Matrix.diagonal_apply, h]

/-- The actual normalized matched action of each physical color root. -/
noncomputable def tabiaNormalizedMatchedRoot (i j : Fin 3) :
    Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ :=
  tabiaLiftMatchedOperator (tabiaNormalizedCoreGenerator i j)

theorem tabia_matched_root_adjoint (i j : Fin 3) :
    (tabiaNormalizedMatchedRoot i j)ᴴ = tabiaNormalizedMatchedRoot j i := by
  simp only [tabiaNormalizedMatchedRoot, tabia_lift_matched_adjoint,
    tabia_normalized_core_generator_adjoint]

/-- The adjoint commutator on the actual matched flags measures the
physical signed color gap. -/
theorem tabia_matched_root_bracket (i j : Fin 3) :
    tabiaNormalizedMatchedRoot i j*(tabiaNormalizedMatchedRoot i j)ᴴ -
      (tabiaNormalizedMatchedRoot i j)ᴴ*tabiaNormalizedMatchedRoot i j =
      diagonal (fun r => ((tabiaCoreWeight r.2 i-tabiaCoreWeight r.2 j : ℤ) : ℂ)) := by
  simp only [tabiaNormalizedMatchedRoot, tabia_lift_matched_adjoint,
    ← tabia_lift_matched_mul, ← tabia_lift_matched_sub, tabia_normalized_core_generator_bracket,
    tabia_lift_matched_diagonal]

private theorem charge_lower_eq_shift (w : TabiaWeight) (i j : Fin 3) :
    chargeLower w i j = w + tabiaColorChargeStep j i := by
  funext a
  have hi : (if i=a then (1:ℤ) else 0)=(if a=i then 1 else 0) := by
    by_cases h : i=a
    · subst a
      rfl
    · simp [h,Ne.symm h]
  have hj : (if j=a then (1:ℤ) else 0)=(if a=j then 1 else 0) := by
    by_cases h : j=a
    · subst a
      rfl
    · simp [h,Ne.symm h]
  change w a - (if a=i then 1 else 0) + (if a=j then 1 else 0) =
    w a + ((if j=a then 1 else 0) - (if i=a then 1 else 0))
  rw [hi,hj]
  ring

/-- The adjoint action is supported exactly at the required signed
charge change, including the dual Alice input. -/
theorem tabia_matched_root_adjoint_zero_off_shift (i j : Fin 3) (r t : TabiaMatchedBasis)
    (h : tabiaCoreWeight r.2 ≠ chargeLower (tabiaCoreWeight t.2) i j) :
    (tabiaNormalizedMatchedRoot i j)ᴴ r t = 0 := by
  have hInt : tabiaCoreGeneratorInt j i r.2 t.2 = 0 := by
    by_contra hn
    apply h
    rw [charge_lower_eq_shift]
    exact tabia_integer_core_generator_weight_shift j i r.2 t.2 hn
  have hCore : tabiaCoreOccupationGenerator j i r.2 t.2 = 0 := by
    have he := congrArg (fun H : Matrix TabiaCoreBasis TabiaCoreBasis ℂ => H r.2 t.2)
      (tabia_core_generator_int_eq j i)
    simpa only [Matrix.map_apply, Int.coe_castRingHom, hInt, Int.cast_zero] using he.symm
  rw [tabia_matched_root_adjoint]
  simp only [tabiaNormalizedMatchedRoot,tabia_lift_matched_operator_entry,
    tabiaNormalizedCoreGenerator,occupationScale,occupationInvScale,Matrix.mul_diagonal,
    Matrix.diagonal_mul,hCore,mul_zero,zero_mul,ite_self]

end WernerNPT.Tabia
