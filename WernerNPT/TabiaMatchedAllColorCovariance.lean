import WernerNPT.TabiaCoreDiagramCovariance
import WernerNPT.TabiaPhysicalWeightPSD
import WernerNPT.TabiaAdjointCountsVerified
import WernerNPT.TabiaMatchedColorAction

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

noncomputable local instance instDecidableEqMatchedAllColorCovariance : DecidableEq TabiaMatchedBasis := Classical.decEq _


private def block {m : Type*} (H : Matrix (Bool × m) (Bool × m) ℂ) (f g : Bool) :
    Matrix m m ℂ := H.submatrix (fun r => (f,r)) (fun t => (g,t))

private def flagLift {m : Type*} (A : Matrix m m ℂ) : Matrix (Bool × m) (Bool × m) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ A

private theorem flag_right {m : Type*} [Fintype m]
    (H : Matrix (Bool × m) (Bool × m) ℂ) (A : Matrix m m ℂ) (f g : Bool) :
    block (H*flagLift A) f g = block H f g * A := by
  apply Matrix.ext
  intro r t
  cases g <;> simp [block, flagLift, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem flag_left {m : Type*} [Fintype m]
    (H : Matrix (Bool × m) (Bool × m) ℂ) (A : Matrix m m ℂ) (f g : Bool) :
    block (flagLift A*H) f g = A * block H f g := by
  apply Matrix.ext
  intro r t
  cases f <;> simp [block, flagLift, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem flag_commutes {m : Type*} [Fintype m]
    (H : Matrix (Bool × m) (Bool × m) ℂ) (A : Matrix m m ℂ)
    (h : ∀ f g, block H f g * A = A * block H f g) :
    H*flagLift A=flagLift A*H := by
  apply Matrix.ext
  rintro ⟨f,r⟩ ⟨g,t⟩
  change block (H*flagLift A) f g r t=block (flagLift A*H) f g r t
  rw [flag_right, flag_left, h]

private def blockCoefficient (test : Fin 3) (f g : Bool) (d : TabiaDiagram) : ℤ :=
  match f,g with
  | false,false => tabiaAssemblyScaledDiagonal test d
  | false,true => tabiaAssemblyScaledCross test d
  | true,false => tabiaAssemblyScaledCross test (tabiaAssemblyAdjoint d)
  | true,true => tabiaAssemblyScaledDiagonal test (tabiaAssemblyOutputSwap d)

private noncomputable def complexCoreDiagram (d : TabiaDiagram) : Matrix TabiaCoreBasis TabiaCoreBasis ℂ :=
  (tabiaCoreDiagram d).map (Nat.castRingHom ℂ)

/-- Every block of each integer certificate is a weighted sum of
the actual physical occupation diagrams. -/
theorem tabia_integer_test_block_diagrams
    (hAdj : ∀ d, tabiaAdjointCountsCheck d = true) (test : Fin 3) (f g : Bool) :
    block (tabiaIntegerTestComplex test) f g =
      ∑ d, (blockCoefficient test f g d : ℂ) • complexCoreDiagram d := by
  apply Matrix.ext
  intro r t
  have sumCast (q : TabiaDiagram → ℤ) (u v : TabiaCoreBasis) :
      ((∑ d, q d * (tabiaCoreDiagram d u v : ℤ) : ℤ) : ℂ) =
      (∑ d, (q d : ℂ) • complexCoreDiagram d) u v := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      complexCoreDiagram, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.coe_castRingHom]
  have cross := congrArg (fun z : ℤ => (z : ℂ))
    (tabia_weighted_adjoint_of_checks hAdj (tabiaAssemblyScaledCross test) r t)
  cases f <;> cases g
  · exact sumCast (tabiaAssemblyScaledDiagonal test) r t
  · exact sumCast (tabiaAssemblyScaledCross test) r t
  · refine cross.trans ?_
    exact sumCast (tabiaAssemblyScaledCross test ∘ tabiaAssemblyAdjoint) r t
  · exact sumCast (tabiaAssemblyScaledDiagonal test ∘ tabiaAssemblyOutputSwap) r t

private theorem normalized_weighted_commutes {m d : Type*} [Fintype m] [Fintype d]
    (Q A : Matrix m m ℂ) (column : d → Matrix m m ℂ) (coefficient : d → ℂ)
    (h : ∀ x, (Q * column x * Q) * A = A * (Q * column x * Q)) :
    (Q * (∑ x, coefficient x • column x) * Q) * A =
      A * (Q * (∑ x, coefficient x • column x) * Q) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun M : Matrix m m ℂ => coefficient x • M) (h x))

private theorem normalized_flags_commute {m d : Type*} [Fintype m] [Fintype d]
    (M : Matrix (Bool × m) (Bool × m) ℂ) (Q A : Matrix m m ℂ)
    (diagram : d → Matrix m m ℂ) (w : Bool → Bool → d → ℂ)
    (hBlock : ∀ f g, block M f g=∑ x, w f g x • diagram x)
    (hDiagram : ∀ x, (Q*diagram x*Q)*A=A*(Q*diagram x*Q)) :
    (flagLift Q*M*flagLift Q)*flagLift A=flagLift A*(flagLift Q*M*flagLift Q) := by
  apply flag_commutes
  intro f g
  rw [flag_right,flag_left,hBlock f g]
  exact normalized_weighted_commutes Q A diagram (w f g) hDiagram

/-- The actual matched integer form in normalized physical occupations. -/
noncomputable def tabiaNormalizedMatchedTest (test : Fin 3) :
    Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ :=
  occupationInvScale tabiaMatchedOccupationMass * tabiaIntegerTestComplex test *
    occupationInvScale tabiaMatchedOccupationMass

private theorem matched_inv_scale_eq :
    occupationInvScale tabiaMatchedOccupationMass = flagLift (occupationInvScale tabiaCoreMass) := by
  change occupationInvScale tabiaMatchedOccupationMass =
    tabiaLiftMatchedOperator (occupationInvScale tabiaCoreMass)
  unfold occupationInvScale
  rw [tabia_lift_matched_diagonal]
  rfl

set_option maxRecDepth 18000 in
/-- Every normalized test matrix intertwines all nine physical color
operators on the matched flags. -/
theorem tabia_normalized_matched_test_commutes (test : Fin 3) (i j : Fin 3) :
    tabiaNormalizedMatchedTest test*tabiaNormalizedMatchedRoot i j =
      tabiaNormalizedMatchedRoot i j*tabiaNormalizedMatchedTest test := by
  let Q := occupationInvScale tabiaCoreMass
  let A := tabiaNormalizedCoreGenerator i j
  have h (d : TabiaDiagram) : (Q*complexCoreDiagram d*Q)*A=A*(Q*complexCoreDiagram d*Q) :=
    tabia_normalized_core_diagram_commutes d i j tabiaCoreMass tabia_core_mass_pos
      tabia_core_occupation_gram
  have hAll := normalized_flags_commute (tabiaIntegerTestComplex test) Q A complexCoreDiagram
    (fun f g d => (blockCoefficient test f g d : ℂ))
    (tabia_integer_test_block_diagrams tabia_adjoint_counts_verified test) h
  unfold tabiaNormalizedMatchedTest
  rw [matched_inv_scale_eq]
  exact hAll

end WernerNPT.Tabia
