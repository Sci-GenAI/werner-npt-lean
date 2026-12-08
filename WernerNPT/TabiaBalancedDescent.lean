import WernerNPT.TabiaLoweringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace WernerNPT.Tabia

/-- Lowering along the root from color (i) to color (j). -/
def chargeLower (w : Fin 3 → ℤ) (i j : Fin 3) : Fin 3 → ℤ :=
  fun a => w a - (if a=i then 1 else 0) + (if a=j then 1 else 0)

/-- Total squared charge is a terminating measure for moves
between colors whose charges differ by at least two. -/
def chargeEnergy (w : Fin 3 → ℤ) : ℤ := ∑ a, (w a)^2

theorem charge_lower_preserves_sum (w : Fin 3 → ℤ) (i j : Fin 3) :
    (∑ a, chargeLower w i j a)=∑ a, w a := by
  simp [chargeLower,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem charge_lower_energy (w : Fin 3 → ℤ) (i j : Fin 3) (hij : i≠j) :
    chargeEnergy (chargeLower w i j)=chargeEnergy w - 2*(w i-w j-1) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [chargeEnergy,chargeLower,Fin.sum_univ_three] <;> ring

theorem charge_energy_nonneg (w : Fin 3 → ℤ) : 0 ≤ chargeEnergy w :=
  Finset.sum_nonneg (fun a _ => sq_nonneg (w a))

/-- The balanced occupations have two charges equal to one and
one charge equal to zero. -/
def IsBalancedCharge (w : Fin 3 → ℤ) : Prop :=
  (w 0=0 ∧ w 1=1 ∧ w 2=1) ∨
  (w 0=1 ∧ w 1=0 ∧ w 2=1) ∨
  (w 0=1 ∧ w 1=1 ∧ w 2=0)

theorem balanced_charge_of_no_large_gap (w : Fin 3 → ℤ)
    (hsum : (∑ a, w a)=2) (hgap : ∀ i j : Fin 3, w i-w j<2) :
    IsBalancedCharge w := by
  rw [Fin.sum_univ_three] at hsum
  have h01 := hgap 0 1
  have h02 := hgap 0 2
  have h10 := hgap 1 0
  have h12 := hgap 1 2
  have h20 := hgap 2 0
  have h21 := hgap 2 1
  unfold IsBalancedCharge
  omega

/-- A valid sequence of root moves. The permission to lower at
each step only uses the current integer weight. -/
inductive ChargeDescent : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop
  | done (w : Fin 3 → ℤ) : ChargeDescent w w
  | move (w v : Fin 3 → ℤ) (i j : Fin 3) (hgap : 2 ≤ w i-w j)
      (tail : ChargeDescent (chargeLower w i j) v) : ChargeDescent w v

/-- Every charge of sum two reaches a balanced charge through
strictly injective lowering steps. -/
theorem charge_descent_exists (w : Fin 3 → ℤ) (hsum : (∑ a, w a)=2) :
    ∃ v, IsBalancedCharge v ∧ ChargeDescent w v := by
  suffices h : ∀ m (w : Fin 3 → ℤ), (∑ a, w a)=2 → (chargeEnergy w).toNat=m →
      ∃ v, IsBalancedCharge v ∧ ChargeDescent w v from h _ w hsum rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hsum hm
    by_cases hgap : ∃ i j : Fin 3, 2 ≤ w i-w j
    · obtain ⟨i,j,hij⟩ := hgap
      have hne : i≠j := by
        intro h
        subst j
        omega
      let w' := chargeLower w i j
      have he : chargeEnergy w'=chargeEnergy w-2*(w i-w j-1) :=
        charge_lower_energy w i j hne
      have hw' : (∑ a, w' a)=2 := by
        rw [charge_lower_preserves_sum,hsum]
      have h0 := charge_energy_nonneg w
      have h0' := charge_energy_nonneg w'
      have hlt : (chargeEnergy w').toNat < m := by omega
      obtain ⟨v,hv,ht⟩ := ih _ hlt w' hw' rfl
      exact ⟨v,hv,ChargeDescent.move w v i j hij ht⟩
    · have hx (i j : Fin 3) : w i-w j<2 := lt_of_not_ge (fun h => hgap ⟨i,j,h⟩)
      exact ⟨w,balanced_charge_of_no_large_gap w hsum hx,ChargeDescent.done w⟩

/-- A property propagated by each lowering step reaches the
balanced sector. It can carry a nonzero eigenvector with a fixed
eigenvalue and its occupation constraint. -/
theorem ChargeDescent.propagate {u v : Fin 3 → ℤ} (path : ChargeDescent u v)
    (P : (Fin 3 → ℤ) → Prop)
    (move : ∀ w i j, 2 ≤ w i-w j → P w → P (chargeLower w i j)) :
    P u → P v := by
  induction path with
  | done _ => exact id
  | move w _ i j hgap _ ih => exact fun hw => ih (move w i j hgap hw)

open Matrix

/-- A nonzero weight eigenvector of a conserved Hermitian form can
be lowered to a balanced weight without changing its eigenvalue. -/
theorem exists_balanced_weight_eigenvector {m : Type*}
    [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (E : Fin 3 → Fin 3 → Matrix m m ℂ)
    (onWeight : (Fin 3 → ℤ) → (m → ℂ) → Prop)
    (hCartan : ∀ w u i j, onWeight w u → i≠j →
      (E i j * (E i j)ᴴ - (E i j)ᴴ * E i j) *ᵥ u = ((w i-w j : ℤ) : ℝ) • u)
    (hComm : ∀ i j, H * (E i j)ᴴ = (E i j)ᴴ * H)
    (hMove : ∀ w u i j, onWeight w u → i≠j →
      onWeight (chargeLower w i j) ((E i j)ᴴ *ᵥ u))
    (l : ℂ) (w : Fin 3 → ℤ) (hsum : (∑ a, w a)=2)
    (v : m → ℂ) (hv : v≠0) (hH : H *ᵥ v=l • v) (hW : onWeight w v) :
    ∃ z u, IsBalancedCharge z ∧ u≠0 ∧ H *ᵥ u=l • u ∧ onWeight z u := by
  let P (z : Fin 3 → ℤ) := ∃ u, u≠0 ∧ H *ᵥ u=l • u ∧ onWeight z u
  have hx (z : Fin 3 → ℤ) (i j : Fin 3) (h : 2 ≤ z i-z j) :
      P z → P (chargeLower z i j) := by
    rintro ⟨u,hu,he,hw⟩
    have hij : i≠j := by
      intro hab
      subst j
      omega
    have hposI : 0 < z i-z j := by omega
    have hpos : 0 < ((z i-z j : ℤ) : ℝ) := by exact_mod_cast hposI
    refine ⟨(E i j)ᴴ *ᵥ u,
      lowering_nonzero_of_positive_weight_difference (E i j) u _ hu hpos
        (hCartan z u i j hw hij),?_,hMove z u i j hw hij⟩
    rw [Matrix.mulVec_mulVec,hComm,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
  obtain ⟨z,hz,hpath⟩ := charge_descent_exists w hsum
  obtain ⟨u,hu,he,hw⟩ := hpath.propagate P hx ⟨v,hv,hH,hW⟩
  exact ⟨z,u,hz,hu,he,hw⟩

end WernerNPT.Tabia
