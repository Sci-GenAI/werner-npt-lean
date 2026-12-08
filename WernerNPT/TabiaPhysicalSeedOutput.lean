import WernerNPT.TabiaPhysicalOutputMoments
import WernerNPT.TabiaSeedOutputCoefficients
import WernerNPT.TabiaNormalizedLocalSwap
import WernerNPT.TabiaFlaggedAnchorOutput
import WernerNPT.TabiaPartyCompression

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private noncomputable def seedWeight (h : TabiaSymmetricInput) : ℝ :=
  (tabiaCoreMultiplicity h : ℝ)⁻¹

private theorem normalized_identity (S : Finset TabiaPartySite) (r t : TabiaPartyOccupation) :
    (seedWeight r.1 : ℂ) * (tabiaPartyDiagram S false r t : ℂ) =
      (tabiaPartyIdentityEntry r t : ℂ) := by
  have hm : (tabiaCoreMultiplicity r.1 : ℂ) ≠ 0 := by
    rw [tabia_core_multiplicity_formula]
    exact_mod_cast (tabia_occupation_multiplicity_positive r.1).ne'
  by_cases h : r=t
  · subst t
    simp only [tabia_party_identity_count,tabiaPartyIdentityEntry,eq_self,ite_true,seedWeight,
      Complex.ofReal_inv,Complex.ofReal_natCast,Nat.cast_one,inv_mul_cancel₀ hm]
  · simp only [tabia_party_identity_count,tabiaPartyIdentityEntry,ite_eq_right h,Nat.cast_zero,mul_zero]

private theorem normalized_identity_column (S : Finset TabiaPartySite) (r t : TabiaPartyOccupation) :
    (seedWeight t.1 : ℂ) * (tabiaPartyDiagram S false r t : ℂ) =
      (tabiaPartyIdentityEntry t r : ℂ) := by
  rw [← normalized_identity S t r]
  simp only [tabia_party_identity_count]
  by_cases h : r=t
  · subst t
    rfl
  · simp [h,Ne.symm h]

private theorem alice_weighted_entry (c : ℝ) (r t : TabiaPartyOccupation) :
    (seedWeight r.1 : ℂ) * tabiaAliceOccupationChoi c r t =
      (tabiaPartyIdentityEntry r t : ℂ) + ((c : ℂ)/12)*(tabiaScaledSwapEntry r t : ℂ) := by
  simp only [tabiaAliceOccupationChoi,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Matrix.map_apply,mul_add,normalized_identity]
  rw [mul_left_comm (seedWeight r.1 : ℂ) (c : ℂ)]
  rw [seedWeight,Complex.ofReal_inv,Complex.ofReal_natCast,tabia_normalized_alice_swap_entry]
  ring

private theorem bob_weighted_entry (b : ℝ) (r t : TabiaPartyOccupation) :
    (seedWeight t.1 : ℂ) * tabiaBobOccupationChoi b r t =
      (tabiaPartyIdentityEntry t r : ℂ) +
        ((b : ℂ)/12)*(tabiaScaledSwapEntry (t.1,r.2) (r.1,t.2) : ℂ) := by
  simp only [tabiaBobOccupationChoi,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Matrix.map_apply,mul_add,normalized_identity_column]
  rw [mul_left_comm (seedWeight t.1 : ℂ) (b : ℂ)]
  rw [seedWeight,Complex.ofReal_inv,Complex.ofReal_natCast,tabia_normalized_bob_swap_entry]
  ring

private theorem cast_double_sum_mul
    {m : Type*} [Fintype m] (v : ℂ) (a b : m → m → ℕ) :
    (∑ g, ∑ h, v*(a g h : ℂ)*(b g h : ℂ)) =
      v * ((∑ g, ∑ h, a g h * b g h : ℕ) : ℂ) := by
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,mul_assoc]

private theorem cast_double_sum {m : Type*} [Fintype m] (a b : m → m → ℕ) :
    (∑ g, ∑ h, (a g h : ℂ)*(b g h : ℂ)) = ((∑ g, ∑ h, a g h * b g h : ℕ) : ℂ) := by
  simpa only [one_mul] using cast_double_sum_mul 1 a b

private theorem pair_eq_swap (r t : FixedWernerPair) :
    r=t.swap ↔ r.1=t.2 ∧ r.2=t.1 := by
  rcases r with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  simp only [Prod.swap_prod_mk,Prod.mk.injEq,Prod.fst,Prod.snd]

/-- The physical Choi factors on the unflagged occupation anchor
produce the identity and flip moment matrix. -/
theorem tabia_unflagged_seed_output :
    let U : Matrix _ FixedWernerPair ℂ := faisalColumns (star (occupationAnchor seedWeight))
    faisalCompression (faisalProductChoi (tabiaAliceOccupationChoi (11235000/754973))
      (tabiaBobOccupationChoi (-1080/1109))) U U =
      tabiaSeedOutputTrace • (qutritWernerState tabiaQutritSeedParameter).map Complex.ofReal := by
  apply Matrix.ext
  intro r t
  rw [tabia_occupation_anchor_product_entry]
  let c : ℝ := 11235000/754973
  let b : ℝ := -1080/1109
  let I₁ (g h : TabiaSymmetricInput) := tabiaPartyIdentityEntry (g,r.1) (h,t.1)
  let I₂ (g h : TabiaSymmetricInput) := tabiaPartyIdentityEntry (h,r.2) (g,t.2)
  let S₁ (g h : TabiaSymmetricInput) := tabiaScaledSwapEntry (g,r.1) (h,t.1)
  let S₂ (g h : TabiaSymmetricInput) := tabiaScaledSwapEntry (h,r.2) (g,t.2)
  have hI₂ (g h : TabiaSymmetricInput) :
      tabiaPartyIdentityEntry (h,t.2) (g,r.2) = I₂ g h := by
    simp only [tabiaPartyIdentityEntry,I₂,Prod.mk.injEq]
    simp only [eq_comm]
  have h (g h : TabiaSymmetricInput) :
      (seedWeight g : ℂ) *
        ((tabiaAliceOccupationChoi c (g,r.1) (h,t.1) *
          tabiaBobOccupationChoi b (g,r.2) (h,t.2)) * (seedWeight h : ℂ)) =
      (1 : ℂ)*(I₁ g h : ℂ)*(I₂ g h : ℂ) +
        ((c : ℂ)/12)*(S₁ g h : ℂ)*(I₂ g h : ℂ) +
        ((b : ℂ)/12)*(I₁ g h : ℂ)*(S₂ g h : ℂ) +
        ((c : ℂ)*(b : ℂ)/144)*(S₁ g h : ℂ)*(S₂ g h : ℂ) := by
    calc
      _ = ((seedWeight g : ℂ) * tabiaAliceOccupationChoi c (g,r.1) (h,t.1)) *
            ((seedWeight h : ℂ) * tabiaBobOccupationChoi b (g,r.2) (h,t.2)) := by ring
      _ = ((I₁ g h : ℂ) + ((c : ℂ)/12)*(S₁ g h : ℂ)) *
          ((I₂ g h : ℂ) + ((b : ℂ)/12)*(S₂ g h : ℂ)) := by
        have hA := alice_weighted_entry c (g,r.1) (h,t.1)
        have hB := bob_weighted_entry b (g,r.2) (h,t.2)
        simp only [Prod.fst,Prod.snd,hI₂] at hA hB
        exact congrArg₂ (· * ·) hA hB
      _ = _ := by ring
  have hs : (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput, (seedWeight g : ℂ) *
        ((tabiaAliceOccupationChoi c (g,r.1) (h,t.1) *
          tabiaBobOccupationChoi b (g,r.2) (h,t.2)) * (seedWeight h : ℂ))) =
      (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput,
        ((1 : ℂ)*(I₁ g h : ℂ)*(I₂ g h : ℂ) +
         ((c : ℂ)/12)*(S₁ g h : ℂ)*(I₂ g h : ℂ) +
         ((b : ℂ)/12)*(I₁ g h : ℂ)*(S₂ g h : ℂ) +
         ((c : ℂ)*(b : ℂ)/144)*(S₁ g h : ℂ)*(S₂ g h : ℂ))) :=
    Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun h' _ => h g h'))
  change (∑ g : TabiaSymmetricInput, ∑ h : TabiaSymmetricInput, (seedWeight g : ℂ) *
        ((tabiaAliceOccupationChoi c (g,r.1) (h,t.1) *
          tabiaBobOccupationChoi b (g,r.2) (h,t.2)) * (seedWeight h : ℂ))) = _
  rw [hs]
  simp only [Finset.sum_add_distrib,cast_double_sum_mul,cast_double_sum,one_mul]
  simp only [I₁,I₂,S₁,S₂,tabia_identity_identity_moment,tabia_swap_identity_moment,
    tabia_identity_swap_moment,tabia_swap_swap_moment tabia_spectator_output_moment.2,pair_eq_swap]
  have hn := congrArg (fun M : Matrix FixedWernerPair FixedWernerPair ℝ => (M r t : ℂ))
      tabia_seed_moment_matrix.2
  simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add]
    at hn
  rw [Matrix.smul_apply,Matrix.map_apply,Complex.real_smul,← hn]
  unfold c b
  split_ifs <;>
    norm_num [tabiaSeedIdentityCoefficient,tabiaSeedFlipCoefficient,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul] <;> ring

private theorem werner_swap_entry (b : ℝ) (r t : FixedWernerPair) :
    qutritWernerState b r.swap t.swap = qutritWernerState b r t := by
  rcases r with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  simp only [Prod.swap_prod_mk,qutritWernerState,Matrix.of_apply,Prod.mk.injEq,Prod.fst,Prod.snd,
    and_comm]

/-- The physical flagged local product outputs a positive multiple of
the normalized three-dimensional Werner seed at the kernel anchor. -/
theorem tabia_physical_seed_output :
    let A := tabiaAliceOccupationChoi (11235000/754973)
    let B := tabiaBobOccupationChoi (-1080/1109)
    let U : Matrix TabiaFlaggedIndex FixedWernerPair ℂ := faisalColumns (star tabiaKernelAnchor)
    0 < (2*tabiaSeedOutputTrace) ∧
      faisalCompression (faisalProductChoi (tabiaFlaggedLocalChoi A B)
        (tabiaFlaggedLocalChoi B A)) U U =
        (2*tabiaSeedOutputTrace) •
          (qutritWernerState tabiaQutritSeedParameter).map Complex.ofReal := by
  dsimp only
  constructor
  · exact mul_pos (by norm_num) tabia_seed_moment_matrix.1
  · have hu : tabiaKernelAnchor = occupationAnchor (fun g : TabiaFlaggedInput => seedWeight g.2) := by
      funext p
      simp only [tabiaKernelAnchor,occupationAnchor,tabiaAnchorWeight,seedWeight,
        tabia_core_multiplicity_formula,tabiaOccupationMultiplicity]
    rw [hu]
    apply Matrix.ext
    intro r t
    rw [tabia_flagged_anchor_output_entry,tabia_unflagged_seed_output]
    simp only [Matrix.smul_apply,Matrix.map_apply,Complex.real_smul,werner_swap_entry,
      Complex.ofReal_mul]
    push_cast
    ring

end WernerNPT.Tabia
