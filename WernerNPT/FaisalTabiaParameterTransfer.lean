import WernerNPT.WernerSignedPairFirstFailure

open Matrix
open scoped BigOperators

namespace WernerNPT

/-- Exact unnormalized Werner tilt of the small Tabia–Hsieh seed. -/
noncomputable def tabiaQutritSeedParameter : ℝ := 62500/187499

set_option exponentiation.threshold 1200 in
theorem tabia_qutrit_seed_covers_fixed_parameter :
    1/3 < fixedWernerParameter ∧ fixedWernerParameter < tabiaQutritSeedParameter := by
  norm_num [fixedWernerParameter,tabiaQutritSeedParameter]

set_option exponentiation.threshold 1200 in
/-- The seed's all-copy rank-two bound transfers to the fixed target
by a positive clamping expansion at the qutrit PPT boundary. -/
theorem fixed_candidate_of_tabia_seed
    (hSeed : ∀ n : ℕ, NPT.EP (Fin n) 3 tabiaQutritSeedParameter) :
    AllCopyFixedCandidate := by
  intro n C hC
  let g : ℝ := 1/187499
  let x : ℝ := (2:ℝ)^256/187499-1
  have hg : g < 8 := by norm_num [g]
  have hx : 0 ≤ x := by norm_num [x]
  have hseed : (1+g)/3=tabiaQutritSeedParameter := by norm_num [g,tabiaQutritSeedParameter]
  have htarget : (1+g/(1+x))/3=fixedWernerParameter := by
    norm_num [g,x,fixedWernerParameter]
  have hden : 0 < 9-3*tabiaQutritSeedParameter := by norm_num [tabiaQutritSeedParameter]
  have hclamp (S : Finset (Fin n)) : 0 ≤ wernerClampedQValue tabiaQutritSeedParameter C S := by
    apply werner_clamped_q_value_nonneg tabiaQutritSeedParameter hden C hC S
    let β := {i : Fin n // i ∉ S}
    let e : β ≃ Fin (Fintype.card β) := Fintype.equivOfCardEq (by simp)
    intro X hX
    let word (w : NPT.Idx (Fin (Fintype.card β)) 3) : NPT.Idx β 3 := fun i => w (e i)
    have hq : NPT.q tabiaQutritSeedParameter (X.submatrix word word) =
        NPT.q tabiaQutritSeedParameter X := werner_q_copy_reindex e _ hden X
    rw [←hq]
    apply hSeed (Fintype.card β)
    obtain ⟨A,B,rfl⟩ := hX
    exact ⟨A.submatrix word id,B.submatrix word id,rfl⟩
  have h := werner_clamped_weakening_expansion g x hg hx C
  rw [hseed,htarget] at h
  have hnonneg : 0 ≤ (1+x)^Fintype.card (Fin n)*NPT.q fixedWernerParameter C := by
    rw [h]
    exact Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hx _) (hclamp S)
  by_contra! hneg
  exact hnonneg.not_gt (mul_neg_of_pos_of_neg (pow_pos (by linarith) _) hneg)

end WernerNPT
