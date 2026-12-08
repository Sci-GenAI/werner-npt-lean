import WernerNPT.TabiaScaledSwapMoments
import WernerNPT.TabiaQutritAnchor

open scoped BigOperators

namespace WernerNPT.Tabia

theorem tabia_scaled_alice_swap_entry (r t : TabiaPartyOccupation) :
    (12 : ℂ) * (tabiaPartyDiagram tabiaAlicePartyTransposeSites true r t : ℂ) =
      (tabiaCoreMultiplicity r.1 : ℂ) * (tabiaScaledSwapEntry r t : ℂ) := by
  rcases r with ⟨g,x⟩
  rcases t with ⟨h,y⟩
  by_cases hc : tabiaCompatiblePartyOccupations (g,x) (h,y)
  · obtain ⟨u,rfl,rfl⟩ := (tabia_compatible_iff_insert_heads g h x y).mp hc
    rw [tabia_swap_at_inserted_heads,tabiaScaledSwapEntry,if_pos hc]
    have he : (12 : ℂ) * (tabiaSpectatorMultiplicity u : ℂ) =
        (((tabiaInsertHead x u).val x).val : ℂ) *
          (tabiaCoreMultiplicity (tabiaInsertHead x u) : ℂ) := by
      exact_mod_cast tabia_head_multiplicity x u
    exact he.trans (mul_comm _ _)
  · rw [tabia_alice_party_swap_factorial,if_neg hc,tabiaScaledSwapEntry,if_neg hc]
    simp only [Nat.cast_zero,mul_zero]

/-- Normalizing an Alice swap by its row occupation replaces the
multinomial count with the corresponding small integer head count. -/
theorem tabia_normalized_alice_swap_entry (r t : TabiaPartyOccupation) :
    (tabiaCoreMultiplicity r.1 : ℂ)⁻¹ *
      (tabiaPartyDiagram tabiaAlicePartyTransposeSites true r t : ℂ) =
      (tabiaScaledSwapEntry r t : ℂ)/12 := by
  have hM : (tabiaCoreMultiplicity r.1 : ℂ) ≠ 0 := by
    rw [tabia_core_multiplicity_formula]
    exact_mod_cast (tabia_occupation_multiplicity_positive r.1).ne'
  apply (eq_div_iff (by norm_num : (12 : ℂ) ≠ 0)).mpr
  calc
    _ = (tabiaCoreMultiplicity r.1 : ℂ)⁻¹ *
        ((12 : ℂ) * (tabiaPartyDiagram tabiaAlicePartyTransposeSites true r t : ℂ)) := by ring
    _ = _ := by rw [tabia_scaled_alice_swap_entry,← mul_assoc,inv_mul_cancel₀ hM,one_mul]

theorem tabia_alice_party_swap_symmetric (r t : TabiaPartyOccupation) :
    tabiaPartyDiagram tabiaAlicePartyTransposeSites true r t =
      tabiaPartyDiagram tabiaAlicePartyTransposeSites true t r := by
  rcases r with ⟨g,x⟩
  rcases t with ⟨h,y⟩
  rw [tabia_swap_eq_spectator_sum,tabia_swap_eq_spectator_sum]
  simp only [and_comm,eq_comm]

/-- The Bob swap is normalized by the column occupation after its
output transpose. -/
theorem tabia_normalized_bob_swap_entry (r t : TabiaPartyOccupation) :
    (tabiaCoreMultiplicity t.1 : ℂ)⁻¹ *
      (tabiaPartyDiagram ∅ true r t : ℂ) =
      (tabiaScaledSwapEntry (t.1,r.2) (r.1,t.2) : ℂ)/12 := by
  rw [tabia_bob_party_swap_is_output_transpose,tabia_alice_party_swap_symmetric]
  exact tabia_normalized_alice_swap_entry (t.1,r.2) (r.1,t.2)

end WernerNPT.Tabia
