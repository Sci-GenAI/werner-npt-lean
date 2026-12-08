import WernerNPT.TabiaDominantWeightRows

open scoped BigOperators

namespace WernerNPT.Tabia

theorem tabia_core_weight_bounds (r : TabiaCoreBasis) (i : Fin 3) :
    -12 ≤ tabiaCoreWeight r i ∧ tabiaCoreWeight r i ≤ 14 := by
  rw [tabia_core_weight_entry]
  have ha := (r.1.1.val i).isLt
  have hb := (r.1.2.val i).isLt
  split_ifs <;> omega

/-- A core weight has total charge two, from the two physical
output colors. The two input charges cancel. -/
theorem tabia_core_weight_sum (r : TabiaCoreBasis) : (∑ i, tabiaCoreWeight r i) = 2 := by
  have ha : (∑ i : Fin 3, ((r.1.1.val i).val : ℤ)) = 12 := by
    exact_mod_cast r.1.1.property
  have hb : (∑ i : Fin 3, ((r.1.2.val i).val : ℤ)) = 12 := by
    exact_mod_cast r.1.2.property
  simp only [tabia_core_weight_entry, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ha, hb, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  norm_num

private def signedCoord (a : Fin 27) : ℤ := (a.val : ℤ) - 12

def tabiaWeightFromPair (p : Fin 27 × Fin 27) : TabiaWeight :=
  ![signedCoord p.1, signedCoord p.2, 2-signedCoord p.1-signedCoord p.2]

private def admissiblePair (p : Fin 27 × Fin 27) : Bool :=
  let w := tabiaWeightFromPair p
  decide (w 1 ≤ w 0 ∧ w 2 ≤ w 1 ∧ -12 ≤ w 2 ∧ w 2 ≤ 14)

/-- The dominant candidate list contains every physical dominant
weight. Each pair encodes its first two charged coordinates. -/
def tabiaDominantWeightPairs : List (Fin 27 × Fin 27) :=
  ((List.finRange 27).flatMap fun a => (List.finRange 27).map fun b => (a,b)).filter admissiblePair

theorem tabia_dominant_weight_count : tabiaDominantWeightPairs.length = 98 := by
  decide +kernel

theorem tabia_dominant_weight_covered (r : TabiaCoreBasis)
    (h0 : tabiaCoreWeight r 1 ≤ tabiaCoreWeight r 0)
    (h1 : tabiaCoreWeight r 2 ≤ tabiaCoreWeight r 1) :
    ∃ p ∈ tabiaDominantWeightPairs, tabiaWeightFromPair p = tabiaCoreWeight r := by
  let w := tabiaCoreWeight r
  let code (a : Fin 3) : Fin 27 :=
    ⟨(w a + 12).toNat, by have := tabia_core_weight_bounds r a; dsimp [w] at *; omega⟩
  have hc (a : Fin 3) : signedCoord (code a) = w a := by
    have h := tabia_core_weight_bounds r a
    dsimp only [signedCoord, code, w] at *
    omega
  have hs := tabia_core_weight_sum r
  rw [Fin.sum_univ_three] at hs
  have he : tabiaWeightFromPair (code 0,code 1) = w := by
    funext i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · change (2-signedCoord (code 0)-signedCoord (code 1)) = w 2
      rw [hc, hc]
      dsimp only [w]
      omega
  refine ⟨(code 0,code 1), ?_, he⟩
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_flatMap.mpr ⟨code 0, List.mem_finRange _,
      List.mem_map.mpr ⟨code 1, List.mem_finRange _, rfl⟩⟩
  · simp only [admissiblePair, he, decide_eq_true_eq]
    exact ⟨h0, h1, (tabia_core_weight_bounds r 2).1, (tabia_core_weight_bounds r 2).2⟩

end WernerNPT.Tabia
