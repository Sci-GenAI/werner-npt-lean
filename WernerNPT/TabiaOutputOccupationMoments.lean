import WernerNPT.TabiaQutritMatrix

open scoped BigOperators

namespace WernerNPT.Tabia

private def occupancy (s : TabiaSymmetricInput) (i : Fin 3) : ℕ :=
  (s.val i).val

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
/-- Integer occupation moments used for the four terms of the
unscaled qutrit Choi output. -/
theorem tabia_output_occupation_moments :
    Fintype.card TabiaSymmetricInput = 91 ∧
      (∀ i : Fin 3, (∑ s : TabiaSymmetricInput, occupancy s i) = 364) ∧
      (∀ i : Fin 3, (∑ s : TabiaSymmetricInput, occupancy s i * occupancy s i) = 2366) ∧
      (∀ i j : Fin 3, i ≠ j →
        (∑ s : TabiaSymmetricInput, occupancy s i * occupancy s j) = 1001) ∧
      (∀ i j : Fin 3, i ≠ j →
        (∑ s : TabiaSymmetricInput, occupancy s i * (occupancy s j + 1)) = 1365) := by
  decide +kernel

theorem tabia_occupation_first_moment (i : Fin 3) :
    (∑ s : TabiaSymmetricInput, (s.val i).val)=364 := by
  simpa only [occupancy] using tabia_output_occupation_moments.2.1 i

theorem tabia_occupation_square_moment (i : Fin 3) :
    (∑ s : TabiaSymmetricInput, (s.val i).val * (s.val i).val)=2366 := by
  simpa only [occupancy] using tabia_output_occupation_moments.2.2.1 i

theorem tabia_occupation_mixed_moment (i j : Fin 3) (h : i≠j) :
    (∑ s : TabiaSymmetricInput, (s.val i).val * (s.val j).val)=1001 := by
  simpa only [occupancy] using tabia_output_occupation_moments.2.2.2.1 i j h

/-- Normalize the identity and flip coefficients obtained from the
occupation moments at the two local Choi parameters. -/
theorem tabia_seed_output_coefficient_arithmetic :
    let b : ℚ := -1080/1109
    let c : ℚ := 11235000/754973
    let a : ℚ := 91 + (364/12 : ℚ)*(b+c) + b*c*(1001/144)
    let f : ℚ := b*c*(1365/144)
    let tr : ℚ := 9*a+3*f
    0<tr ∧ a/tr=187499/1499991 ∧ f/tr=-62500/1499991 := by
  norm_num

end WernerNPT.Tabia
