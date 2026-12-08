import WernerNPT.TabiaOneBodyBracket
import WernerNPT.TabiaOccupationRaisingAction

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem color_mul_reversed (i j : Fin 3) :
    tabiaColorGenerator i j * tabiaColorGenerator j i = tabiaColorGenerator i i := by
  apply Matrix.ext
  intro r t
  by_cases hr : r=i <;> by_cases ht : t=i <;>
    simp [Matrix.mul_apply, tabiaColorGenerator, hr, ht, Finset.sum_ite_eq']

private theorem color_diagonal (i : Fin 3) :
    tabiaColorGenerator i i = diagonal (fun a => if a=i then (1 : ℂ) else 0) := by
  apply Matrix.ext
  intro r t
  by_cases hr : r=i <;> by_cases ht : t=i <;> by_cases hrt : r=t <;>
    simp_all [tabiaColorGenerator, Matrix.diagonal_apply]

/-- The one-site root commutator is the difference of the two
color projectors. -/
theorem tabia_color_generator_bracket (i j : Fin 3) :
    tabiaColorGenerator i j * tabiaColorGenerator j i -
      tabiaColorGenerator j i * tabiaColorGenerator i j =
      diagonal (fun a => (if a=i then (1 : ℂ) else 0)-(if a=j then 1 else 0)) := by
  rw [color_mul_reversed i j, color_mul_reversed j i, color_diagonal i, color_diagonal j]
  exact (Matrix.diagonal_sub (fun a : Fin 3 => if a=i then (1 : ℂ) else 0)
    (fun a : Fin 3 => if a=j then (1 : ℂ) else 0))

private theorem diagram_one_body_diagonal {ι χ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq χ] (u : χ → ℂ) :
    diagramOneBodySum (ι := ι) (diagonal u) =
      diagonal (fun x : ι → χ => ∑ k, u (x k)) := by
  classical
  apply Matrix.ext
  intro x y
  by_cases he : x=y
  · subst y
    simp [diagramOneBodySum, Matrix.diagonal_apply]
  · rw [Matrix.diagonal_apply, if_neg he]
    change (∑ k, if ∀ l, l≠k → x l=y l then (diagonal u) (x k) (y k) else 0) = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : x k=y k
    · have hn : ¬ ∀ l, l≠k → x l=y l := by
        intro h
        apply he
        funext l
        by_cases hl : l=k
        · subst l
          exact hk
        · exact h l hl
      exact if_neg hn
    · simp [Matrix.diagonal_apply, hk]

/-- On a physical word the root commutator measures the signed
difference of the occupations of the two colors. -/
theorem tabia_word_color_generator_bracket (n : ℕ) (i j : Fin 3) :
    diagramOneBodySum (ι := Fin n) (tabiaColorGenerator i j) *
      diagramOneBodySum (ι := Fin n) (tabiaColorGenerator j i) -
    diagramOneBodySum (ι := Fin n) (tabiaColorGenerator j i) *
      diagramOneBodySum (ι := Fin n) (tabiaColorGenerator i j) =
    diagonal (fun w : Fin n → Fin 3 => (wordColorCount w i : ℂ) - (wordColorCount w j : ℂ)) := by
  rw [diagram_one_body_fin_bracket, tabia_color_generator_bracket, diagram_one_body_diagonal]
  apply congrArg diagonal
  funext w
  simp only [Finset.sum_sub_distrib, wordColorCount, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one]

end WernerNPT.Tabia
