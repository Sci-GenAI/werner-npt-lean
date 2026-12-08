import WernerNPT.TabiaOccupationUpdate
import WernerNPT.TabiaInfinitesimalCovariance
import WernerNPT.TabiaSymmetricLocalChoi

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

variable {ι χ : Type*} [Fintype ι] [Fintype χ] [DecidableEq ι] [DecidableEq χ]

/-- The one-site generator taking color j to color i. -/
def tabiaColorGenerator (i j : χ) : Matrix χ χ ℂ :=
  Matrix.of fun x y => if x=i ∧ y=j then 1 else 0

/-- The generator in unnormalized occupation coordinates. Its
nonzero coefficient counts occurrences of the new color in the target. -/
def tabiaOccupationGenerator (i j : χ) :
    Matrix (FiniteHistogram χ (Fintype.card ι)) (FiniteHistogram χ (Fintype.card ι)) ℂ :=
  Matrix.of fun target source =>
    if ∀ a : χ, (target.val a).val + (if j=a then 1 else 0) =
        (source.val a).val + (if i=a then 1 else 0)
    then ((target.val i).val : ℂ) else 0

private theorem site_generator_summand (x : ι → χ)
    (source : FiniteHistogram χ (Fintype.card ι)) (i j : χ) (k : ι) :
    (∑ y : ι → χ, (if ∀ l, l≠k → x l=y l then
      (if x k=i ∧ y k=j then (1 : ℂ) else 0) else 0) *
        (if diagramHistogram y=source then 1 else 0)) =
      ((if x k=i ∧ diagramHistogram (Function.update x k j)=source then 1 else 0 : ℕ) : ℂ) := by
  classical
  let y₀ := Function.update x k j
  have h₀ : ∀ l, l≠k → x l=y₀ l := by
    intro l hl
    simp [y₀,Function.update_of_ne hl]
  have hy₀ : y₀ k=j := by simp [y₀]
  rw [Finset.sum_eq_single y₀]
  · rw [if_pos h₀]
    simp only [hy₀,and_true,eq_self]
    change (if x k=i then (1 : ℂ) else 0)*(if diagramHistogram y₀=source then 1 else 0) =
      ((if x k=i ∧ diagramHistogram y₀=source then 1 else 0 : ℕ) : ℂ)
    by_cases hx : x k=i <;> by_cases hg : diagramHistogram y₀=source <;> simp [hx,hg]
  · intro y _ hne
    by_cases he : ∀ l, l≠k → x l=y l
    · have hnot : y k≠j := by
        intro h
        apply hne
        funext l
        by_cases hl : l=k
        · subst l
          exact h.trans hy₀.symm
        · exact (he l hl).symm.trans (h₀ l hl)
      simp [he,hnot]
    · simp [he]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- The occupation generator is the restriction of the physical
one-body word generator to the symmetric occupation columns. -/
theorem tabia_occupation_generator_intertwines (i j : χ) :
    diagramOneBodySum (ι := ι) (tabiaColorGenerator i j) * occupationColumns diagramHistogram =
      occupationColumns diagramHistogram * tabiaOccupationGenerator (ι := ι) i j := by
  classical
  ext x source
  rw [Matrix.mul_apply,Matrix.mul_apply]
  have hColumn :
      (∑ t : FiniteHistogram χ (Fintype.card ι),
        occupationColumns diagramHistogram x t * tabiaOccupationGenerator (ι := ι) i j t source) =
      tabiaOccupationGenerator (ι := ι) i j (diagramHistogram x) source := by
    simp only [occupationColumns,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [hColumn]
  simp only [diagramOneBodySum,Matrix.of_apply,tabiaColorGenerator,occupationColumns,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ι → χ)))]
  simp only [site_generator_summand,← Nat.cast_sum,occupation_raising_entry]
  change ((if OccupationMoves source x i j then wordColorCount x i else 0 : ℕ) : ℂ) =
    if OccupationMoves source x i j then (wordColorCount x i : ℂ) else 0
  split_ifs <;> simp

/-- The physical generator has the conjugate-transpose corresponding
to exchanging its source and target colors. -/
theorem tabia_color_word_adjoint (i j : χ) :
    (diagramOneBodySum (ι := ι) (tabiaColorGenerator i j))ᴴ =
      diagramOneBodySum (ι := ι) (tabiaColorGenerator j i) := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply,diagramOneBodySum,Matrix.of_apply,tabiaColorGenerator,
    star_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : (∀ l : ι, l≠k → y l=x l) ↔ (∀ l : ι, l≠k → x l=y l) := by
    constructor <;> intro he l hl <;> exact (he l hl).symm
  simp only [h,and_comm]
  split_ifs <;> simp only [star_one,star_zero]

end WernerNPT.Tabia
