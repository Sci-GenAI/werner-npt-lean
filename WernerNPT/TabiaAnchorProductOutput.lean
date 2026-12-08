import WernerNPT.TabiaWeightedAnchor
import WernerNPT.FaisalRankOneEffects

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem occupation_anchor_sum {m : Type*} [Fintype m] [DecidableEq m]
    (w : m → ℝ) (f : m × m → ℂ) :
    (∑ p : m × m, occupationAnchor w p * f p) = ∑ i : m, (w i : ℂ) * f (i,i) := by
  rw [Fintype.sum_prod_type]
  simp only [occupationAnchor,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem occupation_anchor_real {m : Type*} [DecidableEq m]
    (w : m → ℝ) (p : m × m) :
    star (occupationAnchor w p)=occupationAnchor w p := by
  by_cases h : p.1=p.2 <;> simp [occupationAnchor,h]

/-- Compression with a real diagonal occupation anchor sums only
over the common input occupations of each row and column. -/
theorem tabia_occupation_anchor_compression_entry
    {m η : Type*} [Fintype m] [Fintype η] [DecidableEq m] [DecidableEq η]
    (M : Matrix ((m × m) × η) ((m × m) × η) ℂ) (w : m → ℝ) (r t : η) :
    faisalCompression M (faisalColumns (star (occupationAnchor w)))
        (faisalColumns (star (occupationAnchor w))) r t =
      ∑ i : m, ∑ j : m, (w i : ℂ) * (M ((i,i),r) ((j,j),t) * (w j : ℂ)) := by
  rw [faisal_column_entry]
  simp only [Pi.star_apply,star_star,occupation_anchor_real]
  calc
    _ = ∑ a : m × m, occupationAnchor w a *
        (∑ b : m × m, occupationAnchor w b * M (a,r) (b,t)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_comm (occupationAnchor w b)]
    _ = ∑ i : m, (w i : ℂ) * (∑ j : m, (w j : ℂ) * M ((i,i),r) ((j,j),t)) := by
      rw [occupation_anchor_sum]
      simp only [occupation_anchor_sum]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (w j : ℂ)]

/-- The output matrix entries reduce to the weighted product of the
two local Choi entries on the same pair of input occupations. -/
theorem tabia_occupation_anchor_product_entry
    {m η β : Type*} [Fintype m] [Fintype η] [Fintype β]
    [DecidableEq m] [DecidableEq η] [DecidableEq β]
    (A : Matrix (m × η) (m × η) ℂ) (B : Matrix (m × β) (m × β) ℂ)
    (w : m → ℝ) (r t : η × β) :
    faisalCompression (faisalProductChoi A B) (faisalColumns (star (occupationAnchor w)))
        (faisalColumns (star (occupationAnchor w))) r t =
      ∑ i : m, ∑ j : m, (w i : ℂ) *
        ((A (i,r.1) (j,t.1) * B (i,r.2) (j,t.2)) * (w j : ℂ)) := by
  rw [tabia_occupation_anchor_compression_entry]
  rfl

end WernerNPT.Tabia
