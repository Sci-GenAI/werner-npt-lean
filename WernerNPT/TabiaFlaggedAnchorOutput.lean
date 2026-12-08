import WernerNPT.TabiaFlaggedProduct

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- The two matched flag values give the original output compression
and the compression with both output labels exchanged. -/
theorem tabia_flagged_anchor_output_entry {m η : Type*} [Fintype m] [Fintype η]
    [DecidableEq m] [DecidableEq η] (A B : Matrix (m × η) (m × η) ℂ)
    (w : m → ℝ) (r t : η × η) :
    let U := faisalColumns (star (occupationAnchor w))
    let V := faisalColumns (star (occupationAnchor (fun g : Bool × m => w g.2)))
    let M := faisalCompression (faisalProductChoi A B) U U
    faisalCompression (faisalProductChoi (tabiaFlaggedLocalChoi A B)
      (tabiaFlaggedLocalChoi B A)) V V r t = M r t + M r.swap t.swap := by
  dsimp only
  rw [tabia_occupation_anchor_product_entry,tabia_occupation_anchor_product_entry,
    tabia_occupation_anchor_product_entry]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,tabiaFlaggedLocalChoi,
    Matrix.of_apply,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
  conv_lhs => rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  rw [mul_comm (B (g,r.1) (h,t.1)) (A (g,r.2) (h,t.2))] <;> rfl

end WernerNPT.Tabia
