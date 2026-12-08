import WernerNPT.TabiaProductNumerator
import WernerNPT.TabiaWeightedOutputSwap

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem tabia_second_cross_coefficient (d : TabiaDiagram) :
    tabiaAssemblyScaledCross 1 d = -837265057*tabiaCrossNumerator d := rfl

private theorem sparse_product_sum (f : TabiaDiagram → ℤ) :
    (∑ d, tabiaSparseProductCoefficient d*f d) =
      3017168359405200000000000*f 397 + 44899468614000000000000000*f 374 -
      2938270359024000000000000*f 392 - 43725361680000000000000000*f 372 := by
  simp only [tabiaSparseProductCoefficient,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem tabia_second_diagonal_sum (f : TabiaDiagram → ℤ) :
    (∑ d, tabiaAssemblyScaledDiagonal 1 d * f d) =
      2*(3017168359405200000000000*f 397 + 44899468614000000000000000*f 374 -
        2938270359024000000000000*f 392 - 43725361680000000000000000*f 372) -
      837265057*(∑ d, tabiaDefectNumerator d * f d) := by
  calc
    _ = ∑ d, (2 * tabiaSparseProductCoefficient d - 837265057 * tabiaDefectNumerator d) * f d := by
      simp only [tabia_second_diag_coefficient]
    _ = 2 * (∑ d, tabiaSparseProductCoefficient d * f d) -
        837265057 * (∑ d, tabiaDefectNumerator d * f d) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [sparse_product_sum]

theorem tabia_second_cross_sum (f : TabiaDiagram → ℤ) :
    (∑ d, tabiaAssemblyScaledCross 1 d*f d) =
      -837265057*(∑ d, tabiaCrossNumerator d*f d) := by
  simp only [tabia_second_cross_coefficient,mul_assoc,Finset.mul_sum]


end WernerNPT.Tabia
