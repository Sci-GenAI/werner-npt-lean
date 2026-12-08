import WernerNPT.TabiaThirdTestEntries

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem sum_scale {I : Type*} [Fintype I] (a b : I → ℤ) (k : ℤ) :
    (∑ i, (k * a i) * b i) = k * (∑ i, a i * b i) := by
  simp only [Finset.mul_sum, mul_assoc]

private theorem second_cross_coefficient (d : TabiaDiagram) :
    tabiaAssemblyScaledCross 1 d = (-837265057 : ℤ) * tabiaCrossNumerator d := rfl

private theorem second_cross (r t : TabiaCoreBasis) :
    (∑ d, tabiaAssemblyScaledCross 1 d * (tabiaCoreDiagram d r t : ℤ)) =
      -837265057 * tabiaCoreCrossNumerator r t := by
  have hCore : tabiaCoreCrossNumerator = Matrix.of (fun i j : TabiaCoreBasis =>
      ∑ d : TabiaDiagram, tabiaCrossNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [hCore, Matrix.of_apply]
  simp only [second_cross_coefficient]
  exact sum_scale tabiaCrossNumerator (fun d : TabiaDiagram => (tabiaCoreDiagram d r t : ℤ)) (-837265057)

private theorem double_neg (k x : ℤ) : 2 * (-k * x) = -k*x-k*x := by ring

theorem tabia_third_cross_after_transpose
    (checksPT : ∀ d, tabiaInputTransposeCountsCheck d = true)
    (checksAdj : ∀ d, tabiaAdjointCountsCheck d = true) (r t : TabiaCoreBasis) :
    2 * (∑ d, tabiaAssemblyScaledCross 2 d * (tabiaCoreDiagram d r t : ℤ)) =
      (∑ d, tabiaAssemblyScaledCross 1 d *
        (tabiaCoreDiagram d (tabiaInputTransposePair r t).2 (tabiaInputTransposePair r t).1 : ℤ)) -
        837265057 * tabiaCoreCrossNumerator (tabiaInputTransposePair r t).2
          (tabiaInputTransposePair r t).1 := by
  rw [tabia_third_test_cross_of_checks checksPT checksAdj r t,
    second_cross (tabiaInputTransposePair r t).2 (tabiaInputTransposePair r t).1]
  exact double_neg _ _


end WernerNPT.Tabia
