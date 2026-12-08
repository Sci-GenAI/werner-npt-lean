import WernerNPT.TabiaThirdTestEntries
import WernerNPT.TabiaWeightedOutputSwap

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem transpose_pair_swap (r t : TabiaCoreBasis) :
    tabiaInputTransposePair (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) =
      (tabiaCoreOutputSwap (tabiaInputTransposePair r t).1,
        tabiaCoreOutputSwap (tabiaInputTransposePair r t).2) := rfl

theorem tabia_third_swapped_diagonal
    (checksPT : ∀ d, tabiaInputTransposeCountsCheck d = true) (r t : TabiaCoreBasis) :
    2 * (∑ d, tabiaAssemblyScaledDiagonal 2 (tabiaAssemblyOutputSwap d) *
      (tabiaCoreDiagram d r t : ℤ)) =
        (∑ d, tabiaAssemblyScaledDiagonal 1 (tabiaAssemblyOutputSwap d) *
          (tabiaCoreDiagram d (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2 : ℤ)) -
        837265057 * tabiaCoreDefectNumerator (tabiaCoreOutputSwap (tabiaInputTransposePair r t).1)
          (tabiaCoreOutputSwap (tabiaInputTransposePair r t).2) := by
  rw [← tabia_weighted_output_swap (tabiaAssemblyScaledDiagonal 2) r t]
  have h := tabia_third_test_diagonal_of_checks checksPT (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t)
  rw [transpose_pair_swap] at h
  simp only [Prod.fst, Prod.snd] at h
  rw [tabia_weighted_output_swap (tabiaAssemblyScaledDiagonal 1)
    (tabiaInputTransposePair r t).1 (tabiaInputTransposePair r t).2] at h
  exact h


end WernerNPT.Tabia
