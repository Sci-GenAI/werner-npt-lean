import WernerNPT.TabiaMatchedAssembly
import WernerNPT.TabiaThirdTestCrossAssembly
import WernerNPT.TabiaThirdTestSwappedDiagonal
import WernerNPT.TabiaInputTransposeCountsVerified
import WernerNPT.TabiaAdjointCountsVerified

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxRecDepth 5000
set_option maxHeartbeats 300000

private noncomputable def weightedEntry (q : TabiaDiagram → ℤ) (r t : TabiaCoreBasis) : ℤ :=
  ∑ d, q d * (tabiaCoreDiagram d r t : ℤ)

private theorem assembly_entry (q : Fin 3) (f g : Bool) (r t : TabiaCoreBasis) :
    tabiaMatchedAssemblyMatrix q (f,r) (g,t) =
      match f,g with
      | false,false => weightedEntry (tabiaAssemblyScaledDiagonal q) r t
      | false,true => weightedEntry (tabiaAssemblyScaledCross q) r t
      | true,false => weightedEntry (tabiaAssemblyScaledCross q) t r
      | true,true => weightedEntry (tabiaAssemblyScaledDiagonal q ∘ tabiaAssemblyOutputSwap) r t := rfl

private theorem defect_entry (f g : Bool) (r t : TabiaCoreBasis) :
    tabiaMatchedDefectNumerator (f,r) (g,t) =
      match f,g with
      | false,false => tabiaCoreDefectNumerator r t
      | false,true => tabiaCoreCrossNumerator r t
      | true,false => tabiaCoreCrossNumerator t r
      | true,true => tabiaCoreDefectNumerator (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) := rfl

private theorem transpose_pair_swap (r t : TabiaCoreBasis) :
    tabiaInputTransposePair t r = (tabiaInputTransposePair r t).swap := rfl

private theorem third_entry (f g : Bool) (r t : TabiaCoreBasis) :
    let p := tabiaInputTransposePair r t
    2 * tabiaMatchedAssemblyMatrix 2 (f,r) (g,t) =
      tabiaMatchedAssemblyMatrix 1 (g,p.1) (f,p.2) -
        837265057 * tabiaMatchedDefectNumerator (g,p.1) (f,p.2) := by
  let p := tabiaInputTransposePair r t
  change 2 * tabiaMatchedAssemblyMatrix 2 (f,r) (g,t) =
      tabiaMatchedAssemblyMatrix 1 (g,p.1) (f,p.2) -
        837265057 * tabiaMatchedDefectNumerator (g,p.1) (f,p.2)
  rw [assembly_entry 2 f g r t,assembly_entry 1 g f p.1 p.2,defect_entry]
  cases f <;> cases g
  · exact tabia_third_test_diagonal_of_checks tabia_input_transpose_counts_verified r t
  · exact tabia_third_cross_after_transpose tabia_input_transpose_counts_verified tabia_adjoint_counts_verified r t
  · have h := tabia_third_cross_after_transpose tabia_input_transpose_counts_verified tabia_adjoint_counts_verified t r
    rw [transpose_pair_swap r t] at h
    exact h
  · exact tabia_third_swapped_diagonal tabia_input_transpose_counts_verified r t

/-- Integer assembly of the third test implements physical input
transpose with the correct exchanged flags and common denominator. -/
theorem tabia_third_test_integer_entry_assembly :
    (2 : ℤ) • tabiaMatchedAssemblyMatrix 2 =
      Matrix.of (fun r t : TabiaMatchedBasis =>
        let p := tabiaInputTransposePair r.2 t.2
        (tabiaMatchedAssemblyMatrix 1 - (837265057 : ℤ) • tabiaMatchedDefectNumerator)
          (t.1,p.1) (r.1,p.2)) := by
  apply Matrix.ext
  rintro ⟨f,r⟩ ⟨g,t⟩
  exact third_entry f g r t

end WernerNPT.Tabia
