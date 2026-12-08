import WernerNPT.TabiaQutritDiagrams
import WernerNPT.TabiaFactoredCompression
import Mathlib.Data.Matrix.Basic

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

abbrev TabiaSymmetricInput := FiniteHistogram (Fin 3) 12
abbrev TabiaCoreBasis := (TabiaSymmetricInput × TabiaSymmetricInput) × (Fin 3 × Fin 3)
abbrev TabiaMatchedBasis := Bool × TabiaCoreBasis

/-- The four occupation records are Alice's input, Bob's input,
Alice's output, and Bob's output, in that order. -/
def tabiaCoreOccupation (i : TabiaCoreBasis) (g : Fin 4) (a : Fin 3) : ℕ :=
  if g=0 then (i.1.1.val a).val
  else if g=1 then (i.1.2.val a).val
  else if g=2 then (if i.2.1=a then 1 else 0)
  else if i.2.2=a then 1 else 0

/-- The (d)-th integer pairing matrix on the physical occupation
labels. -/
noncomputable def tabiaCoreDiagramOfPermutation (π : Equiv.Perm TabiaSite) :
    Matrix TabiaCoreBasis TabiaCoreBasis ℕ :=
  diagramOccupationCompression tabiaInputTransposeSites π tabiaSiteGroup tabiaCoreOccupation

noncomputable def tabiaCoreDiagram (d : TabiaDiagram) :
    Matrix TabiaCoreBasis TabiaCoreBasis ℕ :=
  tabiaCoreDiagramOfPermutation (tabiaDiagramPermutation d)

/-- Diagonal and off-diagonal integer numerators of the matched
flag defect. -/
noncomputable def tabiaCoreDefectNumerator : Matrix TabiaCoreBasis TabiaCoreBasis ℤ :=
  Matrix.of fun i j => ∑ d, tabiaDefectNumerator d * (tabiaCoreDiagram d i j : ℤ)

noncomputable def tabiaCoreCrossNumerator : Matrix TabiaCoreBasis TabiaCoreBasis ℤ :=
  Matrix.of fun i j => ∑ d, tabiaCrossNumerator d * (tabiaCoreDiagram d i j : ℤ)

def tabiaCoreOutputSwap (i : TabiaCoreBasis) : TabiaCoreBasis :=
  (i.1,i.2.2,i.2.1)

noncomputable def tabiaMatchedDefectNumerator : Matrix TabiaMatchedBasis TabiaMatchedBasis ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | false, false => tabiaCoreDefectNumerator i.2 j.2
    | false, true => tabiaCoreCrossNumerator i.2 j.2
    | true, false => tabiaCoreCrossNumerator j.2 i.2
    | true, true => tabiaCoreDefectNumerator (tabiaCoreOutputSwap i.2) (tabiaCoreOutputSwap j.2)

end WernerNPT.Tabia
