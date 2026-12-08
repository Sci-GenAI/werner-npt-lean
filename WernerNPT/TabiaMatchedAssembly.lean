import WernerNPT.TabiaAssemblyCoefficients
import WernerNPT.TabiaQutritMatrix

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- Arithmetic test matrix in the matched-flag basis. The second
diagonal uses the exchanged output labels. -/
noncomputable def tabiaMatchedAssemblyMatrix (test : Fin 3) :
    Matrix TabiaMatchedBasis TabiaMatchedBasis ℤ :=
  Matrix.of fun r t =>
    match r.1,t.1 with
    | false,false => ∑ d, tabiaAssemblyScaledDiagonal test d * (tabiaCoreDiagram d r.2 t.2 : ℤ)
    | false,true => ∑ d, tabiaAssemblyScaledCross test d * (tabiaCoreDiagram d r.2 t.2 : ℤ)
    | true,false => ∑ d, tabiaAssemblyScaledCross test d * (tabiaCoreDiagram d t.2 r.2 : ℤ)
    | true,true => ∑ d, tabiaAssemblyScaledDiagonal test (tabiaAssemblyOutputSwap d) *
        (tabiaCoreDiagram d r.2 t.2 : ℤ)

end WernerNPT.Tabia
