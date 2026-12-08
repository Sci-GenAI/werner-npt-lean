import WernerNPT.TabiaIntegralAnchorColumns

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

def tabiaCoreAnchorWeights (d : TabiaDiagram) : ℤ :=
  tabiaDefectNumerator d + tabiaCrossNumerator d

noncomputable def tabiaCoreAnchorIntegerMatrix : Matrix TabiaCoreBasis TabiaCoreBasis ℤ :=
  tabiaCoreDefectNumerator + tabiaCoreCrossNumerator

private theorem add_weights {d : Type*} [Fintype d] (a b f : d → ℤ) :
    (∑ i, a i*f i) + (∑ i, b i*f i) = ∑ i, (a i+b i)*f i := by
  simp only [add_mul,Finset.sum_add_distrib]

set_option maxRecDepth 5000 in
private theorem core_entry (r t : TabiaCoreBasis) :
    tabiaCoreAnchorIntegerMatrix r t =
      ∑ d, tabiaCoreAnchorWeights d * (tabiaCoreDiagram d r t : ℤ) := by
  have hD : tabiaCoreDefectNumerator = Matrix.of (fun i j : TabiaCoreBasis =>
    ∑ d : TabiaDiagram, tabiaDefectNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  have hC : tabiaCoreCrossNumerator = Matrix.of (fun i j : TabiaCoreBasis =>
    ∑ d : TabiaDiagram, tabiaCrossNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [tabiaCoreAnchorIntegerMatrix,Matrix.add_apply,hD,hC,Matrix.of_apply,Matrix.of_apply]
  exact add_weights tabiaDefectNumerator tabiaCrossNumerator
    (fun d => (tabiaCoreDiagram d r t : ℤ))

theorem tabia_core_anchor_integer_cast :
    tabiaCoreAnchorIntegerMatrix.map (Int.castRingHom ℂ) =
      tabiaWeightedCoreDiagram tabiaCoreAnchorWeights := by
  apply Matrix.ext
  intro r t
  rw [tabia_weighted_core_diagram_entry,Matrix.map_apply,Int.coe_castRingHom,core_entry]

end WernerNPT.Tabia
