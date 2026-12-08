import WernerNPT.TabiaQutritNegativeCross
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace WernerNPT.Tabia

/-- Charge contributed by an edge color to one physical matrix
side. The transpose input has charge -1 and other sites +1. -/
def tabiaEdgeCharge (side : Bool) (z : TabiaEdge) : ℤ :=
  (if z.1.1=side then (if z.1.2=0 then -1 else 1) else 0) +
    (if z.2.1=side then (if z.2.2=0 then -1 else 1) else 0)

/-- Allowed same-side groups carry no net charge. The two
crossing groups have the indicated common charge on both sides. -/
theorem tabia_allowed_edge_charge (side : Bool) (z : TabiaEdge) (hz : TabiaAllowedEdge z) :
    tabiaEdgeCharge side z =
      if diagramEdgePart z=0 then (if z=tabiaNegativeCrossEdge then -1 else 1) else 0 := by
  rcases hz with h | ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · subst z
    cases side <;> norm_num [tabiaEdgeCharge,tabiaNegativeCrossEdge,diagramEdgePart]
  · have hn : z≠tabiaNegativeCrossEdge := by
      intro he
      simpa [he,tabiaNegativeCrossEdge] using h₁
    cases side <;> norm_num [tabiaEdgeCharge,diagramEdgePart,hn,h₁,h₂,h₃,h₄]
  · cases side <;> norm_num [tabiaEdgeCharge,diagramEdgePart,h₁,h₂,h₃,h₄]
  · cases side <;> norm_num [tabiaEdgeCharge,diagramEdgePart,h₁,h₂,h₃,h₄]

/-- For any histogram of a physical qutrit pairing, only
crossings contribute to the charge on either side. -/
theorem tabia_histogram_charge_from_crossings (d : TabiaDiagram)
    (h : ∀ z : TabiaEdge, DiagramGroupHistogram (χ := Fin 3)
      tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup z)
    (side : Bool) (a : Fin 3) :
    (∑ z : TabiaEdge, tabiaEdgeCharge side z * ((h z).val a).val) =
      ∑ z : TabiaEdge, (if diagramEdgePart z=0 then
        if z=tabiaNegativeCrossEdge then -1 else 1 else 0) * (((h z).val a).val : ℤ) := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : TabiaAllowedEdge z
  · rw [tabia_allowed_edge_charge side z hz]
  · have hp := ((h z).val a).isLt
    have hs := tabia_disallowed_edge_size_zero d z hz
    have he : ((h z).val a).val=0 := by omega
    simp [he]

/-- Signed charge computed directly from a physical occupation row. -/
def tabiaOccupationCharge (profile : Fin 4 → Fin 3 → ℕ) (a : Fin 3) : ℤ :=
  ∑ g : Fin 4, (if g=0 then -1 else 1) * (profile g a : ℤ)

/-- The physical row or column occupation represented by a complete
table of edge histograms. -/
def tabiaHistogramOccupation (d : TabiaDiagram)
    (h : ∀ z : TabiaEdge, DiagramGroupHistogram (χ := Fin 3)
      tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup z)
    (side : Bool) : Fin 4 → Fin 3 → ℕ :=
  fun g a => ∑ z : TabiaEdge, histogramColorAt tabiaInputTransposeSites
    (tabiaDiagramPermutation d) tabiaSiteGroup z (h z) side g a

theorem tabia_occupation_charge_from_crossings (d : TabiaDiagram)
    (h : ∀ z : TabiaEdge, DiagramGroupHistogram (χ := Fin 3)
      tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup z)
    (side : Bool) (a : Fin 3) :
    tabiaOccupationCharge (tabiaHistogramOccupation d h side) a =
      ∑ z : TabiaEdge,
        (if diagramEdgePart z=0 then if z=tabiaNegativeCrossEdge then -1 else 1 else 0) *
          (((h z).val a).val : ℤ) := by
  classical
  rw [← tabia_histogram_charge_from_crossings d h side a]
  unfold tabiaOccupationCharge tabiaHistogramOccupation
  simp_rw [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have he (x : Bool × Fin 4) :
      (∑ g : Fin 4, (if g=0 then (-1 : ℤ) else 1) *
          (if x=(side,g) then ((h z).val a).val else 0 : ℕ)) =
        (if x.1=side then (if x.2=0 then -1 else 1) else 0) *
          (((h z).val a).val : ℤ) := by
    by_cases hx : x.1=side <;>
      simp [Prod.ext_iff,hx,mul_ite,Finset.sum_ite_eq,eq_comm]
  simp only [histogramColorAt,Nat.cast_add,mul_add,Finset.sum_add_distrib,tabiaEdgeCharge,
    add_mul]
  rw [he z.1,he z.2]

/-- The ordinary crossing counts are accumulated before the
single dual crossing group is inferred. -/
def tabiaPositiveCrossColors (d : TabiaDiagram)
    (h : ∀ z : TabiaEdge, DiagramGroupHistogram (χ := Fin 3)
      tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup z)
    (a : Fin 3) : ℕ :=
  ∑ z : TabiaEdge, if diagramEdgePart z=0 ∧ z≠tabiaNegativeCrossEdge then
    ((h z).val a).val else 0

theorem tabia_occupation_charge_split (d : TabiaDiagram)
    (h : ∀ z : TabiaEdge, DiagramGroupHistogram (χ := Fin 3)
      tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup z)
    (side : Bool) (a : Fin 3) :
    tabiaOccupationCharge (tabiaHistogramOccupation d h side) a =
      (tabiaPositiveCrossColors d h a : ℤ) -
        (((h tabiaNegativeCrossEdge).val a).val : ℤ) := by
  classical
  rw [tabia_occupation_charge_from_crossings]
  unfold tabiaPositiveCrossColors
  rw [Nat.cast_sum]
  let count (z : TabiaEdge) : ℤ := ((h z).val a).val
  change _ = (∑ z : TabiaEdge,
    (↑(if diagramEdgePart z=0 ∧ z≠tabiaNegativeCrossEdge then ((h z).val a).val else 0) : ℤ)) -
      count tabiaNegativeCrossEdge
  have hn : (∑ z : TabiaEdge, if z=tabiaNegativeCrossEdge then count z else 0) =
      count tabiaNegativeCrossEdge := by simp
  rw [← hn,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases he : z=tabiaNegativeCrossEdge
  · subst z
    norm_num [tabiaNegativeCrossEdge,diagramEdgePart,count] <;> rfl
  · by_cases hc : diagramEdgePart z=0 <;> simp [he,hc,count]

/-- The balanced charge constraint removes the loop over the single
negative crossing group. The lookup uses natural counts even though
the physical charge is signed. -/
theorem sum_inferred_signed_cross {R : Type*} [AddCommMonoid R]
    (positive target : Fin 3 → ℕ) (n : ℕ)
    (f : FiniteHistogram (Fin 3) n → R) :
    (∑ h, if ∀ a : Fin 3, (positive a : ℤ)-(((h.val a).val : ℕ) : ℤ)=(target a : ℤ)
      then f h else 0) =
      (inferNegativeCross positive target n).elim 0 f := by
  have hEq (h : FiniteHistogram (Fin 3) n) :
      (∀ a : Fin 3, (positive a : ℤ)-(((h.val a).val : ℕ) : ℤ)=(target a : ℤ)) ↔
        ∀ a, positive a=(h.val a).val+target a :=
    ⟨fun h a => by have ha := h a; omega,fun h a => by have ha := h a; omega⟩
  rw [← sum_inferred_negative_cross positive target n f]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : ∀ a, positive a=(h.val a).val+target a
  · rw [if_pos ((hEq h).2 hh),if_pos hh]
  · rw [if_neg (fun hs => hh ((hEq h).1 hs)),if_neg hh]

end WernerNPT.Tabia
