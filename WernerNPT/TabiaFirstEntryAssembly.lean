import WernerNPT.TabiaWeightedOutputSwap
import WernerNPT.TabiaMatchedAssembly
import WernerNPT.TabiaConcreteAnchorColumns

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

set_option maxRecDepth 5000
set_option maxHeartbeats 350000

private theorem weighted_add_single {I : Type*} [Fintype I] [DecidableEq I]
    (c m : I → ℤ) (p : I) (v : ℤ) :
    (∑ i, (c i + (if i=p then v else 0)) * m i) =
      (∑ i, c i * m i) + v * m p := by
  simp [add_mul,ite_mul,Finset.sum_add_distrib]

private theorem scale_diag_zero (d : TabiaDiagram) :
    tabiaAssemblyScaledDiagonal 0 d =
      tabiaDefectNumerator d + (if d=(24 : TabiaDiagram) then (tabiaDiagramDenominator : ℤ) else 0) := by
  have h : d.val=24 ↔ d=(24 : TabiaDiagram) := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  change tabiaDefectNumerator d + (if d.val=24 then (tabiaDiagramDenominator : ℤ) else 0) = _
  simp only [h]

private theorem scale_cross_zero (d : TabiaDiagram) :
    tabiaAssemblyScaledCross 0 d =
      tabiaCrossNumerator d + (if d=(24 : TabiaDiagram) then (tabiaDiagramDenominator : ℤ) else 0) := by
  have h : d.val=24 ↔ d=(24 : TabiaDiagram) := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  change tabiaCrossNumerator d + (if d.val=24 then (tabiaDiagramDenominator : ℤ) else 0) = _
  simp only [h]

private theorem completion_diag_zero (r t : TabiaCoreBasis) :
    (∑ d, tabiaAssemblyScaledDiagonal 0 d * (tabiaCoreDiagram d r t : ℤ)) =
      tabiaCoreDefectNumerator r t + (tabiaDiagramDenominator : ℤ) * (tabiaCoreDiagram 24 r t : ℤ) := by
  have hDef : tabiaCoreDefectNumerator =
      Matrix.of (fun (i j : TabiaCoreBasis) =>
        ∑ d : TabiaDiagram, tabiaDefectNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [hDef,Matrix.of_apply]
  simp only [scale_diag_zero]
  exact weighted_add_single tabiaDefectNumerator
    (fun d : TabiaDiagram => (tabiaCoreDiagram d r t : ℤ)) 24 (tabiaDiagramDenominator : ℤ)

private theorem completion_cross_zero (r t : TabiaCoreBasis) :
    (∑ d, tabiaAssemblyScaledCross 0 d * (tabiaCoreDiagram d r t : ℤ)) =
      tabiaCoreCrossNumerator r t + (tabiaDiagramDenominator : ℤ) * (tabiaCoreDiagram 24 r t : ℤ) := by
  have hDef : tabiaCoreCrossNumerator =
      Matrix.of (fun (i j : TabiaCoreBasis) =>
        ∑ d : TabiaDiagram, tabiaCrossNumerator d * (tabiaCoreDiagram d i j : ℤ)) := rfl
  rw [hDef,Matrix.of_apply]
  simp only [scale_cross_zero]
  exact weighted_add_single tabiaCrossNumerator
    (fun d : TabiaDiagram => (tabiaCoreDiagram d r t : ℤ)) 24 (tabiaDiagramDenominator : ℤ)

private theorem anchor_diagram_swap_outputs (r t : TabiaCoreBasis) :
    tabiaCoreDiagram 24 (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t) = tabiaCoreDiagram 24 r t := by
  have h : tabiaAssemblyOutputSwap 24=(24 : TabiaDiagram) := by decide +kernel
  exact (tabia_output_swap_diagram 24 r t).symm.trans
    (congrArg (fun d => tabiaCoreDiagram d r t) h)

private theorem anchor_diagram_transpose (r t : TabiaCoreBasis) :
    tabiaCoreDiagram 24 t r=tabiaCoreDiagram 24 r t := by
  rw [tabia_anchor_core_diagram_entry,tabia_anchor_core_diagram_entry]
  have h : (t.1.1=t.1.2 ∧ r.1.1=r.1.2 ∧ t.2=r.2) ↔
      (r.1.1=r.1.2 ∧ t.1.1=t.1.2 ∧ r.2=t.2) := by
    constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₂,h₁,h₃.symm⟩
  simp only [h,mul_comm]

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

private theorem first_entry (f g : Bool) (r t : TabiaCoreBasis) :
    tabiaMatchedAssemblyMatrix 0 (f,r) (g,t) =
      tabiaMatchedDefectNumerator (f,r) (g,t) +
        (tabiaDiagramDenominator : ℤ) * (tabiaCoreDiagram 24 r t : ℤ) := by
  rw [assembly_entry,defect_entry]
  cases f <;> cases g
  · exact completion_diag_zero r t
  · exact completion_cross_zero r t
  · exact (completion_cross_zero t r).trans
      (congrArg (fun k : ℕ => tabiaCoreCrossNumerator t r + (tabiaDiagramDenominator : ℤ)*(k : ℤ))
        (anchor_diagram_transpose r t))
  · exact (tabia_weighted_output_swap (tabiaAssemblyScaledDiagonal 0) r t).symm.trans
      ((completion_diag_zero (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t)).trans
        (congrArg (fun k : ℕ => tabiaCoreDefectNumerator (tabiaCoreOutputSwap r)
            (tabiaCoreOutputSwap t) + (tabiaDiagramDenominator : ℤ)*(k : ℤ))
          (anchor_diagram_swap_outputs r t)))

/-- The first integer assembly is the matched defect plus the actual
anchor completion. -/
theorem tabia_first_test_integer_entry_assembly :
    tabiaMatchedAssemblyMatrix 0 =
      tabiaMatchedDefectNumerator + Matrix.of
        (fun r t : TabiaMatchedBasis => (tabiaDiagramDenominator : ℤ) * (tabiaCoreDiagram 24 r.2 t.2 : ℤ)) := by
  apply Matrix.ext
  rintro ⟨f,r⟩ ⟨g,t⟩
  exact first_entry f g r t

private theorem cast_scaled_submatrix {m n : Type*}
    (D : Matrix m m ℤ) (P : Matrix n n ℕ) (f : m → n) (v : ℕ) :
    (D + Matrix.of (fun i j => (v : ℤ) * (P (f i) (f j) : ℤ))).map (fun x : ℤ => (x : ℂ)) =
      D.map (fun x : ℤ => (x : ℂ)) + (v : ℂ) • (P.map (fun x : ℕ => (x : ℂ))).submatrix f f := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.of_apply,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply]

/-- The first integer certificate is the physical Gram-completed
defect in matched coordinates at the common denominator. -/
theorem tabia_first_test_entry_assembly :
    (tabiaMatchedAssemblyMatrix 0).map (fun x : ℤ => (x : ℂ)) =
      tabiaMatchedDefectNumerator.map (fun x : ℤ => (x : ℂ)) +
      (tabiaDiagramDenominator : ℂ) • (tabiaMatchedAnchorColumns*tabiaMatchedAnchorColumnsᴴ) := by
  rw [tabia_first_test_integer_entry_assembly]
  have h := cast_scaled_submatrix tabiaMatchedDefectNumerator (tabiaCoreDiagram 24)
    (Prod.snd : TabiaMatchedBasis → TabiaCoreBasis) tabiaDiagramDenominator
  rw [tabia_matched_anchor_diagram_eq_columns] at h
  exact h

end WernerNPT.Tabia
