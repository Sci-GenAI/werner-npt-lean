import WernerNPT.TabiaMatchedAssembly

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- The four integer coefficients of the actual product Choi factors. -/
def tabiaSparseProductCoefficient (d : TabiaDiagram) : ℤ :=
  (if d=397 then 3017168359405200000000000 else 0) +
  (if d=374 then 44899468614000000000000000 else 0) -
  (if d=392 then 2938270359024000000000000 else 0) -
  (if d=372 then 43725361680000000000000000 else 0)

theorem tabia_second_diag_coefficient (d : TabiaDiagram) :
    tabiaAssemblyScaledDiagonal 1 d =
      2 * tabiaSparseProductCoefficient d - 837265057 * tabiaDefectNumerator d := by
  have h₂ (n : TabiaDiagram) : (d.val = n.val) ↔ d = n :=
    ⟨Fin.ext, congrArg Fin.val⟩
  have hOpen : tabiaAssemblyScaledDiagonal 1 d =
      2 * (if d.val = 397 then 3017168359405200000000000
        else if d.val = 374 then 44899468614000000000000000
        else if d.val = 392 then -2938270359024000000000000
        else if d.val = 372 then -43725361680000000000000000 else 0) -
      837265057 * tabiaDefectNumerator d := rfl
  have hn397 : d.val = 397 ↔ d = 397 := h₂ 397
  have hn374 : d.val = 374 ↔ d = 374 := h₂ 374
  have hn392 : d.val = 392 ↔ d = 392 := h₂ 392
  have hn372 : d.val = 372 ↔ d = 372 := h₂ 372
  rw [hOpen]
  simp only [hn397, hn374, hn392, hn372, tabiaSparseProductCoefficient]
  by_cases h397 : d = 397
  · subst d
    rfl
  by_cases h374 : d = 374
  · subst d
    rfl
  by_cases h392 : d = 392
  · subst d
    rfl
  by_cases h372 : d = 372 <;> simp [h397, h374, h392, h372]

/-- Common-denominator product numerator in the core occupation basis. -/
noncomputable def tabiaCoreProductNumerator : Matrix TabiaCoreBasis TabiaCoreBasis ℤ :=
  Matrix.of fun r t =>
    3017168359405200000000000 * (tabiaCoreDiagram 397 r t : ℤ) +
    44899468614000000000000000 * (tabiaCoreDiagram 374 r t : ℤ) -
    2938270359024000000000000 * (tabiaCoreDiagram 392 r t : ℤ) -
    43725361680000000000000000 * (tabiaCoreDiagram 372 r t : ℤ)

/-- The integer product numerator with the physical matched flags. -/
noncomputable def tabiaMatchedProductNumerator : Matrix TabiaMatchedBasis TabiaMatchedBasis ℤ :=
  Matrix.of fun r t =>
    match r.1,t.1 with
    | false,false => tabiaCoreProductNumerator r.2 t.2
    | true,true => tabiaCoreProductNumerator (tabiaCoreOutputSwap r.2) (tabiaCoreOutputSwap t.2)
    | _,_ => 0

end WernerNPT.Tabia
