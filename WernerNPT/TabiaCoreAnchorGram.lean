import WernerNPT.TabiaCoreRaisingGenerator
import WernerNPT.TabiaOccupationMetric
import WernerNPT.TabiaQutritAnchor

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- Squared norm of a physical occupation column. -/
noncomputable def tabiaCoreMass (r : TabiaCoreBasis) : ℝ :=
  (tabiaOccupationMultiplicity r.1.1 : ℝ) * (tabiaOccupationMultiplicity r.1.2 : ℝ)

theorem tabia_core_mass_pos (r : TabiaCoreBasis) : 0 < tabiaCoreMass r := by
  unfold tabiaCoreMass
  exact mul_pos (by exact_mod_cast tabia_occupation_multiplicity_positive r.1.1)
    (by exact_mod_cast tabia_occupation_multiplicity_positive r.1.2)

private theorem physical_grade_card (r : TabiaCoreBasis) :
    Fintype.card {w : TabiaPhysicalWord // tabiaPhysicalGrade w = r} =
      tabiaOccupationMultiplicity r.1.1 * tabiaOccupationMultiplicity r.1.2 := by
  classical
  rcases r with ⟨⟨a,b⟩,o⟩
  let A := {u : TabiaInputWord // tabiaInputHistogram u = a}
  let B := {v : TabiaInputWord // tabiaInputHistogram v = b}
  let e : {w : TabiaPhysicalWord // tabiaPhysicalGrade w = ((a,b),o)} ≃ A × B :=
    { toFun w := (⟨w.val.1.1, congrArg (fun z : TabiaCoreBasis => z.1.1) w.property⟩,
        ⟨w.val.1.2, congrArg (fun z : TabiaCoreBasis => z.1.2) w.property⟩)
      invFun w := ⟨((w.1.val,w.2.val),o), Prod.ext (Prod.ext w.1.property w.2.property) rfl⟩
      left_inv w := by
        apply Subtype.ext
        exact Prod.ext rfl (congrArg (fun z : TabiaCoreBasis => z.2) w.property).symm
      right_inv _ := rfl }
  have hHist (k : TabiaSymmetricInput) :
      Fintype.card {u : TabiaInputWord // tabiaInputHistogram u = k} =
      tabiaOccupationMultiplicity k := by
    change _ = (12 : ℕ).factorial / (∏ i : Fin 3, ((k.val i).val).factorial)
    rw [← tabia_core_multiplicity_formula]
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
    rfl
  rw [Fintype.card_congr e, Fintype.card_prod, hHist, hHist]

theorem tabia_core_occupation_gram :
    let C := occupationColumns tabiaPhysicalGrade
    Cᴴ*C = diagonal (fun i => (tabiaCoreMass i : ℂ)) := by
  have h : (occupationColumns tabiaPhysicalGrade)ᴴ * occupationColumns tabiaPhysicalGrade =
      diagonal (fun i => (Fintype.card {w : TabiaPhysicalWord // tabiaPhysicalGrade w=i} : ℂ)) :=
    occupation_indicator_gram tabiaPhysicalGrade
  change (occupationColumns tabiaPhysicalGrade)ᴴ * occupationColumns tabiaPhysicalGrade =
      diagonal (fun i => (tabiaCoreMass i : ℂ))
  rw [h]
  apply congrArg diagonal
  funext i
  rw [physical_grade_card, tabiaCoreMass, Nat.cast_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast]

/-- The coordinate vector of the raw Bell anchor after projecting
onto the physical occupation columns. -/
noncomputable def tabiaCoreBellProjection : Matrix TabiaCoreBasis TabiaOutputColors ℂ :=
  Matrix.of fun r o => if r.1.1 = r.1.2 ∧ r.2 = o then
    (tabiaOccupationMultiplicity r.1.1 : ℂ) else 0

theorem tabia_core_raw_bell_projection :
    (occupationColumns tabiaPhysicalGrade)ᴴ * tabiaRawBellAnchorColumns =
      tabiaCoreBellProjection := by
  classical
  apply Matrix.ext
  rintro ⟨⟨a,b⟩,x⟩ o
  let g := tabiaInputHistogram
  let term (p : TabiaPhysicalWord) : ℂ :=
    if p.2 = x then
      if p.2 = o then
        if p.1.1 = p.1.2 then
          if g p.1.1 = a ∧ g p.1.2 = b then 1 else 0
        else 0
      else 0
    else 0
  have hEntry (p : TabiaPhysicalWord) :
      star (occupationColumns tabiaPhysicalGrade p ((a,b),x)) *
        tabiaRawBellAnchorColumns p o = term p := by
    rcases p with ⟨⟨u,v⟩,z⟩
    change (star (if ((g u,g v),z)=((a,b),x) then (1 : ℂ) else 0) *
      (if z=o then if u=v then 1 else 0 else 0)) =
        (if z=x then if z=o then if u=v then if g u=a ∧ g v=b then 1 else 0 else 0 else 0 else 0)
    by_cases h1 : z=x <;> by_cases h2 : z=o <;> by_cases h3 : u=v <;>
      by_cases h4 : g u=a <;> by_cases h5 : g v=b <;>
      simp_all
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hEntry]
  by_cases hx : x=o
  · subst o
    rw [Fintype.sum_prod_type]
    change (∑ uv : TabiaInputWord × TabiaInputWord, ∑ z : TabiaOutputColors,
      if z=x then (if z=x then if uv.1=uv.2 then if g uv.1=a ∧ g uv.2=b then (1:ℂ) else 0
        else 0 else 0) else 0) = _
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, tabiaCoreBellProjection,
      Matrix.of_apply, eq_self, and_true]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hab : a=b
    · subst b
      have he : tabiaCoreMultiplicity a = tabiaOccupationMultiplicity a :=
        tabia_core_multiplicity_formula a
      rw [← he, tabiaCoreMultiplicity, Nat.cast_sum]
      simp only [and_self, eq_self, ite_true, g, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
    · have hn (u : TabiaInputWord) : ¬ (g u=a ∧ g u=b) :=
        fun h => hab (h.1.symm.trans h.2)
      simp [hab, hn]
  · have hz (p : TabiaPhysicalWord) : term p = 0 := by
      by_cases h : p.2=x
      · simp [term, h, hx]
      · simp [term, h]
    simp [tabiaCoreBellProjection, hx, hz]

/-- Inverse Gram scaling gives the reciprocal coefficient of the
physical kernel anchor from the projected raw Bell anchor. -/
theorem tabia_core_bell_inverse_gram_entry (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    (diagonal (fun i => (((tabiaCoreMass i)⁻¹ : ℝ) : ℂ)) * tabiaCoreBellProjection) r o =
      if r.1.1=r.1.2 ∧ r.2=o then (↑((tabiaOccupationMultiplicity r.1.1 : ℝ)⁻¹) : ℂ) else 0 := by
  rw [Matrix.diagonal_mul, tabiaCoreBellProjection, Matrix.of_apply]
  by_cases he : r.1.1=r.1.2 ∧ r.2=o
  · have hp : (tabiaOccupationMultiplicity r.1.1 : ℝ) ≠ 0 := by
      exact_mod_cast (tabia_occupation_multiplicity_positive r.1.1).ne'
    simp only [if_pos he]
    rw [tabiaCoreMass, ← he.1, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    field_simp
  · simp only [if_neg he, mul_zero]

end WernerNPT.Tabia
