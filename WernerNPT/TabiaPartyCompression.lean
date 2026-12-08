import WernerNPT.TabiaPhysicalLocalChoi
import WernerNPT.TabiaProductOccupationCompression

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

theorem tabia_party_grade_surjective : Function.Surjective tabiaPartyGrade := by
  intro p
  obtain ⟨w,hw⟩ := exists_word_with_color_counts (ι := Fin 12)
    (fun a => (p.1.val a).val) p.1.property
  let x (i : TabiaPartySite) : Fin 3 :=
    if h : i.val<12 then w ⟨i.val,h⟩ else p.2
  have hInput : x ∘ tabiaPartyInput=w := by
    funext i
    change (if h : i.val<12 then w ⟨i.val,h⟩ else p.2)=w i
    rw [dite_eq_left i.isLt]
  refine ⟨x,Prod.ext ?_ rfl⟩
  change diagramHistogram (x ∘ tabiaPartyInput)=p.1
  rw [hInput]
  exact Subtype.ext (funext fun a => Fin.ext (hw a))

private theorem occupation_compression_cast {ι χ H : Type*} [Fintype ι] [Fintype χ]
    [DecidableEq ι] [DecidableEq H] (grade : (ι → χ) → H) (D : Matrix (ι → χ) (ι → χ) ℕ) :
    (((diagramOccupationColumns grade)ᵀ * D * diagramOccupationColumns grade).map
      (fun n : ℕ => (n : ℂ))) =
      (occupationColumns grade)ᴴ * D.map (fun n : ℕ => (n : ℂ)) * occupationColumns grade := by
  let f := Nat.castRingHom ℂ
  change (((diagramOccupationColumns grade)ᵀ * D * diagramOccupationColumns grade).map f) = _
  have hCol : (diagramOccupationColumns grade).map f = occupationColumns grade := by
    apply Matrix.ext
    intro x a
    by_cases h : grade x=a <;> simp [f,diagramOccupationColumns,occupationColumns,h]
  have hRow : ((diagramOccupationColumns grade)ᵀ).map f = (occupationColumns grade)ᴴ := by
    apply Matrix.ext
    intro a x
    by_cases h : grade x=a <;>
      simp [f,diagramOccupationColumns,occupationColumns,h,Matrix.conjTranspose_apply]
  rw [Matrix.map_mul,Matrix.map_mul,hRow,hCol]
  rfl

/-- The complex matrix of a local diagram is the corresponding
physical word matrix pulled back by the unnormalized columns. -/
theorem tabia_party_diagram_cast (S : Finset TabiaPartySite) (swap : Bool) :
    (tabiaPartyDiagram S swap).map (fun n : ℕ => (n : ℂ)) =
      (occupationColumns tabiaPartyGrade)ᴴ *
        (diagramWordMatrix S (tabiaPartyPermutation swap)).map (fun n : ℕ => (n : ℂ)) *
        occupationColumns tabiaPartyGrade :=
  occupation_compression_cast tabiaPartyGrade _

noncomputable def tabiaAliceOccupationChoi (c : ℝ) :
    Matrix TabiaPartyOccupation TabiaPartyOccupation ℂ :=
  (tabiaPartyDiagram tabiaAlicePartyTransposeSites false).map (fun n : ℕ => (n : ℂ)) +
    c • (tabiaPartyDiagram tabiaAlicePartyTransposeSites true).map (fun n : ℕ => (n : ℂ))

noncomputable def tabiaBobOccupationChoi (b : ℝ) :
    Matrix TabiaPartyOccupation TabiaPartyOccupation ℂ :=
  (tabiaPartyDiagram ∅ false).map (fun n : ℕ => (n : ℂ)) +
    b • (tabiaPartyDiagram ∅ true).map (fun n : ℕ => (n : ℂ))

/-- The local product factors used by the occupation matrices have
the positive scalar floor of their underlying physical word maps. -/
theorem tabia_party_choi_floors (b c : ℝ) (hb : b ≤ 0) (hb' : -1 ≤ b) (hc : 0 ≤ c) :
    (tabiaAliceOccupationChoi c-(1+b) • 1).PosSemidef ∧
      (tabiaBobOccupationChoi b-(1+b) • 1).PosSemidef := by
  obtain ⟨hA,hB⟩ := tabia_raw_party_choi_floors b c hb hc
  have hc' : 0 ≤ 1+b := by linarith only [hb']
  constructor
  · simp only [tabiaAliceOccupationChoi,tabia_party_diagram_cast]
    have h := occupation_compression_floor _ tabia_party_grade_surjective _ _ hc' hA
    simpa only [tabiaAliceRawChoi,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] using h
  · simp only [tabiaBobOccupationChoi,tabia_party_diagram_cast]
    have h := occupation_compression_floor _ tabia_party_grade_surjective _ _ hc' hB
    simpa only [tabiaBobRawChoi,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] using h

/-- The concrete qutrit factors satisfy the local positivity
requirements of the product Choi certificate. -/
theorem tabia_fixed_party_choi_floors :
    0 < (29/1109 : ℝ) ∧
      (tabiaAliceOccupationChoi (11235000/754973)-(29/1109 : ℝ) • 1).PosSemidef ∧
      (tabiaBobOccupationChoi (-1080/1109)).PosSemidef := by
  have hf : (1 : ℝ)+(-1080/1109)=29/1109 := by norm_num
  obtain ⟨hA,hB⟩ := tabia_party_choi_floors (-1080/1109) (11235000/754973)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hf] at hA hB
  have hp : 0 < (29/1109 : ℝ) := by norm_num
  refine ⟨hp,hA,?_⟩
  simpa only [sub_add_cancel] using hB.add (Matrix.PosSemidef.one.smul hp.le)

end WernerNPT.Tabia
