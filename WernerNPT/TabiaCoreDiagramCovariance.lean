import WernerNPT.TabiaPhysicalDiagramCommutation
import WernerNPT.TabiaNormalizedCovariance

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- The concrete integer diagram is exactly the physical word
diagram compressed by the unnormalized occupation columns. -/
theorem tabia_core_diagram_physical_compression (d : TabiaDiagram) :
    (tabiaCoreDiagram d).map (Nat.castRingHom ℂ) =
      (occupationColumns tabiaPhysicalGrade)ᴴ * tabiaPhysicalRawDiagram d *
        occupationColumns tabiaPhysicalGrade := by
  classical
  let e := tabiaWordCoordinates.symm
  let C₀ : Matrix (TabiaSite → Fin 3) (Fin 4 → Fin 3 → ℕ) ℕ :=
    diagramOccupationColumns (groupedWordOccupation tabiaSiteGroup)
  let N := diagramWordMatrix tabiaInputTransposeSites (tabiaDiagramPermutation d) (χ := Fin 3)
  let C := C₀.submatrix e tabiaCoreOccupation
  let D := N.submatrix e e
  have h₀ : tabiaCoreDiagram d = Cᵀ*D*C := by
    change (C₀ᵀ*N*C₀).submatrix tabiaCoreOccupation tabiaCoreOccupation = Cᵀ*D*C
    rw [← Matrix.submatrix_mul_equiv (C₀ᵀ*N) C₀ tabiaCoreOccupation e tabiaCoreOccupation]
    rw [← Matrix.submatrix_mul_equiv C₀ᵀ N tabiaCoreOccupation e e]
    rfl
  let f := Nat.castRingHom ℂ
  have hColumn : C.map f = occupationColumns tabiaPhysicalGrade := by
    apply Matrix.ext
    intro x a
    have h := tabia_grouped_word_eq_physical_grade (e x)
    change groupedWordOccupation tabiaSiteGroup (e x) =
      tabiaCoreOccupation (tabiaPhysicalGrade (tabiaWordCoordinates (tabiaWordCoordinates.symm x))) at h
    rw [Equiv.apply_symm_apply] at h
    simp only [C, C₀, f, Matrix.map_apply, Matrix.submatrix_apply, diagramOccupationColumns,
      Matrix.of_apply, occupationColumns, h, tabia_core_occupation_injective.eq_iff, Nat.cast_ite,
      Nat.cast_zero, Nat.cast_one, Nat.coe_castRingHom]
  have hRow : Cᵀ.map f = (occupationColumns tabiaPhysicalGrade)ᴴ := by
    apply Matrix.ext
    intro a x
    have hc := congrArg (fun M : Matrix TabiaPhysicalWord TabiaCoreBasis ℂ => M x a) hColumn
    change f (C x a) = occupationColumns tabiaPhysicalGrade x a at hc
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, hc]
    by_cases hx : tabiaPhysicalGrade x=a <;> simp [occupationColumns,hx]
  have hD : D.map f = tabiaPhysicalRawDiagram d := by
    apply Matrix.ext
    intro x y
    rfl
  rw [h₀, Matrix.map_mul, Matrix.map_mul, hRow, hColumn, hD]

/-- In any physical occupation metric, a normalized core diagram
commutes with the normalized color generator. -/
theorem tabia_normalized_core_diagram_commutes (d : TabiaDiagram) (i j : Fin 3)
    (mass : TabiaCoreBasis → ℝ) (hMass : ∀ k, 0 < mass k)
    (hGram : (occupationColumns tabiaPhysicalGrade)ᴴ * occupationColumns tabiaPhysicalGrade =
      diagonal (fun k => (mass k : ℂ))) :
    let Z := occupationInvScale mass * (tabiaCoreDiagram d).map (Nat.castRingHom ℂ) *
      occupationInvScale mass
    let A := occupationScale mass * tabiaCoreOccupationGenerator i j * occupationInvScale mass
    Z*A=A*Z := by
  have hStar : (tabiaPhysicalWordGenerator i j)ᴴ * occupationColumns tabiaPhysicalGrade =
      occupationColumns tabiaPhysicalGrade * tabiaCoreOccupationGenerator j i := by
    rw [tabia_physical_word_generator_adjoint]
    exact tabia_core_generator_intertwines j i
  have h := tabia_normalized_occupation_commutes (occupationColumns tabiaPhysicalGrade)
    (tabiaPhysicalRawDiagram d) (tabiaPhysicalWordGenerator i j)
    (tabiaCoreOccupationGenerator i j) (tabiaCoreOccupationGenerator j i)
    mass hMass hGram (tabia_physical_raw_diagram_commutes d i j).symm
    (tabia_core_generator_intertwines i j) hStar
  rw [tabia_core_diagram_physical_compression]
  exact h

end WernerNPT.Tabia
