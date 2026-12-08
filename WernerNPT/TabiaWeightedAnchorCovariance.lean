import WernerNPT.TabiaAnchorCompressionCovariance
import WernerNPT.TabiaCoreAnchorGram
import WernerNPT.TabiaCoreDiagramCovariance

open Matrix
open scoped BigOperators

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000


namespace WernerNPT.Tabia


private noncomputable def coreInvGram : Matrix TabiaCoreBasis TabiaCoreBasis ℂ :=
  diagonal (fun r => (((tabiaCoreMass r)⁻¹ : ℝ) : ℂ))

noncomputable def tabiaProjectedAnchor : Matrix TabiaCoreBasis TabiaOutputColors ℂ :=
  coreInvGram * (occupationColumns tabiaPhysicalGrade)ᴴ * tabiaRawBellAnchorColumns

private theorem inv_gram_entry (r : TabiaCoreBasis) :
    ((tabiaCoreMass r : ℂ) * (((tabiaCoreMass r)⁻¹ : ℝ) : ℂ)) = 1 := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_one] using
    congrArg Complex.ofReal (mul_inv_cancel₀ (tabia_core_mass_pos r).ne')

noncomputable def tabiaWeightedCoreDiagram (q : TabiaDiagram → ℤ) :
    Matrix TabiaCoreBasis TabiaCoreBasis ℂ :=
  ∑ d, (q d : ℂ) • (tabiaCoreDiagram d).map (Nat.castRingHom ℂ)

theorem tabia_weighted_core_diagram_entry (q : TabiaDiagram → ℤ) (r t : TabiaCoreBasis) :
    tabiaWeightedCoreDiagram q r t = ((∑ d, q d * (tabiaCoreDiagram d r t : ℤ) : ℤ) : ℂ) := by
  simp only [tabiaWeightedCoreDiagram, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.coe_castRingHom]

theorem tabia_weighted_anchor_covariance (q : TabiaDiagram → ℤ) (i j : Fin 3) :
    (tabiaCoreOccupationGenerator j i)ᴴ * (tabiaWeightedCoreDiagram q * tabiaProjectedAnchor) =
      (tabiaWeightedCoreDiagram q * tabiaProjectedAnchor) * tabiaOutputPairGenerator i j := by
  let C := occupationColumns tabiaPhysicalGrade
  let D := ∑ d : TabiaDiagram, (q d : ℂ) • tabiaPhysicalRawDiagram d
  let T := tabiaPhysicalWordGenerator i j
  have hD : Cᴴ * D * C = tabiaWeightedCoreDiagram q := by
    unfold D tabiaWeightedCoreDiagram
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Matrix.mul_smul, Matrix.smul_mul, tabia_core_diagram_physical_compression, C]
  have hTD : T*D=D*T := by
    unfold D
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Matrix.mul_smul, Matrix.smul_mul, T, tabia_physical_raw_diagram_commutes]
  have hGram : Cᴴ*C = diagonal (fun r => (tabiaCoreMass r : ℂ)) :=
    tabia_core_occupation_gram
  have hLeft : coreInvGram*(Cᴴ*C) = 1 := by
    rw [hGram, coreInvGram, Matrix.diagonal_mul_diagonal']
    rw [← (Matrix.diagonal_one : diagonal (fun _ : TabiaCoreBasis => (1 : ℂ)) = 1)]
    apply congrArg diagonal
    funext r
    rw [mul_comm]
    exact inv_gram_entry r
  have hRight : (Cᴴ*C)*coreInvGram = 1 := by
    rw [hGram, coreInvGram, Matrix.diagonal_mul_diagonal']
    simpa only [inv_gram_entry] using
      (Matrix.diagonal_one : diagonal (fun _ : TabiaCoreBasis => (1 : ℂ)) = 1)
  have hStar : Tᴴ*C=C*tabiaCoreOccupationGenerator j i := by
    rw [show Tᴴ=tabiaPhysicalWordGenerator j i from tabia_physical_word_generator_adjoint i j]
    exact tabia_core_generator_intertwines j i
  rw [← hD]
  exact tabia_compressed_anchor_image_intertwines C D T
    (tabiaCoreOccupationGenerator i j) (tabiaCoreOccupationGenerator j i) coreInvGram
    tabiaRawBellAnchorColumns (tabiaOutputPairGenerator i j) hLeft hRight hTD
    (tabia_core_generator_intertwines i j) hStar (tabia_physical_anchor_intertwines i j)


end WernerNPT.Tabia
