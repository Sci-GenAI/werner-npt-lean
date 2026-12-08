import WernerNPT.TabiaPhysicalCertificate
import WernerNPT.TabiaScaledKernelAnchor

open Matrix

namespace WernerNPT.Tabia

private theorem physical_anchor_entry_unpermuted (p : TabiaMatchedBasis) (o : FixedWernerPair) :
    tabiaPhysicalKernelColumns (tabiaMatchedPhysicalIndex p) o =
      tabiaPhysicalKernelColumns (tabiaMatchedToFlagged p) o := by
  rcases p with ⟨f,⟨⟨a,b⟩,x⟩⟩
  cases f
  · rfl
  · by_cases hab : a=b
    · subst b
      rfl
    · simp [tabiaPhysicalKernelColumns, tabiaMatchedPhysicalIndex, tabiaMatchedToFlagged,
        tabiaKernelAnchor, faisalColumns, occupationAnchor, hab, Ne.symm hab]

/-- An integer equation for a balanced column of the matched
defect gives the same zero column for the actual physical operator. -/
theorem tabia_physical_matched_column_zero_of_integer (c : Fin 2)
    (h : tabiaMatchedDefectNumerator *ᵥ (tabiaScaledKernelAnchorEntry c ∘ Prod.snd)=0)
    (r : TabiaMatchedBasis) :
    (tabiaMatchedDefect*(tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id)) r
      (tabiaBalancedAnchorOutput c) = 0 := by
  let U := tabiaPhysicalKernelColumns.submatrix tabiaMatchedPhysicalIndex id
  let u (p : TabiaMatchedBasis) := U p (tabiaBalancedAnchorOutput c)
  let v := tabiaScaledKernelAnchorEntry c ∘ (Prod.snd : TabiaMatchedBasis → TabiaCoreBasis)
  let f := Int.castRingHom ℂ
  let N := tabiaMatchedDefectNumerator.map f
  have hCast : N *ᵥ (f ∘ v) = 0 := by
    funext p
    change (tabiaMatchedDefectNumerator.map f *ᵥ (f ∘ v)) p=0
    rw [← RingHom.map_mulVec, h, Pi.zero_apply, map_zero]
  have hColumn : f ∘ v = (831600 : ℂ) • u := by
    funext p
    change (tabiaScaledKernelAnchorEntry c p.2 : ℂ) =
      (831600 : ℂ) * tabiaPhysicalKernelColumns (tabiaMatchedPhysicalIndex p)
        (tabiaBalancedAnchorOutput c)
    rw [physical_anchor_entry_unpermuted]
    exact tabia_scaled_kernel_anchor_entry_eq c p.1 p.2
  rw [hColumn, Matrix.mulVec_smul] at hCast
  have hUnscaled : N *ᵥ u = 0 :=
    (smul_eq_zero.mp hCast).resolve_left (by norm_num)
  have hPhysical : tabiaMatchedDefect *ᵥ u = 0 := by
    change (((tabiaDiagramDenominator : ℝ)⁻¹ • N) *ᵥ u) = 0
    rw [Matrix.smul_mulVec, hUnscaled, smul_zero]
  exact congrFun hPhysical r

end WernerNPT.Tabia
