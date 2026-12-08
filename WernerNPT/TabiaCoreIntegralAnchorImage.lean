import WernerNPT.TabiaCoreIntegerAnchorWeight

open Matrix

namespace WernerNPT.Tabia

private theorem abstract_cast_image {m n : Type*} [Fintype m]
    (A : Matrix m m ℤ) (D : Matrix m m ℂ) (P : Matrix m n ℂ)
    (z : m → ℤ) (u : n) (r : m) (c : ℂ)
    (hA : A.map (Int.castRingHom ℂ)=D)
    (hz : (Int.castRingHom ℂ) ∘ z = c • (fun s => P s u)) :
    ((A *ᵥ z) r : ℂ)=c*(D*P) r u := by
  change (Int.castRingHom ℂ) ((A *ᵥ z) r) = _
  rw [RingHom.map_mulVec,hA]
  change (D *ᵥ ((Int.castRingHom ℂ) ∘ z)) r = _
  rw [hz,Matrix.mulVec_smul]
  rfl

private theorem core_image_cast (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    ((tabiaCoreAnchorIntegerMatrix *ᵥ tabiaIntegralAnchorColumn o) r : ℂ) =
      (831600 : ℂ) * (tabiaWeightedCoreDiagram tabiaCoreAnchorWeights * tabiaProjectedAnchor) r o :=
  abstract_cast_image tabiaCoreAnchorIntegerMatrix
    (tabiaWeightedCoreDiagram tabiaCoreAnchorWeights) tabiaProjectedAnchor
    (tabiaIntegralAnchorColumn o) o r 831600 tabia_core_anchor_integer_cast
    (funext fun t => tabia_integral_anchor_eq_projected t o)

private theorem core_image_zero
    (hCore : ∀ c : Fin 2, tabiaCoreAnchorIntegerMatrix *ᵥ tabiaScaledKernelAnchorEntry c=0) :
    tabiaWeightedCoreDiagram tabiaCoreAnchorWeights * tabiaProjectedAnchor=0 := by
  have hBalanced (c : Fin 2) (r : TabiaCoreBasis) :
      (tabiaWeightedCoreDiagram tabiaCoreAnchorWeights * tabiaProjectedAnchor) r
        (tabiaBalancedAnchorOutput c) = 0 := by
    have h := core_image_cast r (tabiaBalancedAnchorOutput c)
    rw [tabia_integral_anchor_column_balanced,hCore c,Pi.zero_apply,Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  exact tabia_zero_on_anchor_output_span _ (fun i j => (tabiaCoreOccupationGenerator j i)ᴴ)
    (tabia_weighted_anchor_covariance tabiaCoreAnchorWeights) (hBalanced 0) (hBalanced 1)

theorem tabia_core_anchor_all_integral_zero
    (hCore : ∀ c : Fin 2, tabiaCoreAnchorIntegerMatrix *ᵥ tabiaScaledKernelAnchorEntry c=0)
    (o : TabiaOutputColors) :
    tabiaCoreAnchorIntegerMatrix *ᵥ tabiaIntegralAnchorColumn o=0 := by
  funext r
  have h := core_image_cast r o
  rw [core_image_zero hCore,Matrix.zero_apply,mul_zero] at h
  exact_mod_cast h

end WernerNPT.Tabia
