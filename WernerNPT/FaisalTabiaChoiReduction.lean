import WernerNPT.FaisalTabiaCertificateTransfer
import WernerNPT.TabiaAnchorSupport

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

/-- The three finite PSD tests, the anchor equation, and identification
of the seed output imply the fixed-parameter all-copy claim. The
defect is the difference between the physical and comparison Choi matrices. -/
theorem fixed_candidate_of_tabia_choi_tests {ιA ιB : Type}
    [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (A : Matrix (ιA × Fin 3) (ιA × Fin 3) ℂ)
    (B : Matrix (ιB × Fin 3) (ιB × Fin 3) ℂ)
    (D : Matrix ((ιA × ιB) × FixedWernerPair) ((ιA × ιB) × FixedWernerPair) ℂ)
    (u : ιA × ιB → ℂ) (floor anchorGram outputScale : ℝ)
    (hFloor : 0 < floor)
    (hA : (A-floor • 1).PosSemidef) (hB : B.PosSemidef)
    (hAnchorGram : anchorGram ≠ 0) (hScale : 0 < outputScale)
    (hD : D.IsHermitian)
    (hAnchor : D * (faisalColumns (star u) :
      Matrix ((ιA × ιB) × FixedWernerPair) FixedWernerPair ℂ) = 0)
    (hGram : (faisalColumns (star u) :
      Matrix ((ιA × ιB) × FixedWernerPair) FixedWernerPair ℂ)ᴴ *
      faisalColumns (star u) = anchorGram • (1 : Matrix FixedWernerPair FixedWernerPair ℂ))
    (hDefect : (D + (faisalColumns (star u) :
      Matrix ((ιA × ιB) × FixedWernerPair) FixedWernerPair ℂ) *
      (faisalColumns (star u))ᴴ).PosSemidef)
    (hSum : (faisalProductChoi A B + faisalProductChoi A B - D).PosSemidef)
    (hInputTranspose : (faisalChoiInputTranspose (faisalProductChoi A B-D)).PosSemidef)
    (hOutput : (faisalColumns (star u))ᴴ * faisalProductChoi A B * faisalColumns (star u) =
      outputScale • (qutritWernerState tabiaQutritSeedParameter).map Complex.ofReal) :
    AllCopyFixedCandidate := by
  let J := faisalProductChoi A B
  have hPSD := posSemidef_of_anchor_completion D (faisalColumns (star u))
    anchorGram hAnchorGram hD hAnchor hGram hDefect
  let cert : FaisalCertificate.ProductCertificate ιA ιB (Fin 3) (Fin 3) :=
    { alice := A
      bob := B
      comparison := J-D
      anchor := u
      aliceFloor := floor
      aliceFloor_pos := hFloor
      alice_floor := hA
      bob_psd := hB
      plus_psd := by
        change (J + (J-D)).PosSemidef
        rw [← add_sub_assoc]
        exact hSum
      minus_psd := by
        change (J - (J-D)).PosSemidef
        rwa [sub_sub_cancel]
      input_transpose_psd := hInputTranspose
      agrees_on_anchor := by
        change J * faisalColumns (star u) = (J-D) * faisalColumns (star u)
        rw [Matrix.sub_mul,hAnchor,sub_zero] }
  exact fixed_candidate_of_tabia_certificate cert outputScale hScale hOutput

end WernerNPT.Tabia
