import WernerNPT.FaisalTabiaChoiReduction

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- A nonunitary change of occupation basis gives separate columns
for the defect kernel and the positive completion. Their pairing
suffices to remove the latter. -/
theorem posSemidef_of_paired_anchor_completion {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : Matrix m m ℂ) (U V : Matrix m n ℂ) (c : ℝ) (hc : c ≠ 0)
    (hD : D.IsHermitian) (hDU : D*U=0)
    (hPair : Vᴴ*U=c • (1 : Matrix n n ℂ))
    (hPSD : (D+V*Vᴴ).PosSemidef) : D.PosSemidef := by
  let P : Matrix m m ℂ := c⁻¹ • (U*Vᴴ)
  have hDP : D*P=0 := by
    simp [P,← Matrix.mul_assoc,hDU]
  have hPD : Pᴴ*D=0 := by
    simpa only [Matrix.conjTranspose_mul,hD.eq,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hDP
  have hUP : Vᴴ*P=Vᴴ := by
    rw [show P=c⁻¹ • (U*Vᴴ) from rfl,Matrix.mul_smul,← Matrix.mul_assoc,hPair,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hcancel : Vᴴ*(1-P)=0 := by simp [Matrix.mul_sub,hUP]
  have hp := hPSD.conjTranspose_mul_mul_same (1-P)
  convert hp using 1
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  rw [Matrix.mul_assoc (1-Pᴴ),Matrix.add_mul,Matrix.mul_assoc V Vᴴ (1-P),hcancel,
    Matrix.mul_zero,add_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,hDP,sub_zero,Matrix.sub_mul,Matrix.one_mul,hPD,sub_zero]

/-- Pairing two anchor column matrices is scalar on the output index. -/
theorem anchor_columns_pairing {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (u v : m → ℂ) :
    (faisalColumns (star v) : Matrix (m × n) n ℂ)ᴴ * faisalColumns (star u) =
      (∑ a, v a * star (u a)) • (1 : Matrix n n ℂ) := by
  classical
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,faisalColumns,Matrix.of_apply,Pi.star_apply]
  have h (a : m) : (∑ x : n,
      star (if x=i then star (v a) else 0) * (if x=j then star (u a) else 0)) =
      if i=j then v a*star (u a) else 0 := by
    calc
      _ = ∑ x : n, if x=i then (if i=j then v a*star (u a) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x=i
        · subst x
          by_cases hij : i=j <;> simp [hij]
        · simp [hx]
      _ = _ := by simp
  simp_rw [h]
  by_cases hij : i=j <;> simp [hij,Matrix.smul_apply]

/-- The diagonal anchor with one entry per common input label. -/
noncomputable def occupationAnchor {m : Type*} [DecidableEq m] (w : m → ℝ)
    (p : m × m) : ℂ :=
  if p.1=p.2 then (w p.1 : ℂ) else 0

/-- The reciprocal occupation weights in the kernel anchor pair
with the direct weights in the completion to give the input dimension. -/
theorem occupation_anchor_pairing {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (w : m → ℝ) (hw : ∀ a, w a ≠ 0) :
    (faisalColumns (star (occupationAnchor w)) : Matrix ((m × m) × n) n ℂ)ᴴ *
      faisalColumns (star (occupationAnchor (fun a => (w a)⁻¹))) =
        (Fintype.card m : ℝ) • (1 : Matrix n n ℂ) := by
  rw [anchor_columns_pairing]
  have h : (∑ a : m × m, occupationAnchor w a *
      star (occupationAnchor (fun a => (w a)⁻¹) a)) = (Fintype.card m : ℂ) := by
    rw [Fintype.sum_prod_type]
    have hw' (a : m) : (w a : ℂ) ≠ 0 := by exact_mod_cast hw a
    simp [occupationAnchor,ite_mul,Finset.sum_ite_eq,hw']
  rw [h]
  ext i j
  simp [Complex.real_smul]

/-- The concrete certificate can use different kernel and completion
anchors in the unnormalized occupation coordinates. -/
theorem fixed_candidate_of_tabia_paired_anchor_tests {ιA ιB : Type}
    [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (A : Matrix (ιA × Fin 3) (ιA × Fin 3) ℂ)
    (B : Matrix (ιB × Fin 3) (ιB × Fin 3) ℂ)
    (D : Matrix ((ιA × ιB) × FixedWernerPair) ((ιA × ιB) × FixedWernerPair) ℂ)
    (u : ιA × ιB → ℂ) (V : Matrix ((ιA × ιB) × FixedWernerPair) FixedWernerPair ℂ)
    (floor anchorPair outputScale : ℝ) (hFloor : 0 < floor)
    (hA : (A-floor • 1).PosSemidef) (hB : B.PosSemidef)
    (hNonzero : anchorPair ≠ 0) (hScale : 0 < outputScale)
    (hD : D.IsHermitian)
    (hAnchor : D * (faisalColumns (star u) :
      Matrix ((ιA × ιB) × FixedWernerPair) FixedWernerPair ℂ) = 0)
    (hPair : Vᴴ*faisalColumns (star u) = anchorPair •
      (1 : Matrix FixedWernerPair FixedWernerPair ℂ))
    (hDefect : (D + V*Vᴴ).PosSemidef)
    (hSum : (faisalProductChoi A B + faisalProductChoi A B - D).PosSemidef)
    (hInputTranspose : (faisalChoiInputTranspose (faisalProductChoi A B-D)).PosSemidef)
    (hOutput : (faisalColumns (star u))ᴴ * faisalProductChoi A B * faisalColumns (star u) =
      outputScale • (qutritWernerState tabiaQutritSeedParameter).map Complex.ofReal) :
    AllCopyFixedCandidate := by
  let J := faisalProductChoi A B
  have hPSD := posSemidef_of_paired_anchor_completion D (faisalColumns (star u)) V
    anchorPair hNonzero hD hAnchor hPair hDefect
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
