import WernerNPT.TabiaSpectralTransfer

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- Project onto coordinates with the selected weight. -/
def tabiaCoordinateWeightProjection {m W : Type*} [DecidableEq W] (weight : m → W) (w : W) :
    (m → ℂ) →ₗ[ℂ] (m → ℂ) where
  toFun x i := if weight i = w then x i else 0
  map_add' x y := by
    funext i
    by_cases h : weight i = w <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : weight i = w <;> simp [h]

theorem tabia_weight_projection_eq_self_iff {m W : Type*} [DecidableEq W]
    (weight : m → W) (w : W) (x : m → ℂ) :
    tabiaCoordinateWeightProjection weight w x = x ↔
      ∀ i, weight i ≠ w → x i = 0 := by
  constructor
  · intro h i hi
    have hi' := congrFun h i
    simpa [tabiaCoordinateWeightProjection, hi] using hi'.symm
  · intro h
    funext i
    by_cases hi : weight i = w
    · simp [tabiaCoordinateWeightProjection, hi]
    · simp [tabiaCoordinateWeightProjection, hi, h i hi]

/-- Entrywise support and strict weight increases are enough to
transfer half-space PSD tests from the joint raising kernel. -/
theorem tabia_posSemidef_of_weight_supported_tests {m W A : Type*}
    [Fintype m] [DecidableEq m] [DecidableEq W]
    (weight : m → W) (next : A → W → W) (score : W → ℤ)
    (H : Matrix m m ℂ) (R : A → Matrix m m ℂ) (hH : H.IsHermitian)
    (hDiag : ∀ i j, weight i ≠ weight j → H i j = 0)
    (hComm : ∀ a, H * R a = R a * H)
    (hRaise : ∀ a i j, weight i ≠ next a (weight j) → R a i j = 0)
    (hScore : ∀ a w, score w < score (next a w))
    (hTest : ∀ w x, (∀ i, weight i ≠ w → x i = 0) →
      (∀ a, R a *ᵥ x = 0) → 0 ≤ (dotProduct (star x) (H *ᵥ x)).re) :
    H.PosSemidef := by
  classical
  let weights := Finset.univ.image weight
  let P (w : weights) := tabiaCoordinateWeightProjection weight w.val
  let lift (a : A) : (m → ℂ) →ₗ[ℂ] (m → ℂ) :=
    { toFun x := R a *ᵥ x
      map_add' := Matrix.mulVec_add (R a)
      map_smul' := fun c x => Matrix.mulVec_smul (R a) c x }
  apply posSemidef_of_highest_weight_tests H hH P lift (fun w => score w.val)
  · intro x
    funext i
    have hi : weight i ∈ weights := Finset.mem_image_of_mem weight (Finset.mem_univ i)
    let w : weights := ⟨weight i, hi⟩
    have h : ∀ s : weights, weight i = s.val ↔ s = w := fun s =>
      ⟨fun hs => Subtype.ext hs.symm, fun hs => congrArg Subtype.val hs.symm⟩
    simp only [Finset.sum_apply, P, tabiaCoordinateWeightProjection, LinearMap.coe_mk, AddHom.coe_mk,
      h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro w x
    funext i
    by_cases hi : weight i = w.val <;> simp [P, tabiaCoordinateWeightProjection, hi]
  · intro w x
    funext i
    change (∑ j, H i j * (if weight j = w.val then x j else 0)) =
      if weight i = w.val then (∑ j, H i j * x j) else 0
    by_cases hi : weight i = w.val
    · rw [if_pos hi]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : weight j = w.val
      · rw [if_pos hj]
      · rw [hDiag i j (fun he => hj (he.symm.trans hi)), zero_mul, zero_mul]
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : weight j = w.val
      · rw [hDiag i j (fun he => hi (he.trans hj)), zero_mul]
      · rw [if_neg hj, mul_zero]
  · intro a x
    change H *ᵥ (R a *ᵥ x) = R a *ᵥ (H *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hComm]
  · intro a w x hx hNonzero
    have hs : ∀ i, weight i ≠ w.val → x i = 0 :=
      (tabia_weight_projection_eq_self_iff weight w.val x).mp hx
    have hSupport : ∀ i, weight i ≠ next a w.val → (R a *ᵥ x) i = 0 := by
      intro i hi
      change (∑ j, R a i j * x j) = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : weight j = w.val
      · rw [hRaise a i j (by rwa [hj]), zero_mul]
      · rw [hs j hj, mul_zero]
    obtain ⟨i, hi⟩ : ∃ i, (R a *ᵥ x) i ≠ 0 := by
      by_contra! h
      exact hNonzero (funext h)
    have he : weight i = next a w.val := by
      by_contra hn
      exact hi (hSupport i hn)
    have hw : next a w.val ∈ weights := by
      rw [← he]
      exact Finset.mem_image_of_mem weight (Finset.mem_univ i)
    exact ⟨⟨next a w.val, hw⟩, hScore a w.val,
      (tabia_weight_projection_eq_self_iff weight (next a w.val) (R a *ᵥ x)).mpr hSupport⟩
  · intro w x hx hR
    exact hTest w.val x ((tabia_weight_projection_eq_self_iff weight w.val x).mp hx) hR

end WernerNPT.Tabia
