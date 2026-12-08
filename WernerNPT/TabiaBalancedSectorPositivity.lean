import WernerNPT.TabiaBalancedDescent
import WernerNPT.TabiaSpectralTransfer
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- An eigenvalue of a matrix preserving the color weights already
appears on a single weight sector. -/
private theorem exists_weight_supported_eigenvector {m W : Type*} [Fintype m] [DecidableEq W]
    (H : Matrix m m ℂ) (weight : m → W) (l : ℂ) (v : m → ℂ)
    (hv : v ≠ 0) (he : H *ᵥ v = l • v)
    (hBlock : ∀ r t, weight r ≠ weight t → H r t = 0) :
    ∃ (r : m) (x : m → ℂ), x ≠ 0 ∧ H *ᵥ x = l • x ∧
      ∀ i, weight i ≠ weight r → x i = 0 := by
  obtain ⟨r,hr⟩ : ∃ r, v r ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let x (i : m) := if weight i = weight r then v i else 0
  refine ⟨r, x, ?_, ?_, fun i hi => if_neg hi⟩
  · intro hz
    exact hr (by simpa [x] using congrFun hz r)
  · funext i
    by_cases hi : weight i = weight r
    · have h : (∑ j, H i j * x j) = ∑ j, H i j * v j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : weight j = weight r
        · simp [x, hj]
        · rw [hBlock i j (fun e => hj (e.symm.trans hi)), zero_mul, zero_mul]
      change (∑ j, H i j * x j) = l * x i
      rw [h]
      simpa [x, hi, Matrix.mulVec, dotProduct, smul_eq_mul] using congrFun he i
    · change (∑ j, H i j * x j) = l * x i
      rw [show x i = 0 from if_neg hi, mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : weight j = weight r
      · rw [hBlock i j (fun e => hi (e.trans hj)), zero_mul]
      · rw [show x j = 0 from if_neg hj, mul_zero]

private theorem exists_balanced_coordinate_eigenvector {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (E : Fin 3 → Fin 3 → Matrix m m ℂ)
    (weight : m → Fin 3 → ℤ)
    (hSum : ∀ r, (∑ a, weight r a)=2)
    (hBlock : ∀ r t, weight r ≠ weight t → H r t = 0)
    (hGap : ∀ i j, i ≠ j → E i j*(E i j)ᴴ-(E i j)ᴴ*E i j =
      diagonal (fun r => ((weight r i-weight r j : ℤ) : ℂ)))
    (hComm : ∀ i j, H*(E i j)ᴴ=(E i j)ᴴ*H)
    (hShift : ∀ i j r t, i ≠ j → weight r ≠ chargeLower (weight t) i j → (E i j)ᴴ r t = 0)
    (l : ℂ) (v : m → ℂ) (hv : v ≠ 0) (hEig : H *ᵥ v = l • v) :
    ∃ (w : Fin 3 → ℤ) (u : m → ℂ), IsBalancedCharge w ∧ u ≠ 0 ∧
      H *ᵥ u = l • u ∧ ∀ r, weight r ≠ w → u r = 0 := by
  classical
  obtain ⟨r,x,hx,hxe,hs⟩ := exists_weight_supported_eigenvector H weight l v hv hEig hBlock
  let onWeight (w : Fin 3 → ℤ) (u : m → ℂ) := ∀ a, weight a ≠ w → u a = 0
  have gapAct (w : Fin 3 → ℤ) (u : m → ℂ) (i j : Fin 3) (hu : onWeight w u) (hij : i≠j) :
      (E i j*(E i j)ᴴ-(E i j)ᴴ*E i j) *ᵥ u = ((w i-w j : ℤ) : ℝ) • u := by
    rw [hGap i j hij]
    funext a
    rw [Matrix.mulVec_diagonal]
    change ((weight a i-weight a j : ℤ) : ℂ)*u a =
      (((w i-w j : ℤ) : ℝ) : ℂ)*u a
    by_cases h : weight a=w
    · simp [h]
    · rw [hu a h, mul_zero, mul_zero]
  have move (w : Fin 3 → ℤ) (u : m → ℂ) (i j : Fin 3) (hu : onWeight w u) (hij : i≠j) :
      onWeight (chargeLower w i j) ((E i j)ᴴ *ᵥ u) := by
    intro a ha
    change (∑ b, (E i j)ᴴ a b * u b)=0
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : weight b=w
    · rw [hShift i j a b hij (by rwa [hb]), zero_mul]
    · rw [hu b hb, mul_zero]
  exact exists_balanced_weight_eigenvector H E onWeight gapAct hComm
    move l (weight r) (hSum r) x hx hxe hs

/-- It suffices to check the three balanced coordinate sectors of
a Hermitian form that intertwines all physical color root moves. -/
theorem posSemidef_of_balanced_coordinate_tests {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (E : Fin 3 → Fin 3 → Matrix m m ℂ)
    (weight : m → Fin 3 → ℤ) (hH : H.IsHermitian)
    (hSum : ∀ r, (∑ a, weight r a)=2)
    (hBlock : ∀ r t, weight r ≠ weight t → H r t = 0)
    (hGap : ∀ i j, i ≠ j → E i j*(E i j)ᴴ-(E i j)ᴴ*E i j =
      diagonal (fun r => ((weight r i-weight r j : ℤ) : ℂ)))
    (hComm : ∀ i j, H*(E i j)ᴴ=(E i j)ᴴ*H)
    (hShift : ∀ i j r t, i ≠ j → weight r ≠ chargeLower (weight t) i j → (E i j)ᴴ r t = 0)
    (hTest : ∀ w x, IsBalancedCharge w → (∀ r, weight r ≠ w → x r = 0) →
      0 ≤ (dotProduct (star x) (H *ᵥ x)).re) : H.PosSemidef := by
  classical
  apply posSemidef_of_eigenvector_tests H hH
  intro l ⟨v,hv,he⟩
  have he' : H *ᵥ v = (l : ℂ) • v := by simpa [Complex.real_smul] using he
  obtain ⟨w,u,hw,hu,heu,hsu⟩ := exists_balanced_coordinate_eigenvector H E weight
    hSum hBlock hGap hComm hShift (l:ℂ) v hv he'
  exact ⟨u,hu,by simpa [Complex.real_smul] using heu,hTest w u hw hsu⟩

/-- One balanced sector suffices. A lowering move across a gap of
one exchanges the location of the zero charge and preserves a nonzero
eigenvector with the same eigenvalue. -/
theorem posSemidef_of_canonical_balanced_coordinate_test {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (E : Fin 3 → Fin 3 → Matrix m m ℂ)
    (weight : m → Fin 3 → ℤ) (hH : H.IsHermitian)
    (hSum : ∀ r, (∑ a, weight r a)=2)
    (hBlock : ∀ r t, weight r ≠ weight t → H r t = 0)
    (hGap : ∀ i j, i ≠ j → E i j*(E i j)ᴴ-(E i j)ᴴ*E i j =
      diagonal (fun r => ((weight r i-weight r j : ℤ) : ℂ)))
    (hComm : ∀ i j, H*(E i j)ᴴ=(E i j)ᴴ*H)
    (hShift : ∀ i j r t, i ≠ j → weight r ≠ chargeLower (weight t) i j → (E i j)ᴴ r t = 0)
    (hTest : ∀ x, (∀ r, weight r ≠ ![1,1,0] → x r = 0) →
      0 ≤ (dotProduct (star x) (H *ᵥ x)).re) : H.PosSemidef := by
  classical
  apply posSemidef_of_eigenvector_tests H hH
  intro l ⟨v,hv,he⟩
  have he' : H *ᵥ v = (l : ℂ) • v := by simpa [Complex.real_smul] using he
  obtain ⟨w,u,hw,hu,heu,hsu⟩ := exists_balanced_coordinate_eigenvector H E weight
    hSum hBlock hGap hComm hShift (l:ℂ) v hv he'
  have move (i j : Fin 3) (hij : i≠j) (hpos : 0 < w i-w j)
      (hTarget : chargeLower w i j = ![1,1,0]) :
      ∃ x, x≠0 ∧ H *ᵥ x = l • x ∧ 0 ≤ (dotProduct (star x) (H *ᵥ x)).re := by
    let x := (E i j)ᴴ *ᵥ u
    have hD : (E i j*(E i j)ᴴ-(E i j)ᴴ*E i j) *ᵥ u = ((w i-w j : ℤ) : ℝ) • u := by
      rw [hGap i j hij]
      funext a
      rw [Matrix.mulVec_diagonal]
      change ((weight a i-weight a j : ℤ) : ℂ)*u a =
        (((w i-w j : ℤ) : ℝ) : ℂ)*u a
      by_cases h : weight a=w
      · simp [h]
      · rw [hsu a h, mul_zero, mul_zero]
    have hx : x≠0 := lowering_nonzero_of_positive_weight_difference (E i j) u _
      hu (by exact_mod_cast hpos) hD
    have heX : H *ᵥ x = (l:ℂ) • x := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec,hComm,← Matrix.mulVec_mulVec,heu,Matrix.mulVec_smul]
    refine ⟨x,hx,by simpa [Complex.real_smul] using heX,hTest x ?_⟩
    intro a ha
    change (∑ b, (E i j)ᴴ a b * u b)=0
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : weight b=w
    · rw [hShift i j a b hij (by rwa [hb,hTarget]),zero_mul]
    · rw [hsu b hb,mul_zero]
  rcases hw with h | h | h
  · apply move 2 0 (by decide) (by rw [h.2.2,h.1]; decide)
    funext k
    fin_cases k <;> norm_num [chargeLower,h.1,h.2.1,h.2.2]
  · apply move 2 1 (by decide) (by rw [h.2.2,h.2.1]; decide)
    funext k
    fin_cases k <;> norm_num [chargeLower,h.1,h.2.1,h.2.2]
  · have heq : w=![1,1,0] := by
      funext k
      fin_cases k <;> simp [h.1,h.2.1,h.2.2]
    exact ⟨u,hu,by simpa [Complex.real_smul] using heu,hTest u (by simpa only [heq] using hsu)⟩

end WernerNPT.Tabia
