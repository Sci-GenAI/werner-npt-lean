import WernerNPT.TabiaAnchorSupport
import WernerNPT.FaisalTensorSandwich

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

private def matchedColumns {m : Type*} [DecidableEq m] (p : m → Prop) :
    Matrix {i : m // p i} m ℂ :=
  Matrix.of fun j i => if j.val=i then 1 else 0

private theorem matched_congruence_entries {m : Type*}
    [Fintype m] [DecidableEq m] (p : m → Prop) [DecidablePred p]
    (A : Matrix m m ℂ) (i j : m) :
    ((matchedColumns p)ᴴ * A.submatrix (Subtype.val : {x : m // p x} → m) Subtype.val *
      matchedColumns p : Matrix m m ℂ) i j =
      if p i ∧ p j then A i j else 0 := by
  classical
  let E := matchedColumns p
  let M : Matrix {i : m // p i} {i : m // p i} ℂ := A.submatrix Subtype.val Subtype.val
  change (Eᴴ*M*E) i j = if p i ∧ p j then A i j else 0
  by_cases hi : p i <;> by_cases hj : p j
  · have he (x : {i : m // p i}) : E x i = if x=⟨i,hi⟩ then 1 else 0 := by
      unfold E matchedColumns
      change (if x.val=i then (1 : ℂ) else 0) = _
      simp only [Subtype.ext_iff]
    have hf (x : {i : m // p i}) : E x j = if x=⟨j,hj⟩ then 1 else 0 := by
      unfold E matchedColumns
      change (if x.val=j then (1 : ℂ) else 0) = _
      simp only [Subtype.ext_iff]
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,he,apply_ite,star_one,star_zero,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Matrix.mul_apply]
    simp [hf,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,M,hi,hj]
  · have h (x : {i : m // p i}) : E x j=0 := by
      simp [E,matchedColumns,show x.val≠j by
        intro he
        exact hj (he ▸ x.property)]
    simp [Matrix.mul_apply,h,hj]
  · have h (x : {i : m // p i}) : E x i=0 := by
      simp [E,matchedColumns,show x.val≠i by
        intro he
        exact hi (he ▸ x.property)]
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply,h,hi]
  · have h (x : {i : m // p i}) : E x i=0 := by
      simp [E,matchedColumns,show x.val≠i by
        intro he
        exact hi (he ▸ x.property)]
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply,h,hi]

/-- A principal block that vanishes off its support can be verified
entirely on that support. -/
theorem psd_from_supported_principal_block {m : Type*}
    [Fintype m] [DecidableEq m] (p : m → Prop) [DecidablePred p]
    (A : Matrix m m ℂ)
    (hZero : ∀ i j, ¬(p i ∧ p j) → A i j=0)
    (hPSD : (A.submatrix (fun x : {i : m // p i} => x.val) Subtype.val).PosSemidef) :
    A.PosSemidef := by
  have h := hPSD.conjTranspose_mul_mul_same (matchedColumns p)
  convert h using 1
  ext i j
  rw [matched_congruence_entries]
  by_cases hz : p i ∧ p j
  · simp [hz]
  · simp [hz,hZero _ _ hz]

/-- Only the matched block needs checking when the correction is
supported there and the complementary physical block is PSD. -/
theorem psd_add_correction_from_matched_block {m : Type*}
    [Fintype m] [DecidableEq m] (p : m → Prop) [DecidablePred p]
    (J R : Matrix m m ℂ)
    (hJ : J.PosSemidef)
    (hCross : ∀ i j, ¬(p i ↔ p j) → J i j=0)
    (hSupport : ∀ i j, ¬(p i ∧ p j) → R i j=0)
    (hPSD : ((J+R).submatrix (fun x : {i : m // p i} => x.val) Subtype.val).PosSemidef) :
    (J+R).PosSemidef := by
  let E := matchedColumns p
  let F := matchedColumns (fun i => ¬p i)
  have h := (hPSD.conjTranspose_mul_mul_same E).add
    ((hJ.submatrix (fun x : {i : m // ¬p i} => x.val)).conjTranspose_mul_mul_same F)
  convert h using 1
  ext i j
  simp only [Matrix.add_apply]
  rw [matched_congruence_entries,matched_congruence_entries]
  by_cases hi : p i <;> by_cases hj : p j
  · simp [hi,hj]
  · have h1 : J i j=0 := hCross _ _ (fun he => hj (he.mp hi))
    have h2 : R i j=0 := hSupport _ _ (fun he => hj he.2)
    simp [hi,hj,h1,h2]
  · have h1 : J i j=0 := hCross _ _ (fun he => hi (he.mpr hj))
    have h2 : R i j=0 := hSupport _ _ (fun he => hi he.1)
    simp [hi,hj,h1,h2]
  · have h2 : R i j=0 := hSupport _ _ (fun he => hi he.1)
    simp [hi,hj,h2]

/-- The input transpose preserves support in the matched flag
sector since it exchanges both input tuples together. -/
theorem tabia_input_transpose_supported {ι η : Type*}
    (p : ι → Prop) (A : Matrix (ι × η) (ι × η) ℂ)
    (hA : ∀ i j, ¬(p i.1 ∧ p j.1) → A i j=0) :
    ∀ i j, ¬(p i.1 ∧ p j.1) → faisalChoiInputTranspose A i j=0 := by
  intro i j h
  apply hA (j.1,i.2) (i.1,j.2)
  exact fun he => h he.symm

end WernerNPT.Tabia
