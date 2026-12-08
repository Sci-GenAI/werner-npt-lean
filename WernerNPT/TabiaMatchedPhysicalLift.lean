import WernerNPT.TabiaFlaggedProduct
import WernerNPT.TabiaMatchedFlags

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

/-- The two local flag values agree on the physical matched sector. -/
def tabiaPhysicallyMatched (r : TabiaFlaggedIndex) : Prop :=
  r.1.1.1 = r.1.2.1

instance (r : TabiaFlaggedIndex) : Decidable (tabiaPhysicallyMatched r) :=
  inferInstanceAs (Decidable (r.1.1.1 = r.1.2.1))

/-- Recover the certificate labels from a matched physical index. -/
def tabiaPhysicalToMatched (r : TabiaFlaggedIndex) : TabiaMatchedBasis :=
  if r.1.1.1 then (true,((r.1.2.2,r.1.1.2),r.2))
  else (false,((r.1.1.2,r.1.2.2),r.2))

@[simp] theorem tabia_matched_physical_index_mem (r : TabiaMatchedBasis) :
    tabiaPhysicallyMatched (tabiaMatchedPhysicalIndex r) := by
  rcases r with ⟨f,r⟩
  cases f <;> rfl

@[simp] theorem tabia_physical_to_matched_index (r : TabiaMatchedBasis) :
    tabiaPhysicalToMatched (tabiaMatchedPhysicalIndex r)=r := by
  rcases r with ⟨f,r⟩
  cases f <;> rfl

theorem tabia_matched_physical_index_eq (r : TabiaFlaggedIndex) (h : tabiaPhysicallyMatched r) :
    tabiaMatchedPhysicalIndex (tabiaPhysicalToMatched r)=r := by
  rcases r with ⟨⟨⟨fa,a⟩,⟨fb,b⟩⟩,o⟩
  change fa=fb at h
  subst fb
  cases fa <;> rfl

/-- Extend a certificate matrix by zero on the unmatched flags. -/
def tabiaLiftMatched (A : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ) :
    Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ :=
  Matrix.of fun r t =>
    if tabiaPhysicallyMatched r ∧ tabiaPhysicallyMatched t then
      A (tabiaPhysicalToMatched r) (tabiaPhysicalToMatched t) else 0

theorem tabia_lift_matched_supported (A : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ)
    (r t : TabiaFlaggedIndex) (h : ¬(tabiaPhysicallyMatched r ∧ tabiaPhysicallyMatched t)) :
    tabiaLiftMatched A r t=0 := by
  exact if_neg h

@[simp] theorem tabia_lift_matched_entry (A : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ)
    (r t : TabiaMatchedBasis) :
    tabiaLiftMatched A (tabiaMatchedPhysicalIndex r) (tabiaMatchedPhysicalIndex t)=A r t := by
  simp [tabiaLiftMatched]

/-- The comparison operator is zero outside the matched flags; the
defect on the unmatched flags therefore equals the product Choi operator. -/
def tabiaPhysicalComparison (J : Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ)
    (D : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ) :
    Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ :=
  tabiaLiftMatched (J.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex-D)

theorem tabia_physical_defect_matched (J : Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ)
    (D : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ) :
    (J-tabiaPhysicalComparison J D).submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex=D := by
  ext r t
  simp [tabiaPhysicalComparison,sub_sub_cancel]

/-- A verified matched comparison gives positivity of the full
physical sum with the product Choi operator. -/
theorem tabia_physical_comparison_plus_psd
    (A B : Matrix (TabiaOccupation12 × Fin 3) (TabiaOccupation12 × Fin 3) ℂ)
    (D : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ)
    (hJ : (faisalProductChoi (tabiaFlaggedLocalChoi A B) (tabiaFlaggedLocalChoi B A)).PosSemidef)
    (hMatched :
      let J := (faisalProductChoi (tabiaFlaggedLocalChoi A B) (tabiaFlaggedLocalChoi B A)).submatrix
        tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex
      (J+J-D).PosSemidef) :
    let J := faisalProductChoi (tabiaFlaggedLocalChoi A B) (tabiaFlaggedLocalChoi B A)
    (J+tabiaPhysicalComparison J D).PosSemidef := by
  classical
  let J := faisalProductChoi (tabiaFlaggedLocalChoi A B) (tabiaFlaggedLocalChoi B A)
  change (J+tabiaPhysicalComparison J D).PosSemidef
  have hBlock :
      ((J+tabiaPhysicalComparison J D).submatrix
        (Subtype.val : {r : TabiaFlaggedIndex // tabiaPhysicallyMatched r} → TabiaFlaggedIndex)
        Subtype.val).PosSemidef := by
    let m (p : {r : TabiaFlaggedIndex // tabiaPhysicallyMatched r}) := tabiaPhysicalToMatched p.val
    have he (p : {r : TabiaFlaggedIndex // tabiaPhysicallyMatched r}) :
        tabiaMatchedPhysicalIndex (tabiaPhysicalToMatched p.val)=p.val :=
      tabia_matched_physical_index_eq p.val p.property
    have h := hMatched.submatrix m
    convert h using 1
    ext r t
    simp only [Matrix.add_apply,Matrix.submatrix_apply,Matrix.sub_apply,tabiaPhysicalComparison,
      tabiaLiftMatched,Matrix.of_apply,r.property,t.property,true_and,ite_true,m,he] <;> abel
  exact psd_add_correction_from_matched_block tabiaPhysicallyMatched J
    (tabiaPhysicalComparison J D) hJ (tabia_flagged_product_separates A B)
    (tabia_lift_matched_supported _) hBlock

private def physicalInputSwap (r : TabiaFlaggedIndex) : TabiaFlaggedIndex :=
  (r.1.swap,r.2)

private theorem physical_input_swap_involutive : Function.Involutive physicalInputSwap := by
  intro r
  rfl

private theorem physically_matched_swap (r : TabiaFlaggedIndex) :
    tabiaPhysicallyMatched (physicalInputSwap r) ↔ tabiaPhysicallyMatched r :=
  eq_comm

/-- Positivity of the relabeled matched input transpose lifts to the
input transpose of the full physical comparison. -/
theorem tabia_lift_matched_input_transpose_psd (A : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ)
    (hMatched : (Matrix.of fun r t : TabiaMatchedBasis =>
      let p := tabiaInputTransposePair r.2 t.2
      A (t.1,p.1) (r.1,p.2)).PosSemidef) :
    (faisalChoiInputTranspose (tabiaLiftMatched A)).PosSemidef := by
  classical
  let M := faisalChoiInputTranspose (tabiaLiftMatched A)
  let R := M.submatrix physicalInputSwap physicalInputSwap
  have hM : ∀ r t, ¬(tabiaPhysicallyMatched r ∧ tabiaPhysicallyMatched t) → M r t=0 :=
    tabia_input_transpose_supported (fun r : TabiaFlaggedInput × TabiaFlaggedInput =>
      r.1.1=r.2.1) (tabiaLiftMatched A) (tabia_lift_matched_supported A)
  have hR : R.PosSemidef := by
    refine psd_from_supported_principal_block tabiaPhysicallyMatched R ?_ ?_
    · intro r t hn
      exact hM _ _ (fun hv => hn ⟨(physically_matched_swap r).mp hv.1,
        (physically_matched_swap t).mp hv.2⟩)
    · let m (p : {r : TabiaFlaggedIndex // tabiaPhysicallyMatched r}) := tabiaPhysicalToMatched p.val
      have he (p : {r : TabiaFlaggedIndex // tabiaPhysicallyMatched r}) :
          tabiaMatchedPhysicalIndex (m p)=p.val := tabia_matched_physical_index_eq p.val p.property
      convert hMatched.submatrix m using 1
      ext r t
      simp only [R,M,Matrix.submatrix_apply,Matrix.of_apply]
      rw [← he r,← he t]
      have hentry := tabia_flagged_input_transpose_entry (tabiaLiftMatched A) (m r) (m t)
      rw [tabia_lift_matched_entry] at hentry
      exact hentry
  have h := hR.submatrix physicalInputSwap
  convert h using 1
  ext r t
  change M r t = M (physicalInputSwap (physicalInputSwap r)) (physicalInputSwap (physicalInputSwap t))
  rw [physical_input_swap_involutive r,physical_input_swap_involutive t]

end WernerNPT.Tabia
