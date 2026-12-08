import WernerNPT.TabiaMatchedPhysicalLift
import WernerNPT.TabiaFlaggedLocalPositivity

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT.Tabia

private def matchedEquiv : TabiaMatchedBasis ≃ {r : TabiaFlaggedIndex // tabiaPhysicallyMatched r} where
  toFun r := ⟨tabiaMatchedPhysicalIndex r,tabia_matched_physical_index_mem r⟩
  invFun r := tabiaPhysicalToMatched r.val
  left_inv := tabia_physical_to_matched_index
  right_inv r := Subtype.ext (tabia_matched_physical_index_eq r.val r.property)

theorem tabia_occupation_anchor_columns_supported
    (w : TabiaFlaggedInput → ℝ) (r : TabiaFlaggedIndex) (t : FixedWernerPair)
    (hn : ¬tabiaPhysicallyMatched r) :
    (faisalColumns (star (occupationAnchor w)) : Matrix TabiaFlaggedIndex FixedWernerPair ℂ) r t=0 := by
  have hneq : r.1.1≠r.1.2 := fun h => hn (congrArg Prod.fst h)
  simp [faisalColumns,occupationAnchor,hneq]

private theorem completion_gram_supported
    (V : Matrix TabiaFlaggedIndex FixedWernerPair ℂ)
    (hV : ∀ r t, ¬tabiaPhysicallyMatched r → V r t=0) :
    ∀ r t, ¬(tabiaPhysicallyMatched r ∧ tabiaPhysicallyMatched t) → (V*Vᴴ) r t=0 := by
  intro r t h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hr : tabiaPhysicallyMatched r
  · have ht : ¬tabiaPhysicallyMatched t := fun ht => h ⟨hr,ht⟩
    simp only [Matrix.conjTranspose_apply,hV _ _ ht,star_zero,mul_zero]
  · simp only [hV _ _ hr,zero_mul]

private theorem completion_gram_submatrix {m k n : Type*} [Fintype n]
    (V : Matrix m n ℂ) (f : k → m) :
    (V*Vᴴ).submatrix f f = (V.submatrix f id)*(V.submatrix f id)ᴴ := by
  ext r t
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,id_eq]

/-- The unmatched physical flag sectors contribute the original
positive product Choi matrix to the completed defect. -/
theorem tabia_physical_completion_psd
    (J : Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ)
    (D : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ)
    (V : Matrix TabiaFlaggedIndex FixedWernerPair ℂ)
    (hJ : J.PosSemidef)
    (hCross : ∀ r t, ¬(tabiaPhysicallyMatched r ↔ tabiaPhysicallyMatched t) → J r t=0)
    (hV : ∀ r t, ¬tabiaPhysicallyMatched r → V r t=0)
    (hMatched : let W := V.submatrix tabiaMatchedPhysicalIndex id
      (D+W*Wᴴ).PosSemidef) :
    (J-tabiaPhysicalComparison J D+V*Vᴴ).PosSemidef := by
  classical
  let Q := tabiaPhysicalComparison J D
  let R := V*Vᴴ-Q
  have hR : ∀ r t, ¬(tabiaPhysicallyMatched r ∧ tabiaPhysicallyMatched t) → R r t=0 := by
    intro r t hn
    have hQ : Q r t=0 := tabia_lift_matched_supported _ _ _ hn
    simp only [R,Matrix.sub_apply,completion_gram_supported V hV r t hn,hQ,sub_zero]
  have hBlock : ((J+R).submatrix
      (Subtype.val : {r : TabiaFlaggedIndex // tabiaPhysicallyMatched r} → TabiaFlaggedIndex)
      Subtype.val).PosSemidef := by
    have hm := hMatched.submatrix matchedEquiv.symm
    convert hm using 1
    ext r t
    have hr : tabiaMatchedPhysicalIndex (matchedEquiv.symm r)=r.val :=
      congrArg Subtype.val (matchedEquiv.apply_symm_apply r)
    have ht : tabiaMatchedPhysicalIndex (matchedEquiv.symm t)=t.val :=
      congrArg Subtype.val (matchedEquiv.apply_symm_apply t)
    have h₁ := congrArg (fun M : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ =>
      M (matchedEquiv.symm r) (matchedEquiv.symm t)) (completion_gram_submatrix V tabiaMatchedPhysicalIndex)
    simp only [R,Q,Matrix.add_apply,Matrix.sub_apply,Matrix.submatrix_apply,tabiaPhysicalComparison,
      tabiaLiftMatched,Matrix.of_apply,r.property,t.property,true_and,ite_true]
    rw [← h₁,Matrix.submatrix_apply,hr,ht]
    change _ = D (tabiaPhysicalToMatched r.val) (tabiaPhysicalToMatched t.val)+(V*Vᴴ) r.val t.val
    rw [tabia_matched_physical_index_eq r.val r.property,tabia_matched_physical_index_eq t.val t.property]
    abel
  have h := psd_add_correction_from_matched_block tabiaPhysicallyMatched J R hJ hCross hR hBlock
  convert h using 1
  dsimp only [Q,R]
  abel

private theorem sum_supported_over_equiv {m k : Type*} [Fintype m] [Fintype k]
    (p : m → Prop) [DecidablePred p] (e : k ≃ {r // p r})
    (f : m → ℂ) (hf : ∀ r, ¬p r → f r=0) :
    (∑ r : m, f r) = ∑ r : k, f (e r).val := by
  classical
  calc
    _ = ∑ r : {r : m // p r}, f r.val := by
      rw [← Finset.subtype_univ p,Finset.sum_subtype_eq_sum_filter]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ hn
      exact hf r (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    _ = _ := (Fintype.sum_equiv e (fun r => f (e r).val)
      (fun r => f r.val) (fun _ => rfl)).symm

private theorem sum_supported_on_matched
    (f : TabiaFlaggedIndex → ℂ) (hf : ∀ r, ¬tabiaPhysicallyMatched r → f r=0) :
    (∑ r : TabiaFlaggedIndex, f r) = ∑ r : TabiaMatchedBasis, f (tabiaMatchedPhysicalIndex r) :=
  sum_supported_over_equiv tabiaPhysicallyMatched matchedEquiv f hf

/-- An anchor annihilated by the matched defect is annihilated by the
physical defect on all flag sectors. -/
theorem tabia_physical_kernel_from_matched
    (J : Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ)
    (D : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ)
    (U : Matrix TabiaFlaggedIndex FixedWernerPair ℂ)
    (hCross : ∀ r t, ¬(tabiaPhysicallyMatched r ↔ tabiaPhysicallyMatched t) → J r t=0)
    (hU : ∀ r t, ¬tabiaPhysicallyMatched r → U r t=0)
    (hMatched : D*(U.submatrix tabiaMatchedPhysicalIndex id)=0) :
    (J-tabiaPhysicalComparison J D)*U=0 := by
  classical
  let E := J-tabiaPhysicalComparison J D
  have hE : E.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex=D :=
    tabia_physical_defect_matched J D
  ext r c
  change (E*U) r c=0
  rw [Matrix.mul_apply]
  rw [sum_supported_on_matched (fun s => E r s * U s c)
    (fun s hs => by rw [hU _ _ hs,mul_zero])]
  by_cases hr : tabiaPhysicallyMatched r
  · let i := tabiaPhysicalToMatched r
    have he : tabiaMatchedPhysicalIndex i=r := tabia_matched_physical_index_eq r hr
    have hh := congrArg (fun A : Matrix TabiaMatchedBasis FixedWernerPair ℂ => A i c) hMatched
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.zero_apply,id_eq] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro s _
    have hs : E r (tabiaMatchedPhysicalIndex s)=D i s := by
      simpa only [Matrix.submatrix_apply,he] using
        congrArg (fun A : Matrix TabiaMatchedBasis TabiaMatchedBasis ℂ => A i s) hE
    exact congrArg (fun z : ℂ => z*U (tabiaMatchedPhysicalIndex s) c) hs
  · apply Finset.sum_eq_zero
    intro s _
    have hs := tabia_matched_physical_index_mem s
    have hJ0 := hCross r (tabiaMatchedPhysicalIndex s) (fun h => hr (h.mpr hs))
    have hQ0 : tabiaPhysicalComparison J D r (tabiaMatchedPhysicalIndex s)=0 :=
      tabia_lift_matched_supported _ _ _ (fun h => hr h.1)
    simp only [E,Matrix.sub_apply,hJ0,hQ0,sub_zero,zero_mul]

/-- Product Choi positivity in the physical double flag space. -/
theorem tabia_physical_flagged_product_psd
    (A B : Matrix (TabiaOccupation12 × Fin 3) (TabiaOccupation12 × Fin 3) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (faisalProductChoi (tabiaFlaggedLocalChoi A B) (tabiaFlaggedLocalChoi B A)).PosSemidef := by
  let e (p : TabiaFlaggedIndex) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  exact ((tabia_flagged_local_choi_psd A B hA hB).kronecker
    (tabia_flagged_local_choi_psd B A hB hA)).submatrix e

end WernerNPT.Tabia
