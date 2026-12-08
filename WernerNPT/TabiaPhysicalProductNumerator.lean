import WernerNPT.TabiaCorePartyProduct
import WernerNPT.TabiaPhysicalCertificate

open Matrix

namespace WernerNPT.Tabia

private def partyIndex (p : TabiaCoreBasis) : TabiaPartyOccupation × TabiaPartyOccupation :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

private theorem core_from_partyIndex (p : TabiaCoreBasis) :
    tabiaCoreFromParty (partyIndex p) = p := by
  rcases p with ⟨⟨a,b⟩,x,y⟩
  rfl

set_option maxRecDepth 4000 in
/-- The core product identity on the certificate's physical indexing. -/
theorem tabia_core_product_numerator_physical (r t : TabiaCoreBasis) :
    (tabiaCoreProductNumerator r t : ℂ) =
      (tabiaProductScale : ℂ) *
        faisalProductChoi (tabiaAliceOccupationChoi (11235000/754973))
          (tabiaBobOccupationChoi (-1080/1109)) r t := by
  have h := tabia_core_party_product (partyIndex r) (partyIndex t)
  rw [core_from_partyIndex,core_from_partyIndex] at h
  exact h

private theorem product_entry (r t : TabiaMatchedBasis) :
    tabiaFlaggedProductMatrix (tabiaMatchedPhysicalIndex r) (tabiaMatchedPhysicalIndex t) =
      match r.1,t.1 with
      | false,false => faisalProductChoi (tabiaAliceOccupationChoi (11235000/754973))
          (tabiaBobOccupationChoi (-1080/1109)) r.2 t.2
      | true,true => faisalProductChoi (tabiaAliceOccupationChoi (11235000/754973))
          (tabiaBobOccupationChoi (-1080/1109)) (tabiaCoreOutputSwap r.2) (tabiaCoreOutputSwap t.2)
      | _,_ => 0 := by
  unfold tabiaFlaggedProductMatrix tabiaFlaggedAlice tabiaFlaggedBob
  exact tabia_flagged_product_matched_entry
    (tabiaAliceOccupationChoi (11235000/754973)) (tabiaBobOccupationChoi (-1080/1109)) r t

private theorem matched_product_entry (r t : TabiaMatchedBasis) :
    tabiaMatchedProductNumerator r t =
      match r.1,t.1 with
      | false,false => tabiaCoreProductNumerator r.2 t.2
      | true,true => tabiaCoreProductNumerator (tabiaCoreOutputSwap r.2) (tabiaCoreOutputSwap t.2)
      | _,_ => 0 := rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 250000 in
/-- The integer numerator uses the physical local Choi factors
and matched indexing of the all-copy criterion. -/
theorem tabia_matched_product_numerator_physical :
    tabiaMatchedProductNumerator.map (fun x : ℤ => (x : ℂ)) =
      (tabiaProductScale : ℂ) •
        tabiaFlaggedProductMatrix.submatrix tabiaMatchedPhysicalIndex tabiaMatchedPhysicalIndex := by
  apply Matrix.ext
  intro r t
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.submatrix_apply,matched_product_entry,product_entry]
  rcases r with ⟨f,r⟩
  rcases t with ⟨g,t⟩
  cases f <;> cases g
  · exact tabia_core_product_numerator_physical r t
  · simp only [Prod.fst,Int.cast_zero,smul_eq_mul,mul_zero]
  · simp only [Prod.fst,Int.cast_zero,smul_eq_mul,mul_zero]
  · exact tabia_core_product_numerator_physical (tabiaCoreOutputSwap r) (tabiaCoreOutputSwap t)

end WernerNPT.Tabia
