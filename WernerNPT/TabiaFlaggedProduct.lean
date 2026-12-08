import WernerNPT.TabiaAnchorProductOutput
import WernerNPT.TabiaInputTransposePhysics
import WernerNPT.TabiaQutritAnchor

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

/-- The physical indices exchange the two occupation labels in the
second matched flag block, keeping the output labels in place. -/
def tabiaMatchedPhysicalIndex (r : TabiaMatchedBasis) : TabiaFlaggedIndex :=
  if r.1 then (((true,r.2.1.2),(true,r.2.1.1)),r.2.2) else tabiaMatchedToFlagged r

theorem tabia_completion_columns_on_physical_matched :
    tabiaCompletionColumns.submatrix tabiaMatchedPhysicalIndex id = tabiaMatchedAnchorColumns := by
  rw [← tabia_completion_columns_on_matched]
  ext r o
  rcases r with ⟨f,⟨⟨a,b⟩,c⟩⟩
  cases f
  · rfl
  · by_cases hab : a=b
    · subst b
      rfl
    · simp [tabiaCompletionColumns,tabiaMatchedPhysicalIndex,tabiaMatchedToFlagged,
        faisalColumns,occupationAnchor,hab,Ne.symm hab]

/-- A local flagged map applies its first Choi matrix on flag zero
and its second one on flag one. -/
def tabiaFlaggedLocalChoi {m η : Type*} (A B : Matrix (m × η) (m × η) ℂ) :
    Matrix ((Bool × m) × η) ((Bool × m) × η) ℂ :=
  Matrix.of fun r t =>
    match r.1.1,t.1.1 with
    | false,false => A (r.1.2,r.2) (t.1.2,t.2)
    | true,true => B (r.1.2,r.2) (t.1.2,t.2)
    | _,_ => 0

/-- The flagged product has the original core in its first matched
block and the output-swapped core in its second matched block. -/
theorem tabia_flagged_product_matched_entry
    (A B : Matrix (TabiaOccupation12 × Fin 3) (TabiaOccupation12 × Fin 3) ℂ)
    (r t : TabiaMatchedBasis) :
    faisalProductChoi (tabiaFlaggedLocalChoi A B) (tabiaFlaggedLocalChoi B A)
        (tabiaMatchedPhysicalIndex r) (tabiaMatchedPhysicalIndex t) =
      match r.1,t.1 with
      | false,false => faisalProductChoi A B r.2 t.2
      | true,true => faisalProductChoi A B (tabiaCoreOutputSwap r.2) (tabiaCoreOutputSwap t.2)
      | _,_ => 0 := by
  rcases r with ⟨f,r⟩
  rcases t with ⟨g,t⟩
  cases f <;> cases g
  · rfl
  · exact zero_mul _
  · exact zero_mul _
  · exact mul_comm _ _

/-- The physical product vanishes between unequal joint flag values.
In particular it separates the matched and unmatched sectors. -/
theorem tabia_flagged_product_separates
    {m η : Type*} (A B : Matrix (m × η) (m × η) ℂ)
    (r t : (((Bool × m) × (Bool × m)) × (η × η)))
    (h : ¬ ((r.1.1.1=r.1.2.1) ↔ (t.1.1.1=t.1.2.1))) :
    faisalProductChoi (tabiaFlaggedLocalChoi A B) (tabiaFlaggedLocalChoi B A) r t = 0 := by
  rcases r with ⟨⟨⟨ra,a⟩,⟨rb,b⟩⟩,r⟩
  rcases t with ⟨⟨⟨ta,c⟩,⟨tb,d⟩⟩,t⟩
  cases ra <;> cases rb <;> cases ta <;> cases tb <;>
    simp_all [faisalProductChoi,tabiaFlaggedLocalChoi]

private def swapFlaggedInputs (r : TabiaFlaggedIndex) : TabiaFlaggedIndex :=
  (r.1.swap,r.2)

/-- The input-transposed physical operator, after exchanging input
registers, has the two input occupations and the flag indices in the
order used by the certificate. -/
theorem tabia_flagged_input_transpose_entry (M : Matrix TabiaFlaggedIndex TabiaFlaggedIndex ℂ)
    (r t : TabiaMatchedBasis) :
    faisalChoiInputTranspose M (swapFlaggedInputs (tabiaMatchedPhysicalIndex r))
        (swapFlaggedInputs (tabiaMatchedPhysicalIndex t)) =
      M (tabiaMatchedPhysicalIndex (t.1,(tabiaInputTransposePair r.2 t.2).1))
        (tabiaMatchedPhysicalIndex (r.1,(tabiaInputTransposePair r.2 t.2).2)) := by
  rcases r with ⟨f,r⟩
  rcases t with ⟨g,t⟩
  cases f <;> cases g <;> rfl

end WernerNPT.Tabia
