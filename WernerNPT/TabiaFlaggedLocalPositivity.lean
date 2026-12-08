import WernerNPT.TabiaFlaggedProduct
import WernerNPT.TabiaPartyCompression

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

section Flagged
variable {m η : Type*} [Fintype m] [Fintype η] [DecidableEq m] [DecidableEq η]

/-- A disjoint flag block preserves local Choi positivity. -/
theorem tabia_flagged_local_choi_psd (A B : Matrix (m × η) (m × η) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (tabiaFlaggedLocalChoi A B).PosSemidef := by
  let dropFlag (p : (Bool × m) × η) := (p.1.2,p.2)
  let mark (f : Bool) (p : (Bool × m) × η) : ℂ := if p.1.1=f then 1 else 0
  let d (f : Bool) := Matrix.diagonal (mark f)
  have h := ((hA.submatrix dropFlag).conjTranspose_mul_mul_same (d false)).add
    ((hB.submatrix dropFlag).conjTranspose_mul_mul_same (d true))
  have hd (f : Bool) : (d f)ᴴ = d f := by
    ext r t
    by_cases hrt : r=t
    · subst t
      by_cases hf : r.1.1=f <;> simp [d,mark,Matrix.conjTranspose_apply,hf]
    · simp [d,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hrt,Ne.symm hrt]
  rw [hd,hd] at h
  convert h using 1
  ext r t
  rcases r with ⟨⟨f,i⟩,x⟩
  rcases t with ⟨⟨g,j⟩,y⟩
  cases f <;> cases g <;>
    simp [d,mark,dropFlag,Matrix.diagonal_mul,Matrix.mul_diagonal,tabiaFlaggedLocalChoi]

/-- The same uniform identity floor holds after adjoining the flag. -/
theorem tabia_flagged_local_choi_floor (A B : Matrix (m × η) (m × η) ℂ) (s : ℝ)
    (hA : (A-s • 1).PosSemidef) (hB : (B-s • 1).PosSemidef) :
    (tabiaFlaggedLocalChoi A B-s • 1).PosSemidef := by
  have h := tabia_flagged_local_choi_psd (A-s • 1) (B-s • 1) hA hB
  convert h using 1
  ext r t
  rcases r with ⟨⟨f,i⟩,x⟩
  rcases t with ⟨⟨g,j⟩,y⟩
  cases f <;> cases g <;>
    simp [tabiaFlaggedLocalChoi,Matrix.one_apply,Prod.mk.injEq]

end Flagged

/-- Both flagged local factors in the qutrit certificate have the
strictly positive floor 29/1109. -/
theorem tabia_fixed_flagged_local_floors :
    let L := tabiaAliceOccupationChoi (11235000/754973)
    let M := tabiaBobOccupationChoi (-1080/1109)
    0 < (29/1109 : ℝ) ∧
      (tabiaFlaggedLocalChoi L M-(29/1109 : ℝ) • 1).PosSemidef ∧
      (tabiaFlaggedLocalChoi M L-(29/1109 : ℝ) • 1).PosSemidef := by
  have hf : (1 : ℝ)+(-1080/1109)=29/1109 := by norm_num
  obtain ⟨hA,hB⟩ := tabia_party_choi_floors (-1080/1109) (11235000/754973)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hf] at hA hB
  exact ⟨by norm_num,tabia_flagged_local_choi_floor _ _ _ hA hB,
    tabia_flagged_local_choi_floor _ _ _ hB hA⟩

end WernerNPT.Tabia
