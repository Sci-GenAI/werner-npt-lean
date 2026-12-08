import WernerNPT.TabiaQutritAnchor
import WernerNPT.TabiaBalancedCoordinates
import Mathlib.Data.Nat.Cast.Field

open Matrix

namespace WernerNPT.Tabia

/-- The two output columns at the balanced weight. -/
def tabiaBalancedAnchorOutput (c : Fin 2) : TabiaOutputColors :=
  if c=0 then (0,1) else (1,0)

/-- A common integer scale for both balanced output anchor columns. -/
theorem tabia_kernel_anchor_scale_divisible :
    ∀ a : TabiaSymmetricInput, tabiaOccupationMultiplicity a ∣ 831600 := by
  decide +kernel

def tabiaScaledKernelAnchorEntry (c : Fin 2) (r : TabiaCoreBasis) : ℤ :=
  if r.1.1=r.1.2 ∧ r.2=tabiaBalancedAnchorOutput c then
    (831600 / tabiaOccupationMultiplicity r.1.1 : ℕ) else 0

/-- The integer anchor coefficients are the physical reciprocal
occupation weights multiplied by the common scale. -/
theorem tabia_scaled_kernel_anchor_entry_eq (c : Fin 2) (f : Bool) (r : TabiaCoreBasis) :
    (tabiaScaledKernelAnchorEntry c r : ℂ) =
      (831600 : ℂ) *
        ((faisalColumns (star tabiaKernelAnchor) : Matrix TabiaFlaggedIndex FixedWernerPair ℂ)
          (tabiaMatchedToFlagged (f,r)) (tabiaBalancedAnchorOutput c)) := by
  rcases r with ⟨⟨a,b⟩,o⟩
  simp only [tabiaScaledKernelAnchorEntry,tabiaMatchedToFlagged,tabiaKernelAnchor,
    faisalColumns,Matrix.of_apply,Pi.star_apply,occupationAnchor,Prod.mk.injEq,eq_self,true_and]
  by_cases ha : a=b <;> by_cases ho : o=tabiaBalancedAnchorOutput c <;>
    simp only [ha,ho,ite_true,ite_false,true_and,false_and,and_false,Int.cast_natCast,
      Int.cast_zero,star_zero,mul_zero]
  have hnonzero : (tabiaOccupationMultiplicity b : ℂ)≠0 := by
    exact_mod_cast (tabia_occupation_multiplicity_positive b).ne'
  rw [Nat.cast_div (tabia_kernel_anchor_scale_divisible b) hnonzero]
  simp only [tabiaAnchorWeight,Complex.ofReal_inv,Complex.ofReal_natCast,star_inv₀,star_natCast,
    Nat.cast_ofNat,div_eq_mul_inv]

end WernerNPT.Tabia
