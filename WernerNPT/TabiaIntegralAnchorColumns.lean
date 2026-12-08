import WernerNPT.TabiaWeightedAnchorCovariance
import WernerNPT.TabiaMatchedPhysicalKernelCast

open Matrix

namespace WernerNPT.Tabia

set_option maxHeartbeats 450000
set_option maxRecDepth 12000

/-- Integral anchor vector for every physical output pair. -/
def tabiaIntegralAnchorColumn (o : TabiaOutputColors) (r : TabiaCoreBasis) : ℤ :=
  if r.1.1=r.1.2 ∧ r.2=o then (831600 / tabiaOccupationMultiplicity r.1.1 : ℕ) else 0

theorem tabia_integral_anchor_column_balanced (c : Fin 2) :
    tabiaIntegralAnchorColumn (tabiaBalancedAnchorOutput c) = tabiaScaledKernelAnchorEntry c :=
  rfl

private noncomputable def reciprocalEntry (r : TabiaCoreBasis) (o : TabiaOutputColors) : ℂ :=
  if r.1.1=r.1.2 ∧ r.2=o then (↑((tabiaOccupationMultiplicity r.1.1 : ℝ)⁻¹) : ℂ) else 0

private theorem projected_entry (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    tabiaProjectedAnchor r o = reciprocalEntry r o := by
  unfold tabiaProjectedAnchor
  rw [Matrix.mul_assoc,tabia_core_raw_bell_projection]
  exact tabia_core_bell_inverse_gram_entry r o

private theorem physical_unpermuted_entry (f : Bool) (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    tabiaPhysicalKernelColumns (tabiaMatchedToFlagged (f,r)) o = reciprocalEntry r o := by
  rcases r with ⟨⟨a,b⟩,w⟩
  simp only [tabiaPhysicalKernelColumns,tabiaMatchedToFlagged,tabiaKernelAnchor,reciprocalEntry,
    faisalColumns,Matrix.of_apply,Pi.star_apply,occupationAnchor,Prod.mk.injEq,eq_self,true_and]
  by_cases ha : a=b <;> by_cases ho : w=o <;>
    simp only [ha,ho,ite_true,ite_false,true_and,false_and,and_false,star_zero,tabiaAnchorWeight,
      Complex.ofReal_inv,Complex.ofReal_natCast,star_inv₀,star_natCast]

private theorem physical_index_entry (f : Bool) (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    tabiaPhysicalKernelColumns (tabiaMatchedPhysicalIndex (f,r)) o = reciprocalEntry r o := by
  rcases r with ⟨⟨a,b⟩,w⟩
  cases f
  · exact physical_unpermuted_entry false ((a,b),w) o
  · change tabiaPhysicalKernelColumns (tabiaMatchedToFlagged (true,((b,a),w))) o =
      reciprocalEntry ((a,b),w) o
    rw [physical_unpermuted_entry]
    by_cases h : a=b
    · subst b
      rfl
    · have hn := Ne.symm h
      simp only [reciprocalEntry,Prod.fst,Prod.snd,h,hn,false_and,ite_false]

private theorem integral_entry_cast (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    (tabiaIntegralAnchorColumn o r : ℂ)=(831600 : ℂ)*reciprocalEntry r o := by
  rcases r with ⟨⟨a,b⟩,w⟩
  by_cases h : a=b ∧ w=o
  · obtain ⟨hab, hwo⟩ := h
    subst b
    subst o
    simp only [tabiaIntegralAnchorColumn,reciprocalEntry,eq_self,and_self,ite_true,Int.cast_natCast]
    have hd : (tabiaOccupationMultiplicity a : ℂ) ≠ 0 := by
      exact_mod_cast (tabia_occupation_multiplicity_positive a).ne'
    rw [Nat.cast_div (tabia_kernel_anchor_scale_divisible a) hd]
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast,Nat.cast_ofNat,div_eq_mul_inv]
  · simp only [tabiaIntegralAnchorColumn,reciprocalEntry,Prod.fst,Prod.snd,h,ite_false,
      Int.cast_zero,mul_zero]

/-- The integral vectors are a common scalar times the projected Bell
anchor in all nine columns. -/
theorem tabia_integral_anchor_eq_projected (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    (tabiaIntegralAnchorColumn o r : ℂ)=(831600 : ℂ)*tabiaProjectedAnchor r o := by
  rw [projected_entry]
  exact integral_entry_cast r o

/-- The same integral vectors occur in the actual flag-matched
physical kernel anchor. -/
theorem tabia_integral_anchor_eq_physical (f : Bool) (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    (tabiaIntegralAnchorColumn o r : ℂ) =
      (831600 : ℂ)*tabiaPhysicalKernelColumns (tabiaMatchedPhysicalIndex (f,r)) o := by
  rw [physical_index_entry]
  exact integral_entry_cast r o

theorem tabia_integral_anchor_output_swap (r : TabiaCoreBasis) (o : TabiaOutputColors) :
    tabiaIntegralAnchorColumn o (tabiaCoreOutputSwap r) =
      tabiaIntegralAnchorColumn o.swap r := by
  rcases r with ⟨⟨a,b⟩,x,y⟩
  rcases o with ⟨z,w⟩
  simp only [tabiaIntegralAnchorColumn,tabiaCoreOutputSwap,Prod.swap,Prod.fst,Prod.snd,
    Prod.mk.injEq,and_assoc,and_comm,and_left_comm]

end WernerNPT.Tabia
