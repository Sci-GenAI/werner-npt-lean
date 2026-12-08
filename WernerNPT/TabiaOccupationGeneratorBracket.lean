import WernerNPT.TabiaPhysicalWordBracket
import WernerNPT.TabiaCoreAnchorGram
import WernerNPT.TabiaNormalizedCovariance

open Matrix

namespace WernerNPT.Tabia


/-- Color action on orthonormal physical occupation coordinates. -/
noncomputable def tabiaNormalizedCoreGenerator (i j : Fin 3) :
    Matrix TabiaCoreBasis TabiaCoreBasis ℂ :=
  occupationScale tabiaCoreMass * tabiaCoreOccupationGenerator i j * occupationInvScale tabiaCoreMass

/-- The adjoint exchanges source and target colors in the exact
physical occupation metric. -/
theorem tabia_normalized_core_generator_adjoint (i j : Fin 3) :
    (tabiaNormalizedCoreGenerator i j)ᴴ = tabiaNormalizedCoreGenerator j i := by
  let C := occupationColumns tabiaPhysicalGrade
  let T := tabiaPhysicalWordGenerator i j
  have hStar : Tᴴ*C=C*tabiaCoreOccupationGenerator j i := by
    rw [show Tᴴ=tabiaPhysicalWordGenerator j i from tabia_physical_word_generator_adjoint i j]
    exact tabia_core_generator_intertwines j i
  exact (normalized_occupation_action_adjoint C T (tabiaCoreOccupationGenerator i j)
    (tabiaCoreOccupationGenerator j i) tabiaCoreMass tabia_core_mass_pos
    tabia_core_occupation_gram (tabia_core_generator_intertwines i j) hStar).symm

private theorem histogram_color_count (w : TabiaInputWord) (a : Fin 3) :
    ((diagramHistogram w).val a).val = wordColorCount w a := rfl

private theorem physical_generator_bracket_weight (i j : Fin 3) :
    tabiaPhysicalWordGenerator i j * tabiaPhysicalWordGenerator j i -
      tabiaPhysicalWordGenerator j i * tabiaPhysicalWordGenerator i j =
      diagonal (fun w : TabiaPhysicalWord =>
        ((tabiaCoreWeight (tabiaPhysicalGrade w) i - tabiaCoreWeight (tabiaPhysicalGrade w) j : ℤ) : ℂ)) := by
  rw [tabia_physical_word_generator_bracket]
  apply congrArg diagonal
  funext w
  rw [Int.cast_sub, tabia_core_weight_entry, tabia_core_weight_entry]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast,
    tabiaPhysicalGrade, Prod.fst, Prod.snd, histogram_color_count]
  change ((wordColorCount w.1.1 j : ℂ) - (wordColorCount w.1.1 i : ℂ)) +
      ((wordColorCount w.1.2 i : ℂ) - (wordColorCount w.1.2 j : ℂ)) +
      (((if w.2.1=i then (1:ℂ) else 0) - (if w.2.1=j then 1 else 0)) +
        ((if w.2.2=i then 1 else 0) - (if w.2.2=j then 1 else 0))) = _
  by_cases hij : i=j <;> by_cases hxi : w.2.1=i <;> by_cases hxj : w.2.1=j <;>
    by_cases hyi : w.2.2=i <;> by_cases hyj : w.2.2=j <;>
    simp only [hij, (show (j=i) ↔ i=j from eq_comm), hxi, hxj, hyi, hyj, eq_self, ite_true, ite_false, Int.cast_zero, Int.cast_one] <;> ring

set_option maxRecDepth 6000 in
/-- The normalized core generator has the signed physical weight
gap as its commutator with its adjoint. -/
theorem tabia_normalized_core_generator_bracket (i j : Fin 3) :
    tabiaNormalizedCoreGenerator i j * (tabiaNormalizedCoreGenerator i j)ᴴ -
      (tabiaNormalizedCoreGenerator i j)ᴴ * tabiaNormalizedCoreGenerator i j =
      diagonal (fun r : TabiaCoreBasis => ((tabiaCoreWeight r i - tabiaCoreWeight r j : ℤ) : ℂ)) := by
  let C := occupationColumns tabiaPhysicalGrade
  let Q := C * occupationInvScale tabiaCoreMass
  let T := tabiaPhysicalWordGenerator
  let R := tabiaNormalizedCoreGenerator
  let gap (r : TabiaCoreBasis) : ℂ := ((tabiaCoreWeight r i - tabiaCoreWeight r j : ℤ) : ℂ)
  have hQ : Qᴴ*Q=1 := normalized_occupation_isometry C tabiaCoreMass tabia_core_mass_pos
    tabia_core_occupation_gram
  have hAct (a b : Fin 3) : T a b * Q = Q * R a b :=
    normalized_occupation_action C (T a b) (tabiaCoreOccupationGenerator a b) tabiaCoreMass
      tabia_core_mass_pos (tabia_core_generator_intertwines a b)
  have hProduct (a b c d : Fin 3) : (T a b * T c d)*Q = Q*(R a b * R c d) := by
    rw [Matrix.mul_assoc, hAct c d, ← Matrix.mul_assoc, hAct a b, Matrix.mul_assoc]
  have hDiag : diagonal (gap ∘ tabiaPhysicalGrade) * Q = Q * diagonal gap := by
    apply Matrix.ext
    intro w r
    by_cases h : tabiaPhysicalGrade w=r
    · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply, h, mul_comm]
    · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply, Q, C,
        occupationInvScale, occupationColumns, Matrix.of_apply, h, ite_false, zero_mul, mul_zero]
  have hBracket : Q*(R i j * R j i - R j i * R i j) = Q*diagonal gap := by
    calc
      _ = (T i j * T j i - T j i * T i j)*Q := by
        rw [Matrix.sub_mul, hProduct, hProduct, Matrix.mul_sub]
      _ = diagonal (gap ∘ tabiaPhysicalGrade)*Q := by
        rw [show T i j * T j i - T j i * T i j = diagonal (gap ∘ tabiaPhysicalGrade) from
          physical_generator_bracket_weight i j]
      _ = _ := hDiag
  rw [tabia_normalized_core_generator_adjoint]
  have hCancel := congrArg (fun X : Matrix TabiaPhysicalWord TabiaCoreBasis ℂ => Qᴴ*X) hBracket
  simpa only [← Matrix.mul_assoc, hQ, Matrix.one_mul] using hCancel

end WernerNPT.Tabia
