import WernerNPT.TabiaColorWeightBracket
import WernerNPT.TabiaCoreRaisingGenerator
import WernerNPT.TabiaDominantWeightRows

open Matrix
open scoped Kronecker

namespace WernerNPT.Tabia

private theorem kronecker_diagonal_sum {a b : Type*} [DecidableEq a] [DecidableEq b]
    (u : a → ℂ) (v : b → ℂ) :
    diagonal u ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix a a ℂ) ⊗ₖ diagonal v =
      diagonal (fun r : a × b => u r.1 + v r.2) := by
  apply Matrix.ext
  rintro ⟨r,s⟩ ⟨t,w⟩
  by_cases h : r=t <;> by_cases k : s=w <;>
    simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, h, k]

private def inputGap (i j : Fin 3) (w : TabiaInputWord) : ℂ :=
  (wordColorCount w i : ℂ) - (wordColorCount w j : ℂ)

private def outputGap (i j a : Fin 3) : ℂ :=
  (if a=i then 1 else 0) - (if a=j then 1 else 0)

private def signedInputGenerator (i j : Fin 3) :
    Matrix (TabiaInputWord × TabiaInputWord) (TabiaInputWord × TabiaInputWord) ℂ :=
  (1 : Matrix TabiaInputWord TabiaInputWord ℂ) ⊗ₖ
      diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator i j) -
    diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator j i) ⊗ₖ
      (1 : Matrix TabiaInputWord TabiaInputWord ℂ)

private theorem signed_input_sum (i j : Fin 3) :
    signedInputGenerator i j =
      (-diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator j i)) ⊗ₖ
        (1 : Matrix TabiaInputWord TabiaInputWord ℂ) +
      (1 : Matrix TabiaInputWord TabiaInputWord ℂ) ⊗ₖ
        diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator i j) := by
  apply Matrix.ext
  intro r t
  simp only [signedInputGenerator, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.neg_apply, neg_mul, sub_eq_add_neg, add_comm]

/-- The physical commutator is diagonal with Alice's dual input
weight and the ordinary weights on the other three registers. -/
theorem tabia_physical_word_generator_bracket (i j : Fin 3) :
    tabiaPhysicalWordGenerator i j * tabiaPhysicalWordGenerator j i -
      tabiaPhysicalWordGenerator j i * tabiaPhysicalWordGenerator i j =
      diagonal (fun w : TabiaPhysicalWord =>
        inputGap j i w.1.1 + inputGap i j w.1.2 +
        (outputGap i j w.2.1 + outputGap i j w.2.2)) := by
  have hInput :
      signedInputGenerator i j * signedInputGenerator j i -
        signedInputGenerator j i * signedInputGenerator i j =
        diagonal (fun w : TabiaInputWord × TabiaInputWord =>
          inputGap j i w.1 + inputGap i j w.2) := by
    rw [signed_input_sum i j, signed_input_sum j i, tabia_kronecker_bracket]
    simp only [neg_mul_neg, tabia_word_color_generator_bracket]
    exact kronecker_diagonal_sum (inputGap j i) (inputGap i j)
  have hOutput :
      tabiaOutputPairGenerator i j * tabiaOutputPairGenerator j i -
        tabiaOutputPairGenerator j i * tabiaOutputPairGenerator i j =
        diagonal (fun w : TabiaOutputColors => outputGap i j w.1 + outputGap i j w.2) := by
    have heb (a b : Fin 3) : tabiaOutputPairGenerator a b =
        tabiaColorGenerator a b ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ tabiaColorGenerator a b :=
      tabia_output_pair_generator_eq_kronecker a b
    rw [heb i j, heb j i, tabia_kronecker_bracket, tabia_color_generator_bracket]
    exact kronecker_diagonal_sum (outputGap i j) (outputGap i j)
  have heb (a b : Fin 3) : tabiaPhysicalWordGenerator a b =
      signedInputGenerator a b ⊗ₖ (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ) +
      (1 : Matrix (TabiaInputWord × TabiaInputWord) _ ℂ) ⊗ₖ tabiaOutputPairGenerator a b :=
    tabia_physical_word_generator_formula a b
  rw [heb i j, heb j i, tabia_kronecker_bracket, hInput, hOutput, kronecker_diagonal_sum]

end WernerNPT.Tabia
