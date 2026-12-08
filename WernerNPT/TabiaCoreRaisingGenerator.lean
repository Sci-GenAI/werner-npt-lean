import WernerNPT.TabiaOccupationRaisingAction
import WernerNPT.TabiaPhysicalWordCoordinates
import WernerNPT.TabiaAnchorCovariance
import WernerNPT.TabiaAnchorOutputSpan

open Matrix
open scoped Kronecker

namespace WernerNPT.Tabia

private theorem tensor_left_intertwines {u v a b : Type*}
    [Fintype u] [Fintype v] [Fintype a] [Fintype b]
    [DecidableEq v] [DecidableEq b]
    (T : Matrix u u ℂ) (R : Matrix a a ℂ) (C : Matrix u a ℂ) (D : Matrix v b ℂ)
    (h : T*C=C*R) :
    (T ⊗ₖ (1 : Matrix v v ℂ))*(C ⊗ₖ D) = (C ⊗ₖ D)*(R ⊗ₖ (1 : Matrix b b ℂ)) := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,h]

private theorem tensor_right_intertwines {u v a b : Type*}
    [Fintype u] [Fintype v] [Fintype a] [Fintype b]
    [DecidableEq u] [DecidableEq a]
    (T : Matrix v v ℂ) (R : Matrix b b ℂ) (C : Matrix u a ℂ) (D : Matrix v b ℂ)
    (h : T*D=D*R) :
    ((1 : Matrix u u ℂ) ⊗ₖ T)*(C ⊗ₖ D) = (C ⊗ₖ D)*((1 : Matrix a a ℂ) ⊗ₖ R) := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,h]

private abbrev coreWordInput := TabiaInputWord × TabiaInputWord
private abbrev coreOccupationInput := TabiaSymmetricInput × TabiaSymmetricInput

private def colorWord (i j : Fin 3) : Matrix TabiaInputWord TabiaInputWord ℂ :=
  diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator i j)

private def colorOccupation (i j : Fin 3) : Matrix TabiaSymmetricInput TabiaSymmetricInput ℂ :=
  tabiaOccupationGenerator (ι := Fin 12) i j

private def outputGenerator (i j : Fin 3) : Matrix TabiaOutputColors TabiaOutputColors ℂ :=
  (tabiaColorGenerator i j ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) +
  ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ tabiaColorGenerator i j)

private def inputWordGenerator (i j : Fin 3) : Matrix coreWordInput coreWordInput ℂ :=
  ((1 : Matrix TabiaInputWord TabiaInputWord ℂ) ⊗ₖ colorWord i j) -
  (colorWord j i ⊗ₖ (1 : Matrix TabiaInputWord TabiaInputWord ℂ))

private def inputOccupationGenerator (i j : Fin 3) :
    Matrix coreOccupationInput coreOccupationInput ℂ :=
  ((1 : Matrix TabiaSymmetricInput TabiaSymmetricInput ℂ) ⊗ₖ colorOccupation i j) -
  (colorOccupation j i ⊗ₖ (1 : Matrix TabiaSymmetricInput TabiaSymmetricInput ℂ))

/-- The physical generator on the two word inputs and two output colors. -/
def tabiaPhysicalWordGenerator (i j : Fin 3) : Matrix TabiaPhysicalWord TabiaPhysicalWord ℂ :=
  (inputWordGenerator i j ⊗ₖ (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ)) +
    ((1 : Matrix coreWordInput coreWordInput ℂ) ⊗ₖ outputGenerator i j)

/-- The signed generator on the unnormalized core occupation labels. -/
def tabiaCoreOccupationGenerator (i j : Fin 3) : Matrix TabiaCoreBasis TabiaCoreBasis ℂ :=
  (inputOccupationGenerator i j ⊗ₖ (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ)) +
    ((1 : Matrix coreOccupationInput coreOccupationInput ℂ) ⊗ₖ outputGenerator i j)

private theorem product_occupation_columns {x y a b : Type*}
    [DecidableEq a] [DecidableEq b] (f : x → a) (g : y → b) :
    occupationColumns (fun r : x × y => (f r.1,g r.2)) =
      (occupationColumns f) ⊗ₖ (occupationColumns g) := by
  apply Matrix.ext
  intro r s
  rcases s with ⟨s₁,s₂⟩
  simp only [occupationColumns,Matrix.kronecker_apply,Matrix.of_apply,Prod.mk.injEq,Prod.fst,Prod.snd]
  by_cases h₁ : f r.1=s₁ <;> by_cases h₂ : g r.2=s₂ <;> simp [h₁,h₂]

private theorem identity_occupation_columns {a : Type*} [DecidableEq a] :
    occupationColumns (id : a → a) = (1 : Matrix a a ℂ) := by
  apply Matrix.ext
  intro r t
  simp only [occupationColumns,Matrix.one_apply,Matrix.of_apply,id_eq]

private theorem physical_columns_product :
    occupationColumns tabiaPhysicalGrade =
      ((occupationColumns (diagramHistogram (ι := Fin 12) (χ := Fin 3))) ⊗ₖ
        (occupationColumns (diagramHistogram (ι := Fin 12) (χ := Fin 3)))) ⊗ₖ
        (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ) := by
  have h := product_occupation_columns
    (fun p : coreWordInput => (diagramHistogram p.1,diagramHistogram p.2))
    (id : TabiaOutputColors → TabiaOutputColors)
  rw [product_occupation_columns (diagramHistogram (ι := Fin 12) (χ := Fin 3))
    (diagramHistogram (ι := Fin 12) (χ := Fin 3)),identity_occupation_columns] at h
  exact h

/-- The occupation action is intertwined with the physical action
by the actual two-input occupation columns. -/
theorem tabia_core_generator_intertwines (i j : Fin 3) :
    tabiaPhysicalWordGenerator i j * occupationColumns tabiaPhysicalGrade =
      occupationColumns tabiaPhysicalGrade * tabiaCoreOccupationGenerator i j := by
  let C : Matrix TabiaInputWord TabiaSymmetricInput ℂ := occupationColumns diagramHistogram
  have hL : colorWord j i*C=C*colorOccupation j i := tabia_occupation_generator_intertwines j i
  have hR : colorWord i j*C=C*colorOccupation i j := tabia_occupation_generator_intertwines i j
  have hInput : inputWordGenerator i j*(C ⊗ₖ C)=(C ⊗ₖ C)*inputOccupationGenerator i j := by
    unfold inputWordGenerator inputOccupationGenerator
    rw [Matrix.sub_mul,Matrix.mul_sub,
      tensor_right_intertwines (colorWord i j) (colorOccupation i j) C C hR,
      tensor_left_intertwines (colorWord j i) (colorOccupation j i) C C hL]
  rw [physical_columns_product]
  change tabiaPhysicalWordGenerator i j*((C ⊗ₖ C) ⊗ₖ (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ)) =
    ((C ⊗ₖ C) ⊗ₖ (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ))*tabiaCoreOccupationGenerator i j
  unfold tabiaPhysicalWordGenerator tabiaCoreOccupationGenerator
  rw [Matrix.add_mul,Matrix.mul_add,
    tensor_left_intertwines _ _ _ _ hInput,
    tensor_right_intertwines (outputGenerator i j) (outputGenerator i j) (C ⊗ₖ C) 1
      (by simp only [Matrix.mul_one,Matrix.one_mul])]

theorem tabia_word_generator_transpose (i j : Fin 3) : (colorWord i j)ᵀ = colorWord j i := by
  classical
  apply Matrix.ext
  intro x y
  simp only [Matrix.transpose_apply, colorWord, diagramOneBodySum, Matrix.of_apply,
    tabiaColorGenerator]
  apply Finset.sum_congr rfl
  intro k _
  have h : (∀ l : Fin 12, l≠k → y l=x l) ↔ (∀ l : Fin 12, l≠k → x l=y l) := by
    constructor <;> intro he l hl <;> exact (he l hl).symm
  simp only [h, and_comm]
  split_ifs <;> rfl

private theorem color_generator_adjoint (i j : Fin 3) :
    (tabiaColorGenerator i j)ᴴ = tabiaColorGenerator j i := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.conjTranspose_apply, tabiaColorGenerator, Matrix.of_apply, and_comm]
  split_ifs <;> simp only [star_one, star_zero]

/-- The adjoint on the full physical word space interchanges the
source and target colors, including on the dual input. -/
theorem tabia_physical_word_generator_adjoint (i j : Fin 3) :
    (tabiaPhysicalWordGenerator i j)ᴴ = tabiaPhysicalWordGenerator j i := by
  simp only [tabiaPhysicalWordGenerator, inputWordGenerator, outputGenerator, colorWord,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, tabia_color_word_adjoint, color_generator_adjoint]

/-- The raw Bell input vector for each pair of output colors. -/
def tabiaRawBellAnchorColumns : Matrix TabiaPhysicalWord TabiaOutputColors ℂ :=
  tensorAnchorColumns (fun p : coreWordInput => if p.1 = p.2 then 1 else 0)

/-- The actual raw Bell anchor is fixed on the two input registers,
with the ordinary two-factor action on its output columns. -/
theorem tabia_physical_anchor_intertwines (i j : Fin 3) :
    tabiaPhysicalWordGenerator i j * tabiaRawBellAnchorColumns =
      tabiaRawBellAnchorColumns * tabiaOutputPairGenerator i j := by
  have hInput : inputWordGenerator i j *ᵥ
      (fun p : coreWordInput => if p.1 = p.2 then 1 else 0) = 0 := by
    unfold inputWordGenerator
    rw [← tabia_word_generator_transpose i j]
    exact diagram_bell_anchor_infinitesimal (colorWord i j)
  have hOutput : outputGenerator i j = tabiaOutputPairGenerator i j := by
    rw [tabia_output_pair_generator_eq_kronecker]
    rfl
  unfold tabiaPhysicalWordGenerator tabiaRawBellAnchorColumns
  rw [← hOutput]
  exact diagram_anchor_columns_intertwine (inputWordGenerator i j) (outputGenerator i j) _ hInput

theorem tabia_color_word_transpose (i j : Fin 3) :
    (diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator i j))ᵀ =
      diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator j i) :=
  tabia_word_generator_transpose i j

theorem tabia_physical_word_generator_formula (i j : Fin 3) :
    tabiaPhysicalWordGenerator i j =
      let W (a b : Fin 3) := diagramOneBodySum (ι := Fin 12) (tabiaColorGenerator a b)
      (((1 : Matrix TabiaInputWord TabiaInputWord ℂ) ⊗ₖ W i j) -
          (W j i ⊗ₖ (1 : Matrix TabiaInputWord TabiaInputWord ℂ))) ⊗ₖ
          (1 : Matrix TabiaOutputColors TabiaOutputColors ℂ) +
      (1 : Matrix (TabiaInputWord × TabiaInputWord) (TabiaInputWord × TabiaInputWord) ℂ) ⊗ₖ
        tabiaOutputPairGenerator i j := by
  rw [tabia_output_pair_generator_eq_kronecker]
  rfl

end WernerNPT.Tabia
