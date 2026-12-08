import WernerNPT.FaisalRankOneEffects

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

private theorem faisal_tensor_pairing {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (x y : κ → ι → ℂ) :
    faisalPairing (faisalTensor M (Finset.univ : Finset κ))
        (fun a => ∏ i, x i (a i)) (fun a => ∏ i, y i (a i)) =
      ∏ i, faisalPairing M (x i) (y i) := by
  calc
    _ = ∑ r : κ → ι, ∑ s : κ → ι, ∏ i, star (y i (r i)) * (M (r i) (s i) * x i (s i)) := by
      simp only [faisalPairing, Matrix.mulVec, dotProduct, Pi.star_apply, faisalTensor,
        Matrix.of_apply, star_prod, Finset.mul_sum, ← Finset.prod_mul_distrib]
    _ = ∑ r : κ → ι, ∏ i, ∑ s : ι, star (y i (r i)) * (M (r i) s * x i s) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (Fintype.prod_sum (fun i s => star (y i (r i)) * (M (r i) s * x i s))).symm
    _ = ∏ i, ∑ r : ι, ∑ s : ι, star (y i r) * (M r s * x i s) :=
      (Fintype.prod_sum (fun i r => ∑ s : ι, star (y i r) * (M r s * x i s))).symm
    _ = _ := by simp only [faisalPairing, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]

/-- Repeat an arbitrary word vector in independent blocks.
Each block can have unrestricted entanglement within its own word. -/
noncomputable def faisalRepeatVector {ι κ ν : Type*} [Fintype ν]
    (x : (κ → ι) → ℂ) (w : (ν × κ) → ι) : ℂ :=
  ∏ k, x (fun i => w (k,i))

/-- The matrix element on repeated block vectors is the exact power
of the unrepeated matrix element. -/
theorem faisal_repeat_pairing {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (M : Matrix ι ι ℂ) (x y : (κ → ι) → ℂ) :
    faisalPairing (faisalTensor M (Finset.univ : Finset (ν × κ)))
        (faisalRepeatVector (ν := ν) x) (faisalRepeatVector (ν := ν) y) =
      (faisalPairing (faisalTensor M (Finset.univ : Finset κ)) x y)^Fintype.card ν := by
  let e : (ν → κ → ι) ≃ ((ν × κ) → ι) :=
    { toFun := fun z p => z p.1 p.2
      invFun := fun w k i => w (k,i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmat : (faisalTensor M (Finset.univ : Finset (ν × κ))).submatrix e e =
      faisalTensor (faisalTensor M (Finset.univ : Finset κ)) (Finset.univ : Finset ν) := by
    ext r s
    simp [e, faisalTensor, Fintype.prod_prod_type]
  rw [← faisal_pairing_reindex _ (faisalRepeatVector x) (faisalRepeatVector y) e, hmat]
  change faisalPairing (faisalTensor (faisalTensor M (Finset.univ : Finset κ)) Finset.univ)
      (fun a : ν → κ → ι => ∏ i, x (a i)) (fun a => ∏ i, y (a i)) = _
  rw [faisal_tensor_pairing]
  simp

/-- Rescaling the two test vectors by independent real factors rescales
their matrix element by the product of those factors. -/
theorem faisal_pairing_real_scale {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (x y : ι → ℂ) (s t : ℝ) :
    faisalPairing M (s • x) (t • y) = ((s*t : ℝ) : ℂ) * faisalPairing M x y := by
  simp only [faisalPairing, Matrix.mulVec, dotProduct, Pi.star_apply, Pi.smul_apply,
    Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end WernerNPT
