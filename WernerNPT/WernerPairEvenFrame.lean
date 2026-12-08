import WernerNPT.WernerTemporalSplit
import Mathlib.Data.Rat.Cast.CharZero

open Matrix
open scoped BigOperators

namespace WernerNPT

abbrev WernerPairFramePhases := Fin 4 × Fin 4 × Fin 4
abbrev WernerPairFrameIndex := FixedWernerPair × FixedWernerPair
abbrev WernerPairEvenFrameLabel := Bool × Fin 6 × WernerPairFramePhases × WernerPairFramePhases

private def pairPhase (i : Fin 4) : ℂ := ![1, Complex.I, -1, -Complex.I] i

private def pairPhaseOn (z : WernerPairFramePhases) (i : Fin 3) : ℂ :=
  pairPhase (![z.1,z.2.1,z.2.2] i)

private def phasePair (z : WernerPairFramePhases) (p : FixedWernerPair) : ℂ :=
  pairPhaseOn z p.1 * star (pairPhaseOn z p.2)

private def phaseLocal (j : Fin 3) (z : Fin 4) (p q : FixedWernerPair) : ℂ :=
  (if p.1 = j then pairPhase z else 1) *
  (if p.2 = j then star (pairPhase z) else 1) *
  (if q.1 = j then star (pairPhase z) else 1) *
  (if q.2 = j then pairPhase z else 1)

private def frameSurvives (p q : FixedWernerPair) : Prop :=
  p = q ∨ (p.1 = p.2 ∧ q.1 = q.2)

private instance (p q : FixedWernerPair) : Decidable (frameSurvives p q) :=
  inferInstanceAs (Decidable (p = q ∨ (p.1 = p.2 ∧ q.1 = q.2)))

private theorem phase_factor (z : WernerPairFramePhases) (p q : FixedWernerPair) :
    phasePair z p * star (phasePair z q) =
      phaseLocal 0 z.1 p q * phaseLocal 1 z.2.1 p q * phaseLocal 2 z.2.2 p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [phasePair, phaseLocal, pairPhaseOn, Fin.isValue, star_mul] <;> ring_nf <;> simp

private theorem phase_sum (p q : FixedWernerPair) :
    (∑ z : WernerPairFramePhases, phasePair z p * star (phasePair z q)) =
      if frameSurvives p q then 64 else 0 := by
  simp_rw [phase_factor, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [phaseLocal, pairPhase, frameSurvives, Fin.sum_univ_four,
      Complex.star_def, Complex.conj_I, Complex.I_mul_I]

private def framePermutation (p : Fin 6) (i : Fin 3) : Fin 3 :=
  (![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]] :
    Fin 6 → Fin 3 → Fin 3) p i

private def frameReal (h : Bool) (k i : Fin 3) : ℚ :=
  (if k = i then 1 else 0) - if h then 2/3 else 0

private def frameMix (h : Bool) : ℚ := if h then 27/32 else 5/32

private def frameCross (h : Bool) (s : Fin 6) (p : WernerPairFrameIndex) : ℚ :=
  frameReal h p.2.1 (framePermutation s p.1.1) *
  frameReal h p.2.2 (framePermutation s p.1.2)

/-- Entries of the normalized qutrit Bell projector. -/
def wernerPairBellEntry (p q : FixedWernerPair) : ℚ :=
  if p.1 = p.2 ∧ q.1 = q.2 then 1/3 else 0

/-- Entries of the complementary qutrit projector. -/
def wernerPairComplementEntry (p q : FixedWernerPair) : ℚ :=
  (if p = q then 1 else 0) - wernerPairBellEntry p q

/-- The even two-site kernel with weight eight on the double Bell line. -/
def wernerPairEvenKernel (p q : WernerPairFrameIndex) : ℚ :=
  wernerPairComplementEntry p.1 q.1 * wernerPairComplementEntry p.2 q.2 +
    8 * wernerPairBellEntry p.1 q.1 * wernerPairBellEntry p.2 q.2

private def frameReadout (p q : WernerPairFrameIndex) : ℚ :=
  if frameSurvives p.1 q.1 ∧ frameSurvives p.2 q.2 then
    (8/6) * ∑ h : Bool, ∑ s : Fin 6, frameMix h * frameCross h s p * frameCross h s q
  else 0

/-- Exact rational entry check after the independent phase averages. -/
private theorem frame_readout : ∀ p q, frameReadout p q = wernerPairEvenKernel p q := by
  decide +kernel

/-- The first factor of a physical product branch, with the two
temporal qutrit labels on the same party. -/
def wernerPairEvenLeft (z : WernerPairEvenFrameLabel) (i k : Fin 3) : ℂ :=
  pairPhaseOn z.2.2.1 k *
    (frameReal z.1 k (framePermutation z.2.1 i) : ℂ) *
    pairPhaseOn z.2.2.2 i

/-- The other party uses the conjugated branch. -/
def wernerPairEvenRight (z : WernerPairEvenFrameLabel) (j l : Fin 3) : ℂ :=
  star (wernerPairEvenLeft z j l)

def wernerPairEvenWeight (z : WernerPairEvenFrameLabel) : ℚ :=
  (8/(6*64*64)) * frameMix z.1

theorem werner_pair_even_weight_nonneg (z : WernerPairEvenFrameLabel) :
    0 ≤ wernerPairEvenWeight z := by
  cases h : z.1 <;> norm_num [wernerPairEvenWeight, frameMix, h]

private def evenFrameVector (z : WernerPairEvenFrameLabel) (p : WernerPairFrameIndex) : ℂ :=
  wernerPairEvenLeft z p.1.1 p.2.1 * wernerPairEvenRight z p.1.2 p.2.2

private theorem star_rat_real (x : ℚ) : star (x : ℂ) = (x : ℂ) := by
  exact map_ratCast (starRingEnd ℂ) x

private theorem frame_vector_factor (h : Bool) (s : Fin 6)
    (x y : WernerPairFramePhases) (p : WernerPairFrameIndex) :
    evenFrameVector (h,s,x,y) p =
      phasePair y p.1 * phasePair x p.2 * (frameCross h s p : ℂ) := by
  simp only [evenFrameVector, wernerPairEvenLeft, wernerPairEvenRight, frameCross, phasePair,
    Rat.cast_mul, star_mul, star_rat_real]
  ring

private theorem frame_phase_contract (h : Bool) (s : Fin 6) (p q : WernerPairFrameIndex) :
    (∑ x : WernerPairFramePhases, ∑ y : WernerPairFramePhases,
      evenFrameVector (h,s,x,y) p * star (evenFrameVector (h,s,x,y) q)) =
    (if frameSurvives p.1 q.1 then 64 else 0) *
      (if frameSurvives p.2 q.2 then 64 else 0) *
      (frameCross h s p : ℂ) * (frameCross h s q : ℂ) := by
  calc
    _ = ∑ x : WernerPairFramePhases, ∑ y : WernerPairFramePhases,
        (phasePair y p.1 * star (phasePair y q.1)) *
        (phasePair x p.2 * star (phasePair x q.2)) *
        (frameCross h s p : ℂ) * (frameCross h s q : ℂ) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [frame_vector_factor, star_mul, star_rat_real]
      ring
    _ = _ := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, phase_sum]

private theorem frame_weighted_sum (p q : WernerPairFrameIndex) :
    (∑ z : WernerPairEvenFrameLabel, (wernerPairEvenWeight z : ℂ) *
      (evenFrameVector z p * star (evenFrameVector z q))) =
    (wernerPairEvenKernel p q : ℂ) := by
  rw [← frame_readout p q]
  let f (z : WernerPairEvenFrameLabel) := (wernerPairEvenWeight z : ℂ) *
    (evenFrameVector z p * star (evenFrameVector z q))
  change (∑ z, f z) = _
  calc
    _ = ∑ h : Bool, ∑ s : Fin 6, ∑ x : WernerPairFramePhases, ∑ y : WernerPairFramePhases,
        f (h,s,x,y) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact Fintype.sum_prod_type _
    _ = ∑ h : Bool, ∑ s : Fin 6, (((8/(6*64*64))*frameMix h : ℚ) : ℂ) *
        ((if frameSurvives p.1 q.1 then 64 else 0) *
          (if frameSurvives p.2 q.2 then 64 else 0) *
          (frameCross h s p : ℂ) * (frameCross h s q : ℂ)) := by
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [f,wernerPairEvenWeight, ← Finset.mul_sum, frame_phase_contract]
    _ = _ := by
      by_cases hp : frameSurvives p.1 q.1 <;> by_cases hq : frameSurvives p.2 q.2
      · simp only [hp,hq,frameReadout,and_self,ite_true,Rat.cast_mul,Rat.cast_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ => ?_
        norm_num
        ring
      all_goals simp [hp,hq,frameReadout]

/-- A finite product resolution of the even pair effect Q ⊗ Q + 8 P ⊗ P.
The entries are in site order while each factor of a branch is indexed
by the two labels of one physical party. -/
theorem werner_pair_even_product_resolution (p q : WernerPairFrameIndex) :
    (wernerPairEvenKernel p q : ℂ) =
      ∑ z : WernerPairEvenFrameLabel, (wernerPairEvenWeight z : ℂ) *
        ((wernerPairEvenLeft z p.1.1 p.2.1 * wernerPairEvenRight z p.1.2 p.2.2) *
        star (wernerPairEvenLeft z q.1.1 q.2.1 * wernerPairEvenRight z q.1.2 q.2.2)) :=
  (frame_weighted_sum p q).symm

/-- The sharp two-copy endpoint and the grouped overlap give the
odd-to-even charge on a physical pair at a weakened parameter. -/
theorem werner_even_pair_odd_charge (g p0 p1 p2 : ℝ)
    (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hEndpoint : p1 ≤ 2*p0+p2/2) (hGroup : 7*p2 ≤ 2*(p0+p1)) :
    g*p1 ≤ (5*g/(2*(1+g^2)))*(p0+g^2*p2) := by
  have hpositive : 0 < 2*(1+g^2) := by positivity
  have hdiff : 0 ≤ 1-4*g^2 := by
    nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg')]
  have hs := mul_le_mul_of_nonneg_left hEndpoint hpositive.le
  have hp₂ : p2 ≤ p0 := by linarith only [hEndpoint,hGroup]
  have ht := mul_nonneg hdiff (sub_nonneg.mpr hp₂)
  have hp : p1*2*(1+g^2) ≤ 5*(p0+g^2*p2) := by
    nlinarith only [hs,ht]
  have h := mul_le_mul_of_nonneg_left hp hg
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hpositive).2
  nlinarith only [h]

/-- A common even product ensemble transports the shifted relative
lower bound across a correlated pair. -/
theorem werner_even_pair_shifted_descent (r R U S E T : ℝ)
    (hr : -1 ≤ r) (hR : 0 < R)
    (hAbs : U ≤ R*E) (hBranch : (1+r)*E ≤ T) (hSign : T ≤ S+U) :
    ((1+r)/R-1)*U ≤ S := by
  have hquot : 0 ≤ (1+r)/R := div_nonneg (by linarith only [hr]) hR.le
  have h := mul_le_mul_of_nonneg_left hAbs hquot
  have he : ((1+r)/R)*(R*E) = (1+r)*E := by
    rw [← mul_assoc, div_mul_cancel₀ _ hR.ne']
  rw [he] at h
  nlinarith only [h,hBranch,hSign]

/-- Averaging the signed and absolute pair kernels is a positive
combination of the all-traceless and correlated even effects. -/
theorem werner_pair_even_kernel_interpolation (g q₁ q₂ p₁ p₂ : ℝ) :
    ((q₁-g*p₁)*(q₂-g*p₂)+(q₁+g*p₁)*(q₂+g*p₂))/2 =
      (1-g^2/8)*(q₁*q₂)+(g^2/8)*(q₁*q₂+8*p₁*p₂) := by
  ring

/-- Product contraction of the two removed registers, with any
remaining coordinate spaces for the two physical parties. -/
def wernerGroupedProductContraction {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : ι → ℂ) (g : κ → ℂ) (C : Matrix (ι × α) (κ × β) ℂ) : Matrix α β ℂ :=
  (Matrix.of fun a p => if a = p.2 then star (f p.1) else 0) * C *
    (Matrix.of fun b (p : κ × β) => if b = p.2 then g p.1 else 0)ᴴ

/-- Entrywise contraction against the complex conjugates of the
two local frame vectors. -/
theorem werner_grouped_product_contraction_entry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : ι → ℂ) (g : κ → ℂ) (C : Matrix (ι × α) (κ × β) ℂ) (a : α) (b : β) :
    wernerGroupedProductContraction f g C a b =
      ∑ i, ∑ j, star (f i) * star (g j) * C (i,a) (j,b) := by
  simp only [wernerGroupedProductContraction, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star, star_zero,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every branch uses two linear local factors and preserves the original
two-column constraint, even with temporal entanglement inside a party. -/
theorem werner_grouped_product_contraction_rank_two {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : ι → ℂ) (g : κ → ℂ) (A : Matrix (ι × α) (Fin 2) ℂ)
    (B : Matrix (κ × β) (Fin 2) ℂ) :
    ∃ X : Matrix α (Fin 2) ℂ, ∃ Y : Matrix β (Fin 2) ℂ,
      wernerGroupedProductContraction f g (A*Bᴴ) = X*Yᴴ := by
  refine ⟨(Matrix.of fun a p => if a = p.2 then star (f p.1) else 0) * A,
    (Matrix.of fun b p => if b = p.2 then g p.1 else 0) * B, ?_⟩
  simp only [wernerGroupedProductContraction, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Labels for the union of the independent Q frame and the correlated
frame of the even pair. -/
abbrev WernerPairGammaFrameLabel :=
  (WernerQutritFrameLabel × WernerQutritFrameLabel) ⊕ WernerPairEvenFrameLabel

def wernerPairGammaLeft (z : WernerPairGammaFrameLabel) (i k : Fin 3) : ℂ :=
  match z with
  | .inl a => star (wernerQutritFrameLeft a.1 i * wernerQutritFrameLeft a.2 k)
  | .inr a => wernerPairEvenLeft a i k

def wernerPairGammaRight (z : WernerPairGammaFrameLabel) (j l : Fin 3) : ℂ :=
  match z with
  | .inl a => star (wernerQutritFrameRight a.1 j * wernerQutritFrameRight a.2 l)
  | .inr a => wernerPairEvenRight a j l

noncomputable def wernerPairGammaWeight (g : ℝ) (z : WernerPairGammaFrameLabel) : ℝ :=
  match z with
  | .inl a => ((1-g^2/8)/9)*(wernerQutritFrameWeight a.1*wernerQutritFrameWeight a.2)
  | .inr a => (g^2/8)*(wernerPairEvenWeight a : ℝ)

theorem werner_pair_gamma_weight_nonneg (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (z : WernerPairGammaFrameLabel) : 0 ≤ wernerPairGammaWeight g z := by
  cases z with
  | inl a =>
      simp only [wernerPairGammaWeight]
      have h : 0 ≤ 1-g^2/8 := by
        nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg')]
      exact mul_nonneg (div_nonneg h (by norm_num))
        (mul_nonneg (werner_qutrit_frame_weight_nonneg a.1)
          (werner_qutrit_frame_weight_nonneg a.2))
  | inr a =>
      simp only [wernerPairGammaWeight]
      exact mul_nonneg (by positivity) (by exact_mod_cast werner_pair_even_weight_nonneg a)

private noncomputable def complementBranch (k : WernerQutritFrameLabel) (p q : FixedWernerPair) : ℂ :=
  (wernerQutritFrameWeight k : ℂ) *
    (star (wernerQutritFrameLeft k p.1 * wernerQutritFrameRight k p.2) *
      (wernerQutritFrameLeft k q.1 * wernerQutritFrameRight k q.2))

private theorem complement_branch_sum (p q : FixedWernerPair) :
    (∑ k : WernerQutritFrameLabel, complementBranch k p q) =
      3*(wernerPairComplementEntry p q : ℂ) := by
  unfold complementBranch
  rw [← werner_qutrit_frame_entry]
  have hd : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
  have hReal : (wernerPairComplementEntry p q : ℝ) =
      oneCopyCoefficient (1/3) p.1 p.2 q.1 q.2 := by
    simp only [wernerPairComplementEntry,wernerPairBellEntry,oneCopyCoefficient,hd,
      Rat.cast_sub, apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_one, Rat.cast_zero,
      Rat.cast_div, Rat.cast_ofNat]
  rw [← hReal, Complex.ofReal_ratCast]

private def gammaFrameVector (z : WernerPairGammaFrameLabel)
    (p : WernerPairFrameIndex) : ℂ :=
  wernerPairGammaLeft z p.1.1 p.2.1 * wernerPairGammaRight z p.1.2 p.2.2

/-- Exact finite product resolution for the physical even kernel
Q ⊗ Q + g² P ⊗ P used by the two-site contraction. -/
theorem werner_pair_gamma_product_resolution (g : ℝ) (p q : WernerPairFrameIndex) :
    (wernerPairComplementEntry p.1 q.1 : ℂ)*(wernerPairComplementEntry p.2 q.2 : ℂ) +
      (g : ℂ)^2*(wernerPairBellEntry p.1 q.1 : ℂ)*(wernerPairBellEntry p.2 q.2 : ℂ) =
    ∑ z : WernerPairGammaFrameLabel, (wernerPairGammaWeight g z : ℂ) *
      ((wernerPairGammaLeft z p.1.1 p.2.1 * wernerPairGammaRight z p.1.2 p.2.2) *
        star (wernerPairGammaLeft z q.1.1 q.2.1 * wernerPairGammaRight z q.1.2 q.2.2)) := by
  change _ = ∑ z : WernerPairGammaFrameLabel, _ * (gammaFrameVector z p * star (gammaFrameVector z q))
  rw [Fintype.sum_sum_type]
  have hQ :
      (∑ a : WernerQutritFrameLabel × WernerQutritFrameLabel,
        (wernerPairGammaWeight g (.inl a) : ℂ) *
          (gammaFrameVector (.inl a) p * star (gammaFrameVector (.inl a) q))) =
        (((1-g^2/8)/9 : ℝ) : ℂ) *
          (∑ a, complementBranch a p.1 q.1) * (∑ b, complementBranch b p.2 q.2) := by
    have hprod :
        (∑ a, complementBranch a p.1 q.1)*(∑ b, complementBranch b p.2 q.2) =
          ∑ a, ∑ b, complementBranch a p.1 q.1 * complementBranch b p.2 q.2 := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [mul_assoc,hprod]
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [wernerPairGammaWeight, gammaFrameVector, wernerPairGammaLeft,
      wernerPairGammaRight, complementBranch, star_mul, star_star, Complex.ofReal_mul]
    ring
  have hE :
      (∑ a : WernerPairEvenFrameLabel, (wernerPairGammaWeight g (.inr a) : ℂ) *
        (gammaFrameVector (.inr a) p * star (gammaFrameVector (.inr a) q))) =
        (((g^2/8 : ℝ)) : ℂ)*(wernerPairEvenKernel p q : ℂ) := by
    rw [werner_pair_even_product_resolution, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [wernerPairGammaWeight, gammaFrameVector, wernerPairGammaLeft,
      wernerPairGammaRight, Complex.ofReal_mul, Complex.ofReal_ratCast, mul_assoc]
  rw [hQ,hE,complement_branch_sum,complement_branch_sum]
  simp only [wernerPairEvenKernel, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

end WernerNPT
