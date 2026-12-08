import WernerNPT.Rainbow

open BigOperators

namespace WernerNPT

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Every triple of code words has an even number of all-distinct coordinates. -/
def EvenRainbow (W : Set (ι → α)) : Prop :=
  ∀ ⦃a b c⦄, a ∈ W → b ∈ W → c ∈ W → (rainbowCopies a b c).card % 2 = 0

/-- The column signs obtained from an anchor separate every pairwise sign. -/
theorem even_rainbow_sign {W : Set (ι → α)} (hW : EvenRainbow W)
    {o a b : ι → α} (ho : o ∈ W) (ha : a ∈ W) (hb : b ∈ W) :
    (-1 : ℝ) ^ codeDistance a b =
      (-1 : ℝ) ^ codeDistance o a * (-1 : ℝ) ^ codeDistance o b := by
  have hp := (triangle_distance_parity o a b).trans (hW ho ha hb)
  have hmod : codeDistance a b % 2 =
      (codeDistance o a + codeDistance o b) % 2 := by omega
  have hreduce (n : ℕ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
    calc
      (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2 + 2 * (n / 2)) := by
        rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  rw [← pow_add, hreduce (codeDistance a b),
    hreduce (codeDistance o a + codeDistance o b), hmod]

/-- The one-copy kernel before removal of its signs. -/
def oneCopyCoefficient (t : ℝ) (x a y b : α) : ℝ :=
  (if x = y ∧ a = b then 1 else 0) - if x = a ∧ y = b then t else 0

/-- The only negative entries of the one-copy kernel couple unequal columns. -/
theorem one_copy_column_sign (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x a y b : α) :
    oneCopyCoefficient t x a y b =
      (if a = b then 1 else -1) * |oneCopyCoefficient t x a y b| := by
  by_cases hab : a = b
  · subst b
    by_cases hxy : x = y
    · subst y
      by_cases hxa : x = a
      · simp [oneCopyCoefficient, hxa, abs_of_nonneg (sub_nonneg.mpr ht')]
      · simp [oneCopyCoefficient, hxa]
    · have hnot : ¬ (x = a ∧ y = a) := fun h => hxy (h.1.trans h.2.symm)
      simp [oneCopyCoefficient, hxy, hnot]
  · by_cases hdiag : x = a ∧ y = b
    · simp [oneCopyCoefficient, hab, hdiag, abs_of_nonneg ht]
    · simp [oneCopyCoefficient, hab, hdiag]

/-- For every number of copies, signs in the kernel are a character of the
difference of its columns. -/
theorem tensor_copy_column_sign (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x a y b : ι → α) :
    (∏ i, oneCopyCoefficient t (x i) (a i) (y i) (b i)) =
      (-1 : ℝ) ^ codeDistance a b *
        ∏ i, |oneCopyCoefficient t (x i) (a i) (y i) (b i)| := by
  have h (i : ι) : (if a i = b i then (1 : ℝ) else -1) =
      (-1 : ℝ) ^ (if a i ≠ b i then (1 : ℕ) else 0) := by
    by_cases hi : a i = b i <;> simp [hi]
  calc
    _ = ∏ i, ((-1 : ℝ) ^ (if a i ≠ b i then (1 : ℕ) else 0) *
        |oneCopyCoefficient t (x i) (a i) (y i) (b i)|) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← h i]
      exact one_copy_column_sign t ht ht' (x i) (a i) (y i) (b i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, codeDistance, Finset.card_filter,
        Finset.prod_pow_eq_pow_sum]

/-- The one-copy phase average has coefficient one on equal signatures and
zero on all others. The remaining coefficients are diagonal. -/
theorem one_copy_absolute_split (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (x a y b : α) :
    |oneCopyCoefficient t x a y b| =
      (if (x = a ∧ y = b) ∨ (x = y ∧ a = b) then t else 0) +
        if x = y ∧ a = b then (if x = a then 1 - 2 * t else 1 - t) else 0 := by
  have ht₁ : 0 ≤ 1 - t := by linarith
  by_cases hkeep : x = y ∧ a = b
  · obtain ⟨rfl, rfl⟩ := hkeep
    by_cases hxa : x = a
    · simp [oneCopyCoefficient, hxa, abs_of_nonneg ht₁]
      ring
    · simp [oneCopyCoefficient, hxa]
  · by_cases hdiag : x = a ∧ y = b
    · obtain ⟨hx, hy⟩ := hdiag
      subst x
      subst y
      have hab : a ≠ b := fun he => hkeep ⟨he, he⟩
      simp [oneCopyCoefficient, hab, abs_of_nonneg ht]
    · simp [oneCopyCoefficient, hkeep, hdiag]

/-- A column sign change converts the tensor kernel to its absolute kernel. -/
theorem even_rainbow_tensor_twist {W : Set (ι → α)} (hW : EvenRainbow W)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) {o x a y b : ι → α}
    (ho : o ∈ W) (ha : a ∈ W) (hb : b ∈ W) :
    (∏ i, oneCopyCoefficient t (x i) (a i) (y i) (b i)) =
      (-1 : ℝ) ^ codeDistance o a * (-1 : ℝ) ^ codeDistance o b *
        ∏ i, |oneCopyCoefficient t (x i) (a i) (y i) (b i)| := by
  rw [tensor_copy_column_sign t ht ht', even_rainbow_sign hW ho ha hb]

/-- Left/right contraction on eliminated copies preserves two-column
factorizations on the remaining copies. -/
theorem contraction_preserves_two_columns {ρ σ ν : Type*}
    [Fintype ρ] [Fintype σ] [Fintype ν]
    (P : Matrix ν (ρ × ν) ℂ) (Q : Matrix ν (σ × ν) ℂ)
    (A : Matrix (ρ × ν) (Fin 2) ℂ) (B : Matrix (σ × ν) (Fin 2) ℂ) :
    P * (A * B.conjTranspose) * Q.conjTranspose =
      (P * A) * (Q * B).conjTranspose := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private def pairSignature (x a : α) : Option (α × α) :=
  if x = a then none else some (x, a)

private noncomputable def signatureWeight (s : ι → Option (α × α)) : ℝ :=
  ∏ i, if s i = none then 1 / 2 else 1

private theorem abs_half_local (x a y b : α) :
    |oneCopyCoefficient (1 / 2) x a y b| =
      if pairSignature x a = pairSignature y b then
        (if pairSignature x a = none then 1 / 2 else 1)
      else 0 := by
  by_cases hx : x = a
  · subst x
    by_cases hy : y = b
    · subst y
      by_cases hab : a = b <;> norm_num [oneCopyCoefficient, pairSignature, hab]
    · have hk : ¬ (a = y ∧ a = b) := fun h => hy (h.1.symm.trans h.2)
      simp [oneCopyCoefficient, pairSignature, hy, hk]
  · by_cases hy : y = b
    · subst y
      have hk : ¬ (x = b ∧ a = b) := fun h => hx (h.1.trans h.2.symm)
      simp [oneCopyCoefficient, pairSignature, hx, hk]
    · by_cases hk : x = y ∧ a = b <;>
        norm_num [oneCopyCoefficient, pairSignature, hx, hy, hk]

private theorem abs_half_tensor (x a y b : ι → α) :
    (∏ i, |oneCopyCoefficient (1 / 2) (x i) (a i) (y i) (b i)|) =
      if (fun i => pairSignature (x i) (a i)) = (fun i => pairSignature (y i) (b i))
      then signatureWeight (fun i => pairSignature (x i) (a i)) else 0 := by
  by_cases he : (fun i => pairSignature (x i) (a i)) = (fun i => pairSignature (y i) (b i))
  · rw [ite_eq_left he, signatureWeight]
    exact Finset.prod_congr rfl fun i _ => by
      rw [abs_half_local, ite_eq_left (congrFun he i)]
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [abs_half_local, ite_eq_right hi])

private theorem real_cross_mul (a b : ℂ) (p q : ℝ) :
    (starRingEnd ℂ ((p : ℂ) * a) * ((q : ℂ) * b)).re =
      (p * q) * (starRingEnd ℂ a * b).re := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A scalar kernel that couples only equal signatures is a sum of squares. -/
theorem signature_quadratic_nonneg {ε κ : Type*} [Fintype ε] [Fintype κ] [DecidableEq κ]
    (σ : ε → κ) (w : κ → ℝ) (hw : ∀ s, 0 ≤ w s) (z : ε → ℂ) :
    0 ≤ ∑ p, ∑ q, (if σ p = σ q then w (σ p) else 0) *
      (starRingEnd ℂ (z p) * z q).re := by
  let v (s : κ) (p : ε) := if σ p = s then z p else 0
  have hentry (p q : ε) :
      (if σ p = σ q then w (σ p) else 0) * (starRingEnd ℂ (z p) * z q).re =
        ∑ s, w s * (starRingEnd ℂ (v s p) * v s q).re := by
    rw [Finset.sum_eq_single (σ p)]
    · by_cases he : σ p = σ q
      · simp [v, he]
      · simp [v, he, Ne.symm he]
    · intro s _ hs
      simp [v, Ne.symm hs]
    · simp
  have hnorm (s : κ) :
      (∑ p, ∑ q, (starRingEnd ℂ (v s p) * v s q).re) =
        Complex.normSq (∑ p, v s p) := by
    have hn := congrArg Complex.re
      (Complex.normSq_eq_conj_mul_self (z := ∑ p, v s p))
    rw [Complex.ofReal_re] at hn
    rw [hn]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_comm
  simp_rw [hentry]
  conv_rhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun s _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [hnorm]
  exact mul_nonneg (hw s) (Complex.normSq_nonneg _)

/-- The expanded endpoint kernel is nonnegative at any rank on an
even-rainbow support, for any finite alphabet and number of copies. -/
theorem even_rainbow_expanded_endpoint {ε : Type*} [Fintype ε] [Fintype α]
    (x a : ε → ι → α) {W : Set (ι → α)} (hW : EvenRainbow W) {o : ι → α}
    (ho : o ∈ W) (ha : ∀ p, a p ∈ W) (z : ε → ℂ) :
    0 ≤ ∑ p, ∑ q, (∏ i, oneCopyCoefficient (1 / 2) (x p i) (a p i) (x q i) (a q i)) *
      (starRingEnd ℂ (z p) * z q).re := by
  classical
  let σ (p : ε) (i : ι) := pairSignature (x p i) (a p i)
  let η (p : ε) : ℝ := (-1 : ℝ) ^ codeDistance o (a p)
  let v (p : ε) : ℂ := (η p : ℂ) * z p
  have hterm (p q : ε) :
      (∏ i, oneCopyCoefficient (1 / 2) (x p i) (a p i) (x q i) (a q i)) *
        (starRingEnd ℂ (z p) * z q).re =
      (if σ p = σ q then signatureWeight (σ p) else 0) *
        (starRingEnd ℂ (v p) * v q).re := by
    rw [even_rainbow_tensor_twist hW _ (by norm_num) (by norm_num) ho (ha p) (ha q),
      abs_half_tensor]
    simp only [v, real_cross_mul]
    change η p * η q * _ * _ = _ * (η p * η q * _)
    ring
  simp_rw [hterm]
  exact signature_quadratic_nonneg σ signatureWeight
    (fun s => Finset.prod_nonneg fun i _ => by split <;> norm_num) v

/-- A two-pair nine-word subspace of the four-qutrit zero-sum space. -/
def pairedParityWord (p : Fin 3 × Fin 3) : QutritIndex :=
  ![p.1, -p.1, p.2, -p.2]

theorem pairedParity_even :
    ∀ p q r : Fin 3 × Fin 3,
      (rainbowCopies (pairedParityWord p) (pairedParityWord q) (pairedParityWord r)).card % 2 =
        0 := by
  decide +kernel

end WernerNPT
