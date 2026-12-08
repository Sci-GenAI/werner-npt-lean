import WernerNPT.WernerFixedQutritFiniteReserve
import Mathlib.Analysis.Complex.Basic

open scoped BigOperators

namespace WernerNPT

section PairTrace

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Coefficients of the first partial trace of an original dyad. -/
noncomputable def wernerDyadTraceFirst (x e : A → B → ℂ) (j k : B) : ℂ :=
  ∑ i, x i j * star (e i k)

/-- Coefficients of the second partial trace of an original dyad. -/
noncomputable def wernerDyadTraceSecond (x e : A → B → ℂ) (i k : A) : ℂ :=
  ∑ j, x i j * star (e k j)

/-- The first swap in the contraction order of the first partial trace. -/
noncomputable def wernerTwoCopySwapFirst (f x e y : A → B → ℂ) : ℂ :=
  ∑ j, ∑ k, ∑ i, ∑ a, star (f a k * x i j) * (e i k * y a j)

/-- The second swap in the contraction order of the second partial trace. -/
noncomputable def wernerTwoCopySwapSecond (f x e y : A → B → ℂ) : ℂ :=
  ∑ i, ∑ k, ∑ j, ∑ b, star (f k b * x i j) * (e k j * y i b)

/-- Polarizing the first partial trace crosses the two original dyads
through the actual first swap on the doubled copy space. -/
theorem werner_two_copy_first_swap_trace (x e y f : A → B → ℂ) :
    (∑ j, ∑ k, star (wernerDyadTraceFirst x e j k) *
      wernerDyadTraceFirst y f j k) = wernerTwoCopySwapFirst f x e y := by
  simp only [wernerDyadTraceFirst, wernerTwoCopySwapFirst, star_sum, star_mul,
    star_star, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Polarizing the second partial trace crosses the same original dyads
through the second swap. -/
theorem werner_two_copy_second_swap_trace (x e y f : A → B → ℂ) :
    (∑ i, ∑ k, star (wernerDyadTraceSecond x e i k) *
      wernerDyadTraceSecond y f i k) = wernerTwoCopySwapSecond f x e y := by
  simp only [wernerDyadTraceSecond, wernerTwoCopySwapSecond, star_sum, star_mul,
    star_star, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem two_copy_norm_sq_add (z v : ℂ) :
    Complex.normSq (z+v) = Complex.normSq z+Complex.normSq v+2*(star z*v).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem two_copy_star_product_norm (z : ℂ) :
    (star z*z).re = Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The two partial traces of the same two-column factorization have
the exact diagonal and crossed swap weights. -/
theorem werner_two_copy_two_column_trace_sum (x e y f : A → B → ℂ) :
    (∑ j, ∑ k, Complex.normSq
      (wernerDyadTraceFirst x e j k+wernerDyadTraceFirst y f j k))+
    (∑ i, ∑ k, Complex.normSq
      (wernerDyadTraceSecond x e i k+wernerDyadTraceSecond y f i k)) =
      (wernerTwoCopySwapFirst e x e x+wernerTwoCopySwapSecond e x e x).re+
      (wernerTwoCopySwapFirst f y f y+wernerTwoCopySwapSecond f y f y).re+
      2*(wernerTwoCopySwapFirst f x e y+wernerTwoCopySwapSecond f x e y).re := by
  rw [← werner_two_copy_first_swap_trace x e x e, ← werner_two_copy_second_swap_trace x e x e,
    ← werner_two_copy_first_swap_trace y f y f, ← werner_two_copy_second_swap_trace y f y f,
    ← werner_two_copy_first_swap_trace x e y f, ← werner_two_copy_second_swap_trace x e y f]
  simp only [two_copy_norm_sq_add, Complex.add_re, Complex.re_sum, two_copy_star_product_norm,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A two-square symmetric tensor has a nonnegative swap sum once
the Hilbert--Schmidt bound on its crossed entry is inserted. -/
theorem werner_two_copy_symmetric_swap_bound
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b) :
    0 ≤ a+b+2*c := by
  have h : (-2*c)^2 ≤ (a+b)^2 := by nlinarith only [hc,sq_nonneg (a-b)]
  have hsum : 0 ≤ a+b := add_nonneg ha hb
  have habs := (sq_le_sq₀ (abs_nonneg (-2*c)) hsum).mp
    (by rwa [sq_abs])
  linarith only [le_abs_self (-2*c),habs]

private theorem two_copy_entry_product_bounds (z v : ℂ) :
    -(Complex.normSq z+Complex.normSq v) ≤ 2*(z*v).re ∧
      2*(z*v).re ≤ Complex.normSq z+Complex.normSq v := by
  simp only [Complex.normSq_apply, Complex.mul_re]
  constructor
  · nlinarith only [sq_nonneg (z.re+v.re),sq_nonneg (z.im-v.im)]
  · nlinarith only [sq_nonneg (z.re-v.re),sq_nonneg (z.im+v.im)]

/-- The real part of the trace of a matrix square is controlled by
its Frobenius square, without imposing any symmetry on the matrix. -/
theorem werner_two_copy_trace_square_bound (R : B → B → ℂ) :
    |(∑ i, ∑ j, R i j*R j i).re| ≤ ∑ i, ∑ j, Complex.normSq (R i j) := by
  have hdouble : (∑ i, ∑ j, (Complex.normSq (R i j)+Complex.normSq (R j i))) =
      2*(∑ i, ∑ j, Complex.normSq (R i j)) := by
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ i, ∑ j, Complex.normSq (R j i)) =
        ∑ i, ∑ j, Complex.normSq (R i j) := Finset.sum_comm
    rw [hswap]
    ring
  simp only [Complex.re_sum]
  rw [abs_le]
  constructor
  · have h :
        (∑ i, ∑ j, -(Complex.normSq (R i j)+Complex.normSq (R j i))) ≤
          ∑ i, ∑ j, 2*(R i j*R j i).re :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (two_copy_entry_product_bounds (R i j) (R j i)).1
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, hdouble] at h
    linarith only [h]
  · have h :
        (∑ i, ∑ j, 2*(R i j*R j i).re) ≤
          (∑ i, ∑ j, (Complex.normSq (R i j)+Complex.normSq (R j i))) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (two_copy_entry_product_bounds (R i j) (R j i)).2
    simp only [← Finset.mul_sum, hdouble] at h
    linarith only [h]

end PairTrace

/-- With orthonormal right columns the two physical dyads have
orthogonal Frobenius energies. -/
theorem werner_two_copy_orthonormal_column_frobenius
    {ι : Type*} [Fintype ι] (x y e f : ι → ℂ)
    (he : ∑ j, Complex.normSq (e j) = 1)
    (hf : ∑ j, Complex.normSq (f j) = 1)
    (hef : ∑ j, e j*star (f j) = 0) :
    (∑ i, ∑ j, Complex.normSq (x i*star (e j)+y i*star (f j))) =
      (∑ i, Complex.normSq (x i))+(∑ i, Complex.normSq (y i)) := by
  have hnorm (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
    simp
  have hcross (i : ι) :
      (∑ j, (star (x i*star (e j))*(y i*star (f j))).re) = 0 := by
    have h :
        (∑ j, star (x i*star (e j))*(y i*star (f j))) =
          (star (x i)*y i)*(∑ j, e j*star (f j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [star_mul, star_star]
      ring
    rw [← Complex.re_sum, h, hef, mul_zero]
    rfl
  simp only [two_copy_norm_sq_add, Complex.normSq_mul, hnorm, Finset.sum_add_distrib,
    ← Finset.mul_sum, he, hf, hcross, mul_one, mul_zero, add_zero]

/-- Exact full-trace term of the same two-column factorization. -/
theorem werner_two_copy_two_column_full_trace
    {ι : Type*} [Fintype ι] (x y e f : ι → ℂ) :
    Complex.normSq (∑ j, (x j*star (e j)+y j*star (f j))) =
      Complex.normSq (∑ j, x j*star (e j))+
        Complex.normSq (∑ j, y j*star (f j))+
        2*(star (∑ j, x j*star (e j))*(∑ j, y j*star (f j))).re := by
  rw [Finset.sum_add_distrib, two_copy_norm_sq_add]

/-- The projected two-column identity reduces to four swap forms and
one explicitly displayed symmetric overlap. The doubled-space norms
of the crossed terms agree with the exchanged diagonal terms. -/
theorem werner_two_copy_endpoint_projection_identity
    (n₁ n₂ su sv crossSwap a₁ a₂ d₁ d₂ crossFull : ℝ)
    (ar ai dr di : ℝ)
    (ha : a₁ = ar^2+ai^2) (hd : a₂ = dr^2+di^2)
    (hc : crossFull = ar*dr+ai*di) :
    n₁+n₂-(su+sv+2*crossSwap)/2+(a₁+a₂+2*crossFull)/4 =
      (n₁-su+a₁)/2+(n₂-sv+a₂)/2+
        (n₁+n₂+d₁+d₂)/2-crossSwap-
        ((d₁+d₂)/2+((dr-ar)^2+(di-ai)^2)/4) := by
  rw [ha,hd,hc]
  ring

/-- The qutrit exterior basis, indexed by the missing coordinate. -/
def wernerTritExteriorPair (m : Fin 3) : Fin 2 → Fin 3 :=
  ![![1,2],![0,2],![0,1]] m

private def wernerTritExteriorEntry (m i j : Fin 3) : ℝ :=
  if i = wernerTritExteriorPair m 0 ∧ j = wernerTritExteriorPair m 1 then 1
  else if i = wernerTritExteriorPair m 1 ∧ j = wernerTritExteriorPair m 0 then -1
  else 0

private def wernerTritMissing (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

/-- Doubled matrix in the diagonal exterior-coordinate basis. -/
def wernerTritDoubleSkewEntry (s : Fin 3 → ℝ) (p q : Fin 3 × Fin 3) : ℝ :=
  ∑ m, s m * wernerTritExteriorEntry m p.1 q.1 * wernerTritExteriorEntry m p.2 q.2

set_option maxHeartbeats 1400000 in
/-- In canonical exterior coordinates the doubled matrix has the
matched three-by-three block and three disjoint two-by-two swap blocks. -/
theorem werner_two_copy_trit_double_skew_blocks
    (s : Fin 3 → ℝ) (p q : Fin 3 × Fin 3) :
    wernerTritDoubleSkewEntry s p q =
      if p.1 = p.2 ∧ q.1 = q.2 then
        if p.1 = q.1 then 0 else s (wernerTritMissing p.1 q.1)
      else if q = p.swap then -s (wernerTritMissing p.1 p.2) else 0 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [wernerTritDoubleSkewEntry, wernerTritExteriorEntry, wernerTritExteriorPair,
      wernerTritMissing, Fin.sum_univ_succ, Prod.ext_iff]

set_option maxHeartbeats 1400000 in
/-- Half of the Frobenius square lies in the matched block of the
canonical doubled matrix. -/
theorem werner_two_copy_trit_double_skew_frobenius (s : Fin 3 → ℝ) :
    (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, (wernerTritDoubleSkewEntry s p q)^2) =
      2*(∑ i, ∑ j, (wernerTritDoubleSkewEntry s (i,i) (j,j))^2) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [wernerTritDoubleSkewEntry, wernerTritExteriorEntry, wernerTritExteriorPair,
    Fin.sum_univ_succ]
  ring

/-- Allocating rank-two diagonal weight to the six off-diagonal
directions cannot exceed the top two matched-block budgets. -/
theorem werner_two_copy_trit_spectral_allocation
    (b₁ b₂ b₃ c u₁ u₂ u₃ w : ℝ)
    (hb : b₂ ≤ b₁) (hb' : 0 ≤ b₂) (h₃ : b₃ ≤ b₂) (hc : c ≤ b₂)
    (hu₁ : u₁ ≤ 1) (hu₃ : 0 ≤ u₃) (hw : 0 ≤ w)
    (hu : u₁+u₂+u₃+w ≤ 2) :
    u₁*b₁+u₂*b₂+u₃*b₃+w*c ≤ b₁+b₂ := by
  have hx := mul_le_mul_of_nonneg_left h₃ hu₃
  have hy := mul_le_mul_of_nonneg_left hc hw
  have hsum := mul_le_mul_of_nonneg_right hu hb'
  have htop := mul_le_mul_of_nonneg_right hu₁ (sub_nonneg.mpr hb)
  linarith only [hx,hy,hsum,htop]

end WernerNPT
