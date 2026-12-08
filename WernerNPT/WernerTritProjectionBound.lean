import WernerNPT.WernerTwoCopyProjection
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Block

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT

section ProjectionTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive contraction with trace at most two can use at most
the two largest spectral slots in a unitary basis. -/
theorem werner_two_copy_rank_two_trace_in_unitary_basis
    (Q U : Matrix ι ι ℂ) (eigen : ι → ℝ) (i₀ i₁ : ι)
    (hQ : Q.PosSemidef) (hIQ : (1-Q).PosSemidef) (htr : Q.trace.re ≤ 2)
    (hU : Uᴴ*U = 1) (hU' : U*Uᴴ = 1)
    (h₀ : eigen i₁ ≤ eigen i₀) (h₁ : 0 ≤ eigen i₁)
    (hrest : ∀ i, i ≠ i₀ → eigen i ≤ eigen i₁) :
    (Q*(U*Matrix.diagonal (fun i => (eigen i : ℂ))*Uᴴ)).trace.re ≤
      eigen i₀+eigen i₁ := by
  let R := Uᴴ*Q*U
  let w (i : ι) := (R i i).re
  have hR : R.PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hIR : (1-R).PosSemidef := by
    convert hIQ.conjTranspose_mul_mul_same U using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU, R]
  have hw (i : ι) : 0 ≤ w i :=
    (Complex.nonneg_iff.mp (hR.diag_nonneg (i := i))).1
  have hw' (i : ι) : w i ≤ 1 := by
    have hh := (Complex.nonneg_iff.mp (hIR.diag_nonneg (i := i))).1
    simpa [Matrix.sub_apply, Matrix.one_apply, Complex.sub_re, w] using hh
  have hRt : R.trace = Q.trace := by
    dsimp only [R]
    rw [Matrix.trace_mul_comm (Uᴴ*Q) U, ← Matrix.mul_assoc, hU', one_mul]
  have hsum : (∑ i, w i) ≤ 2 := by
    have he : (∑ i, w i) = R.trace.re := by
      simp [Matrix.trace, Matrix.diag, Complex.re_sum, w]
    rw [he,hRt]
    exact htr
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (eigen i : ℂ))
  change (Q*(U*D*Uᴴ)).trace.re ≤ eigen i₀+eigen i₁
  have hTrace : (Q*(U*D*Uᴴ)).trace = (R*D).trace := by
    calc
      _ = (((Q*U)*D)*Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ*((Q*U)*D)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [R, Matrix.mul_assoc]
  have hdiag : (R*D).trace.re = ∑ i, w i*eigen i := by
    simp [D, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re,w]
  have hbound (i : ι) :
      w i*eigen i ≤ w i*eigen i₁+(if i = i₀ then eigen i₀-eigen i₁ else 0)*w i := by
    by_cases hi : i = i₀
    · subst i
      rw [ite_eq_left rfl]
      apply le_of_eq
      ring
    · simpa only [ite_eq_right hi, zero_mul, add_zero] using
        mul_le_mul_of_nonneg_left (hrest i hi) (hw i)
  rw [hTrace,hdiag]
  calc
    _ ≤ ∑ i, (w i*eigen i₁+(if i = i₀ then eigen i₀-eigen i₁ else 0)*w i) :=
      Finset.sum_le_sum fun i _ => hbound i
    _ = (∑ i, w i)*eigen i₁+(eigen i₀-eigen i₁)*w i₀ := by
      classical
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ ≤ 2*eigen i₁+(eigen i₀-eigen i₁)*1 :=
      add_le_add (mul_le_mul_of_nonneg_right hsum h₁)
        (mul_le_mul_of_nonneg_left (hw' i₀) (sub_nonneg.mpr h₀))
    _ = _ := by ring

private theorem trit_star_mul_re (x : ℂ) :
    (star x*x).re = Complex.normSq x := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- A Rayleigh value is an actual weighted sum in the diagonal basis,
with the same total vector norm. -/
theorem werner_two_copy_unitary_rayleigh_weights (U : Matrix ι ι ℂ) (eigen : ι → ℝ)
    (hU : U*Uᴴ = 1) (v : ι → ℂ) :
    let w := Uᴴ*ᵥ v
    (∑ i, Complex.normSq (w i)) = (∑ i, Complex.normSq (v i)) ∧
      (star v ⬝ᵥ ((U*Matrix.diagonal (fun i => (eigen i : ℂ))*Uᴴ)*ᵥ v)).re =
        ∑ i, eigen i*Complex.normSq (w i) := by
  dsimp only
  let w := Uᴴ*ᵥ v
  have hnorm (x : ι → ℂ) :
      (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, trit_star_mul_re]
  have hpres : star w ⬝ᵥ w = star v ⬝ᵥ v := by
    dsimp only [w]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  constructor
  · rw [← hnorm w, ← hnorm v, hpres]
  · let D := Matrix.diagonal (fun i => (eigen i : ℂ))
    have he : star v ⬝ᵥ ((U*D*Uᴴ)*ᵥ v) = star w ⬝ᵥ (D*ᵥ w) := by
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change (star v ⬝ᵥ ((U*D*Uᴴ)*ᵥ v)).re = ∑ i, eigen i*Complex.normSq (w i)
    rw [he]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, D, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    rw [show star (w i)*((eigen i : ℂ)*w i) = (eigen i : ℂ)*(star (w i)*w i) by ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (fun a => eigen i*a) (by simpa only [Complex.mul_re] using trit_star_mul_re (w i))

omit [DecidableEq ι] in
/-- A weighted Rayleigh lower bound with positive total weight
requires a spectral slot at least as large as the tested level. -/
theorem werner_two_copy_rayleigh_upper_slot
    (w eigen : ι → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i)
    (h : c*(∑ i, w i) ≤ ∑ i, eigen i*w i) :
    ∃ i, c ≤ eigen i := by
  classical
  by_contra! hlt
  have hp : ∃ i, 0 < w i := by
    by_contra! hzero
    exact (not_le_of_gt hpos) (Finset.sum_nonpos fun i _ => hzero i)
  obtain ⟨i,hi⟩ := hp
  have hsum : (∑ j, eigen j*w j) < ∑ j, c*w j := by
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_mul_of_nonneg_right (hlt j).le (hw j)
    · exact ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_right (hlt i) hi⟩
  rw [← Finset.mul_sum] at hsum
  exact (not_le_of_gt hsum) h

end ProjectionTrace

/-- Exact matched block of the canonical qutrit doubled matrix. -/
def wernerTritMatchedSpectralMatrix (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,(s 2 : ℂ),(s 1 : ℂ);(s 2 : ℂ),0,(s 0 : ℂ);(s 1 : ℂ),(s 0 : ℂ),0]

theorem werner_two_copy_trit_matched_matrix_hermitian (s : Fin 3 → ℝ) :
    (wernerTritMatchedSpectralMatrix s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wernerTritMatchedSpectralMatrix]

private def tritTwoCoordinate (i j : Fin 3) (d : ℝ) (k : Fin 3) : ℂ :=
  if k = i then 1 else if k = j then (d : ℂ) else 0

private def tritComplementaryIndex (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

/-- The two signed Rayleigh witnesses on the largest off-diagonal pair
force a positive and a negative spectral slot of the matched block. -/
theorem werner_two_copy_trit_principal_rayleigh (s : Fin 3 → ℝ) (i j : Fin 3)
    (hij : i ≠ j) (d : ℝ) (hd : d = 1 ∨ d = -1) :
    let v := tritTwoCoordinate i j d
    (∑ k, Complex.normSq (v k)) = 2 ∧
      (star v ⬝ᵥ (wernerTritMatchedSpectralMatrix s *ᵥ v)).re =
        2*d*s (tritComplementaryIndex i j) := by
  rcases hd with rfl | rfl
  all_goals
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | norm_num [tritTwoCoordinate, tritComplementaryIndex, wernerTritMatchedSpectralMatrix,
          Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_succ, Complex.normSq_apply,
          Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re]; ring

/-- A chosen nonzero off-diagonal weight forces two distinct
matched eigenvalues whose magnitudes are both at least that weight. -/
theorem werner_two_copy_trit_matched_opposite_slots (s : Fin 3 → ℝ) (i j : Fin 3)
    (hij : i ≠ j) (hs : 0 < s (tritComplementaryIndex i j)) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℂ) (eigen : Fin 3 → ℝ) (a b : Fin 3),
      Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧
      wernerTritMatchedSpectralMatrix s =
        U*Matrix.diagonal (fun k => (eigen k : ℂ))*Uᴴ ∧
      s (tritComplementaryIndex i j) ≤ eigen a ∧
      eigen b ≤ -s (tritComplementaryIndex i j) ∧ a ≠ b := by
  let B := wernerTritMatchedSpectralMatrix s
  have hB : B.IsHermitian := werner_two_copy_trit_matched_matrix_hermitian s
  let U : Matrix (Fin 3) (Fin 3) ℂ := hB.eigenvectorUnitary
  let eigen := hB.eigenvalues
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun k => (eigen k : ℂ))
  have hU : Uᴴ*U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hU' : U*Uᴴ = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hDiag : Uᴴ*B*U = D := by
    change Uᴴ*B*U = Matrix.diagonal (Complex.ofReal ∘ hB.eigenvalues)
    simpa only [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hB.conjStarAlgAut_star_eigenvectorUnitary
  have hform : B = U*D*Uᴴ := by
    symm
    calc
      _ = U*(Uᴴ*B*U)*Uᴴ := by rw [hDiag]
      _ = (U*Uᴴ)*B*(U*Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hU',one_mul,mul_one]
  let m := s (tritComplementaryIndex i j)
  have hwitness (d : ℝ) (hd : d = 1 ∨ d = -1) :
      let w := Uᴴ*ᵥ tritTwoCoordinate i j d
      (∑ k, Complex.normSq (w k)) = 2 ∧
        (∑ k, eigen k*Complex.normSq (w k)) = 2*d*m := by
    let v := tritTwoCoordinate i j d
    have hr := werner_two_copy_trit_principal_rayleigh s i j hij d hd
    have hu := werner_two_copy_unitary_rayleigh_weights U eigen hU' v
    change (∑ k, Complex.normSq ((Uᴴ*ᵥ v) k)) = (∑ k, Complex.normSq (v k)) ∧
      (star v ⬝ᵥ ((U*D*Uᴴ)*ᵥ v)).re =
        ∑ k, eigen k*Complex.normSq ((Uᴴ*ᵥ v) k) at hu
    rw [← hform] at hu
    exact ⟨hu.1.trans hr.1,hu.2.symm.trans hr.2⟩
  let wp (k : Fin 3) := Complex.normSq ((Uᴴ*ᵥ tritTwoCoordinate i j 1) k)
  let wn (k : Fin 3) := Complex.normSq ((Uᴴ*ᵥ tritTwoCoordinate i j (-1)) k)
  have hp := hwitness 1 (Or.inl rfl)
  have hn := hwitness (-1) (Or.inr rfl)
  obtain ⟨a, ha⟩ := werner_two_copy_rayleigh_upper_slot wp eigen m
    (fun k => Complex.normSq_nonneg _) (by change 0 < ∑ k, wp k; rw [hp.1]; norm_num)
    (by change m*(∑ k, wp k) ≤ ∑ k, eigen k*wp k; rw [hp.1,hp.2]; ring_nf; rfl)
  obtain ⟨b, hb⟩ := werner_two_copy_rayleigh_upper_slot wn (fun k => -eigen k) m
    (fun k => Complex.normSq_nonneg _) (by change 0 < ∑ k, wn k; rw [hn.1]; norm_num)
    (by
      change m*(∑ k, wn k) ≤ ∑ k, (-eigen k)*wn k
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hn.1,hn.2]
      ring_nf
      rfl)
  refine ⟨U,eigen,a,b,hU,hU',hform,ha,by linarith only [hb],?_⟩
  intro hab
  rw [hab] at ha
  change 0 < m at hs
  linarith only [hs,ha,hb]

/-- Joining an extra diagonal block preserves the two-slot trace
bound if its entries lie below the second matched spectral slot. -/
theorem werner_two_copy_rank_two_block_trace
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (U : Matrix ι ι ℂ)
    (eigen : ι → ℝ) (off : κ → ℝ) (i₀ i₁ : ι)
    (hQ : Q.PosSemidef) (hIQ : (1-Q).PosSemidef) (htr : Q.trace.re ≤ 2)
    (hU : Uᴴ*U = 1) (hU' : U*Uᴴ = 1)
    (h₀ : eigen i₁ ≤ eigen i₀) (h₁ : 0 ≤ eigen i₁)
    (hrest : ∀ i, i ≠ i₀ → eigen i ≤ eigen i₁)
    (hoff : ∀ k, off k ≤ eigen i₁) :
    (Q*Matrix.fromBlocks (U*Matrix.diagonal (fun i => (eigen i : ℂ))*Uᴴ)
      0 0 (Matrix.diagonal (fun k => (off k : ℂ)))).trace.re ≤ eigen i₀+eigen i₁ := by
  let V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks U 0 0 1
  let lam : ι ⊕ κ → ℝ := Sum.elim eigen off
  have hV : Vᴴ*V = 1 := by
    simp [V, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU]
  have hV' : V*Vᴴ = 1 := by
    simp [V, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU']
  have hD : Matrix.diagonal (fun j => (lam j : ℂ)) =
      Matrix.fromBlocks (Matrix.diagonal (fun i => (eigen i : ℂ))) 0 0
        (Matrix.diagonal (fun k => (off k : ℂ))) := by
    rw [Matrix.fromBlocks_diagonal]
    congr 1
    funext k
    cases k <;> rfl
  have hForm : V*Matrix.diagonal (fun j => (lam j : ℂ))*Vᴴ =
      Matrix.fromBlocks (U*Matrix.diagonal (fun i => (eigen i : ℂ))*Uᴴ)
        0 0 (Matrix.diagonal (fun k => (off k : ℂ))) := by
    rw [hD]
    simp only [V, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  rw [← hForm]
  change (Q*(V*Matrix.diagonal (fun j => (lam j : ℂ))*Vᴴ)).trace.re ≤
    lam (Sum.inl i₀)+lam (Sum.inl i₁)
  apply werner_two_copy_rank_two_trace_in_unitary_basis Q V lam (Sum.inl i₀) (Sum.inl i₁)
    hQ hIQ htr hV hV' h₀ h₁
  intro k hk
  cases k with
  | inl i => exact hrest i (fun h => hk (congrArg Sum.inl h))
  | inr k => exact hoff k

private abbrev TritOffIndex := Fin 3 × Fin 2

/-- Matrix of the three swappable unmatched pairs. -/
def wernerTritOffSpectralMatrix (s : Fin 3 → ℝ) : Matrix TritOffIndex TritOffIndex ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 ≠ q.2 then -(s p.1 : ℂ) else 0

set_option maxHeartbeats 1400000 in
/-- The unmatched block contributes exactly one squared weight on
each of the two orientations of its pair. -/
theorem werner_two_copy_trit_off_gram_diagonal (s : Fin 3 → ℝ) :
    wernerTritOffSpectralMatrix s * (wernerTritOffSpectralMatrix s)ᴴ =
      Matrix.diagonal (fun p : TritOffIndex => (s p.1 : ℂ)^2) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b
  all_goals
    norm_num [wernerTritOffSpectralMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Complex.star_def, Prod.ext_iff, Matrix.of_apply, pow_two]

/-- Spectator dimensions of the canonical trit matrix, in block order. -/
def wernerTritBlockOrdering : Fin 3 ⊕ TritOffIndex → Fin 3 × Fin 3
  | .inl i => (i,i)
  | .inr (i,d) =>
      if d = 0 then (wernerTritExteriorPair i 0,wernerTritExteriorPair i 1)
      else (wernerTritExteriorPair i 1,wernerTritExteriorPair i 0)

set_option maxHeartbeats 1400000 in
/-- The two-copy matrix on all nine original coordinates is exactly
the matched and unmatched blocks after relabeling their basis vectors. -/
theorem werner_two_copy_trit_block_order_identity (s : Fin 3 → ℝ) :
    (Matrix.of fun p q => (wernerTritDoubleSkewEntry s
      (wernerTritBlockOrdering p) (wernerTritBlockOrdering q) : ℂ)) =
      Matrix.fromBlocks (wernerTritMatchedSpectralMatrix s) 0 0 (wernerTritOffSpectralMatrix s) := by
  ext p q
  rcases p with i | ⟨i,a⟩ <;> rcases q with j | ⟨j,b⟩
  all_goals fin_cases i <;> fin_cases j
  all_goals try fin_cases a
  all_goals try fin_cases b
  all_goals
    simp [werner_two_copy_trit_double_skew_blocks, wernerTritBlockOrdering,
      wernerTritExteriorPair, wernerTritOffSpectralMatrix,
      wernerTritMatchedSpectralMatrix, Prod.ext_iff]
    try rfl

/-- The canonical block order lists all nine physical coordinates once. -/
theorem werner_two_copy_trit_block_order_bijective :
    Function.Bijective wernerTritBlockOrdering := by
  constructor
  · change ∀ p q : Fin 3 ⊕ TritOffIndex,
      wernerTritBlockOrdering p = wernerTritBlockOrdering q → p = q
    decide
  · change ∀ p : Fin 3 × Fin 3, ∃ q : Fin 3 ⊕ TritOffIndex, wernerTritBlockOrdering q = p
    decide

private theorem trit_matched_gram_trace (s : Fin 3 → ℝ) :
    (wernerTritMatchedSpectralMatrix s*(wernerTritMatchedSpectralMatrix s)ᴴ).trace.re =
      2*(∑ k, (s k)^2) := by
  norm_num [wernerTritMatchedSpectralMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_succ, Complex.re_sum, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem trit_choose_top_two (w : Fin 3 → ℝ) (a b : Fin 3) (hab : a ≠ b)
    (m : ℝ) (ha : m ≤ w a) (hb : m ≤ w b) :
    ∃ i₀ i₁ : Fin 3, i₀ ≠ i₁ ∧ w i₁ ≤ w i₀ ∧ m ≤ w i₁ ∧
      ∀ i, i ≠ i₀ → w i ≤ w i₁ := by
  classical
  obtain ⟨i₀,_,hi₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hnon : ((Finset.univ : Finset (Fin 3)).erase i₀).Nonempty := by
    by_cases h : a = i₀
    · exact ⟨b, Finset.mem_erase.mpr ⟨fun hb' => hab (h.trans hb'.symm), Finset.mem_univ _⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
  obtain ⟨i₁,hi₁,hbest⟩ := Finset.exists_max_image _ w hnon
  have hsep : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
  have hrest (i : Fin 3) (h : i ≠ i₀) : w i ≤ w i₁ :=
    hbest i (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  refine ⟨i₀,i₁,hsep.symm,hi₀ i₁ (Finset.mem_univ _),?_,hrest⟩
  by_cases h : a = i₀
  · exact hb.trans (hrest b (fun e => hab (h.trans e.symm)))
  · exact ha.trans (hrest a h)

set_option maxHeartbeats 2000000 in
/-- In the actual nine-coordinate canonical matrix, a positive
contraction of trace at most two captures at most the matched
Frobenius square, which is half of the full square. -/
theorem werner_two_copy_trit_canonical_rank_two_trace
    (s : Fin 3 → ℝ) (hs : ∀ k, 0 ≤ s k)
    (Q : Matrix (Fin 3 ⊕ TritOffIndex) (Fin 3 ⊕ TritOffIndex) ℂ)
    (hQ : Q.PosSemidef) (hIQ : (1-Q).PosSemidef) (htr : Q.trace.re ≤ 2) :
    let Z : Matrix (Fin 3 ⊕ TritOffIndex) (Fin 3 ⊕ TritOffIndex) ℂ :=
      Matrix.of fun p q => (wernerTritDoubleSkewEntry s
        (wernerTritBlockOrdering p) (wernerTritBlockOrdering q) : ℂ)
    (Q*(Z*Zᴴ)).trace.re ≤ 2*(∑ k, (s k)^2) := by
  classical
  dsimp only
  rw [werner_two_copy_trit_block_order_identity]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  let B := wernerTritMatchedSpectralMatrix s
  obtain ⟨c,_,hmax⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  by_cases hz : s c = 0
  · have hz' : s = fun _ => 0 := by
      funext k
      exact le_antisymm ((hmax k (Finset.mem_univ _)).trans (le_of_eq hz)) (hs k)
    have hB₀ : wernerTritMatchedSpectralMatrix (fun _ => 0) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [wernerTritMatchedSpectralMatrix]
    have hE₀ : wernerTritOffSpectralMatrix (fun _ => 0) = 0 := by
      ext p q
      simp [wernerTritOffSpectralMatrix]
    rw [hz', hB₀, hE₀]
    simp
  · have hc : 0 < s c := lt_of_le_of_ne (hs c) (Ne.symm hz)
    let i := wernerTritExteriorPair c 0
    let j := wernerTritExteriorPair c 1
    have hij : i ≠ j := by fin_cases c <;> decide
    have hmiss : tritComplementaryIndex i j = c := by fin_cases c <;> decide
    obtain ⟨U,eigen,a,b,hU,hU',hForm,ha,hb,hab⟩ :=
      werner_two_copy_trit_matched_opposite_slots s i j hij (by rwa [hmiss])
    rw [hmiss] at ha hb
    have ha₂ : (s c)^2 ≤ (eigen a)^2 := pow_le_pow_left₀ (hs c) ha 2
    have hb₂ : (s c)^2 ≤ (eigen b)^2 := by
      have h : s c ≤ -eigen b := by linarith only [hb]
      simpa only [neg_sq] using pow_le_pow_left₀ (hs c) h 2
    obtain ⟨i₀,i₁,hi,hord,hsecond,hrest⟩ :=
      trit_choose_top_two (fun k => (eigen k)^2) a b hab ((s c)^2) ha₂ hb₂
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun k => (eigen k : ℂ))
    let D2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun k => ((eigen k)^2 : ℂ))
    have hsq : B*Bᴴ = U*D2*Uᴴ := by
      rw [(werner_two_copy_trit_matched_matrix_hermitian s).eq]
      change B*B = _
      change B=U*D*Uᴴ at hForm
      rw [hForm]
      calc
        _ = U*D*(Uᴴ*U)*D*Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U*(D*D)*Uᴴ := by simp [hU, Matrix.mul_assoc]
        _ = _ := by
          have he : D*D = D2 := by
            simp only [D,D2,Matrix.diagonal_mul_diagonal,pow_two]
          rw [he]
    change (Q*Matrix.fromBlocks (B*Bᴴ) 0 0
      (wernerTritOffSpectralMatrix s*(wernerTritOffSpectralMatrix s)ᴴ)).trace.re ≤ _
    rw [hsq, werner_two_copy_trit_off_gram_diagonal]
    have hcap : ∀ k : TritOffIndex, (s k.1)^2 ≤ (eigen i₁)^2 := fun k =>
      (pow_le_pow_left₀ (hs _) (hmax _ (Finset.mem_univ _)) 2).trans hsecond
    have htrace := werner_two_copy_rank_two_block_trace Q U
      (fun k => (eigen k)^2) (fun k : TritOffIndex => (s k.1)^2)
      i₀ i₁ hQ hIQ htr hU hU' hord (sq_nonneg _) hrest hcap
    have hsum : ((eigen i₀)^2+(eigen i₁)^2) ≤ ∑ k, (eigen k)^2 := by
      have hsub : ({i₀,i₁} : Finset (Fin 3)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => sq_nonneg (eigen k))
      simpa [hi] using h
    have htraceB : (∑ k, (eigen k)^2) = 2*(∑ k, (s k)^2) := by
      have ht := trit_matched_gram_trace s
      change (B*Bᴴ).trace.re = _ at ht
      rw [hsq, Matrix.trace_mul_comm (U*D2) Uᴴ, ← Matrix.mul_assoc, hU, one_mul] at ht
      simpa only [D2, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq,
        Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using ht
    simpa only [D2, Complex.ofReal_pow] using htrace.trans (hsum.trans_eq htraceB)

/-- Unitary congruence moves the trace test to the conjugated
projection, preserving the full Gram normalization. -/
theorem werner_two_copy_congruence_trace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q U Z : Matrix ι ι ℂ) (hU : Uᴴ*U = 1) :
    let W := U*Z*Uᵀ
    (Q*(W*Wᴴ)).trace = ((Uᴴ*Q*U)*(Z*Zᴴ)).trace := by
  dsimp only
  have hT : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by
    ext i j
    rfl
  have hRight : Uᵀ*(Uᵀ)ᴴ = 1 := by
    rw [hT, ← Matrix.transpose_mul, hU, Matrix.transpose_one]
  have hGram : (U*Z*Uᵀ)*(U*Z*Uᵀ)ᴴ = U*(Z*Zᴴ)*Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      _ = U*Z*(Uᵀ*(Uᵀ)ᴴ)*Zᴴ*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hRight, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hGram]
  calc
    _ = (((Q*U)*(Z*Zᴴ))*Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Uᴴ*((Q*U)*(Z*Zᴴ))).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

end WernerNPT
