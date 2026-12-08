import WernerNPT.WernerTritExteriorCongruence
import WernerNPT.WernerPairedFiniteReserve

open Matrix
open scoped ComplexOrder

namespace WernerNPT

local notation "TritPair" => (Fin 3 × Fin 3)
local notation "TritMatrix" => Matrix TritPair TritPair ℂ

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Real Frobenius inner product on coefficient matrices. -/
noncomputable def wernerPairGram (A B : Mat) : ℝ :=
  (A * Bᴴ).trace.re

/-- Frobenius squared norm on a doubled coefficient matrix. -/
noncomputable def wernerPairMass (A : Mat) : ℝ := wernerPairGram A A

omit [DecidableEq ι] in
private theorem pairMass_nonneg (A : Mat) : 0 ≤ wernerPairMass A :=
  Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose A).trace_nonneg |>.1

omit [DecidableEq ι] in
private theorem pairGram_sub_left (A B C : Mat) :
    wernerPairGram (A-B) C = wernerPairGram A C-wernerPairGram B C := by
  simp only [wernerPairGram, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

omit [DecidableEq ι] in
private theorem pairGram_sub_right (A B C : Mat) :
    wernerPairGram A (B-C) = wernerPairGram A B-wernerPairGram A C := by
  simp only [wernerPairGram, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

omit [DecidableEq ι] in
private theorem pairGram_adjoint (P S A B : Mat) (hP : Pᴴ = P) (hS : Sᴴ = S) :
    wernerPairGram (P*A*S) B = wernerPairGram A (P*B*S) := by
  unfold wernerPairGram
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, hS]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm P]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
private theorem pairGram_cut (P S A : Mat) (hP : Pᴴ = P) (hS : Sᴴ = S)
    (hPP : P*P = P) (hSS : S*S = S) :
    wernerPairGram A (P*A*S) = wernerPairMass (P*A*S) ∧
      wernerPairGram (P*A*S) A = wernerPairMass (P*A*S) := by
  have hcut : P*(P*A*S)*S = P*A*S := by
    calc
      P*(P*A*S)*S = (P*P)*A*(S*S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP,hSS]
  constructor
  · unfold wernerPairMass
    rw [pairGram_adjoint _ _ _ _ hP hS, hcut]
  · rw [pairGram_adjoint _ _ _ _ hP hS]
    unfold wernerPairMass
    rw [pairGram_adjoint _ _ _ _ hP hS, hcut]

private theorem pairMass_disjoint_cuts (P S Q T A : Mat)
    (hP : Pᴴ = P) (hS : Sᴴ = S) (hQ : Qᴴ = Q) (hT : Tᴴ = T)
    (hPP : P*P = P) (hSS : S*S = S) (hQQ : Q*Q = Q) (hTT : T*T = T)
    (hPQ : P*Q = 0) (hQP : Q*P = 0) :
    wernerPairMass (P*A*S)+wernerPairMass (Q*A*T) ≤ wernerPairMass A := by
  let U := P*A*S
  let V := Q*A*T
  have hU := pairGram_cut P S A hP hS hPP hSS
  have hV := pairGram_cut Q T A hQ hT hQQ hTT
  have hUV : wernerPairGram U V = 0 := by
    dsimp [U,V]
    rw [pairGram_adjoint _ _ _ _ hP hS]
    simp [wernerPairGram, ← Matrix.mul_assoc, hPQ]
  have hVU : wernerPairGram V U = 0 := by
    dsimp [U,V]
    rw [pairGram_adjoint _ _ _ _ hQ hT]
    simp [wernerPairGram, ← Matrix.mul_assoc, hQP]
  have hn := pairMass_nonneg (A-U-V)
  change 0 ≤ wernerPairGram (A-U-V) (A-U-V) at hn
  simp only [pairGram_sub_left, pairGram_sub_right, hUV, hVU] at hn
  change wernerPairGram A U = wernerPairMass U ∧ wernerPairGram U A = wernerPairMass U at hU
  change wernerPairGram A V = wernerPairMass V ∧ wernerPairGram V A = wernerPairMass V at hV
  rw [hU.1, hU.2, hV.1, hV.2] at hn
  change 0 ≤ wernerPairMass A - wernerPairMass U - wernerPairMass V -
    (wernerPairMass U - wernerPairMass U - 0) -
    (wernerPairMass V - 0 - wernerPairMass V) at hn
  linarith only [hn]

omit [DecidableEq ι] in
private theorem pairMass_half_triangle (A B : Mat) :
    wernerPairMass A ≤ 2*(wernerPairMass (A-B)+wernerPairMass B) := by
  have hn := pairMass_nonneg (A-B-B)
  change 0 ≤ wernerPairGram (A-B-B) (A-B-B) at hn
  unfold wernerPairMass
  simp only [pairGram_sub_left, pairGram_sub_right] at hn ⊢
  linarith only [hn]

omit [Fintype ι] [DecidableEq ι] in
private theorem transpose_hermitian (P : Mat) (hP : Pᴴ = P) : (Pᵀ)ᴴ = Pᵀ := by
  change (Pᴴ)ᵀ = Pᵀ
  rw [hP]

omit [DecidableEq ι] in
private theorem transpose_idempotent (P : Mat) (hPP : P*P = P) : Pᵀ*Pᵀ = Pᵀ := by
  rw [← Matrix.transpose_mul, hPP]

omit [DecidableEq ι] in
private theorem trace_column_cut (Z Q : Mat) (hZ : Zᵀ = Z) :
    (Z*Qᵀ*Zᴴ).trace = (Q*(Z*Zᴴ)).trace := by
  have hz' : (Zᴴ)ᵀ = Zᴴ := by
    change (Zᵀ)ᴴ = Zᴴ
    rw [hZ]
  calc
    _ = ((Z*Qᵀ*Zᴴ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (Zᴴ*Q*Z).trace := by rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hZ, hz', Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm Zᴴ, ← Matrix.mul_assoc]

private theorem pairMass_diagonal_cut_difference (Z Q : Mat)
    (hZ : Zᵀ = Z) (hQ : Qᴴ = Q) (hQQ : Q*Q = Q) :
    wernerPairMass ((1-Q)*Z*(1-Q)ᵀ) - wernerPairMass (Q*Z*Qᵀ) =
      wernerPairMass Z - 2*(Q*(Z*Zᴴ)).trace.re := by
  let R : Mat := 1-Q
  have hR : Rᴴ = R := by simp [R,hQ]
  have hRR : R*R = R := by simp [R, Matrix.sub_mul, Matrix.mul_sub, hQQ]
  rw [← (pairGram_cut R Rᵀ Z hR (transpose_hermitian R hR) hRR
    (transpose_idempotent R hRR)).2,
    ← (pairGram_cut Q Qᵀ Z hQ (transpose_hermitian Q hQ) hQQ
    (transpose_idempotent Q hQQ)).2]
  unfold wernerPairMass wernerPairGram
  simp only [R, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
  have h := congrArg Complex.re (trace_column_cut Z Q hZ)
  rw [Matrix.mul_assoc Q Z Zᴴ]
  linarith only [h]

private theorem pairMass_cut_lower (X Z Q : Mat)
    (hQ : Qᴴ = Q) (hQQ : Q*Q = Q)
    (hX : (1-Q)*X*(1-Q)ᵀ = 0)
    (hZ : wernerPairMass (Q*Z*Qᵀ) ≤ wernerPairMass ((1-Q)*Z*(1-Q)ᵀ)) :
    wernerPairMass (Q*X*Qᵀ) ≤ 2*wernerPairMass (X-Z) := by
  let R : Mat := 1-Q
  have hR : Rᴴ = R := by simp [R,hQ]
  have hRR : R*R = R := by simp [R, Matrix.sub_mul, Matrix.mul_sub, hQQ]
  have hQR : Q*R = 0 := by simp [R, Matrix.mul_sub, hQQ]
  have hRQ : R*Q = 0 := by simp [R, Matrix.sub_mul, hQQ]
  have h := pairMass_disjoint_cuts Q Qᵀ R Rᵀ (X-Z)
    hQ (transpose_hermitian Q hQ) hR (transpose_hermitian R hR)
    hQQ (transpose_idempotent Q hQQ) hRR (transpose_idempotent R hRR) hQR hRQ
  have hneg (A : Mat) : wernerPairMass (-A) = wernerPairMass A := by
    simp [wernerPairMass,wernerPairGram]
  have hFirst : Q*(X-Z)*Qᵀ = Q*X*Qᵀ-Q*Z*Qᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hSecond : R*(X-Z)*Rᵀ = -(R*Z*Rᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, show R*X*Rᵀ = 0 from hX, zero_sub]
  rw [hFirst, hSecond, hneg] at h
  linarith only [h, hZ, pairMass_half_triangle (Q*X*Qᵀ) (Q*Z*Qᵀ)]

end Gram

/-- Doubled-coordinate projection onto the simultaneous symmetric sectors. -/
noncomputable def wernerTritPairPlus (X : TritMatrix) : TritMatrix :=
  Matrix.of fun p q =>
    (X p q + X (q.1,p.2) (p.1,q.2) + X (p.1,q.2) (q.1,p.2) + X q p)/4

/-- Doubled-coordinate projection onto the simultaneous antisymmetric sectors. -/
noncomputable def wernerTritPairMinus (X : TritMatrix) : TritMatrix :=
  Matrix.of fun p q =>
    (X p q - X (q.1,p.2) (p.1,q.2) - X (p.1,q.2) (q.1,p.2) + X q p)/4

private theorem trit_pair_minus_swap_first (X : TritMatrix) (i a j b : Fin 3) :
    wernerTritPairMinus X (j,a) (i,b) = -wernerTritPairMinus X (i,a) (j,b) := by
  simp only [wernerTritPairMinus, Matrix.of_apply]
  ring

private theorem trit_pair_minus_swap_second (X : TritMatrix) (i a j b : Fin 3) :
    wernerTritPairMinus X (i,b) (j,a) = -wernerTritPairMinus X (i,a) (j,b) := by
  simp only [wernerTritPairMinus, Matrix.of_apply]
  ring

private theorem trit_pair_minus_symmetric (X : TritMatrix) :
    (wernerTritPairMinus X)ᵀ = wernerTritPairMinus X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.transpose_apply, trit_pair_minus_swap_first X i b j a,
    trit_pair_minus_swap_second X i a j b, neg_neg]

/-- For the swap-symmetric part (X) of a vector supported on the
first factor in the range of (Q), the simultaneous symmetric
projection retains at least half the squared norm of the part with
both factors in that range. -/
theorem werner_two_copy_trit_symmetric_projection (X Q : TritMatrix)
    (hQ : Q.PosSemidef) (hIQ : (1-Q).PosSemidef) (hQQ : Q*Q = Q)
    (htr : Q.trace.re ≤ 2) (hX : Xᵀ = X)
    (hSupport : (1-Q)*X*(1-Q)ᵀ = 0) :
    wernerPairMass (Q*X*Qᵀ) ≤ 2*wernerPairMass (wernerTritPairPlus X) := by
  let Z := wernerTritPairMinus X
  have hbound := werner_trit_double_antisymmetric_rank_two_trace Z Q
    (trit_pair_minus_swap_first X) (trit_pair_minus_swap_second X) hQ hIQ htr
  have hdiff := pairMass_diagonal_cut_difference Z Q (trit_pair_minus_symmetric X) hQ.1 hQQ
  have hcut : wernerPairMass (Q*Z*Qᵀ) ≤ wernerPairMass ((1-Q)*Z*(1-Q)ᵀ) := by
    change (Q*(Z*Zᴴ)).trace.re ≤ wernerPairMass Z/2 at hbound
    linarith only [hbound,hdiff]
  have hPlus : wernerTritPairPlus X = X-Z := by
    ext p q
    have hh : X q p = X p q := congrArg (fun A : TritMatrix => A p q) hX
    simp only [Z, wernerTritPairPlus, wernerTritPairMinus, Matrix.of_apply, Matrix.sub_apply, hh]
    ring
  rw [hPlus]
  exact pairMass_cut_lower X Z Q hQ.1 hQQ hSupport hcut

/-- Symmetrization under exchange of the two doubled slots. -/
noncomputable def wernerTritPairSym (W : TritMatrix) : TritMatrix :=
  (1/2 : ℂ) • (W+Wᵀ)

/-- A vector supported in the first slot on a rank-at-most-two plane
obeys the simultaneous symmetric projection bound. -/
theorem werner_two_copy_trit_supported_projection (W Q : TritMatrix)
    (hQ : Q.PosSemidef) (hIQ : (1-Q).PosSemidef) (hQQ : Q*Q = Q)
    (htr : Q.trace.re ≤ 2) (hW : Q*W = W) :
    wernerPairMass (Q*wernerTritPairSym W*Qᵀ) ≤ 2*wernerPairMass (wernerTritPairPlus W) := by
  let X := wernerTritPairSym W
  let R : TritMatrix := 1-Q
  have hRW : R*W = 0 := by simp [R, Matrix.sub_mul, hW]
  have hWR : Wᵀ*Rᵀ = 0 := by rw [← Matrix.transpose_mul, hRW, Matrix.transpose_zero]
  have hX : Xᵀ = X := by
    ext p q
    simp only [X, wernerTritPairSym, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply]
    ring
  have hSupport : R*X*Rᵀ = 0 := by
    simp only [X, wernerTritPairSym, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      hRW, Matrix.mul_assoc R Wᵀ, hWR, Matrix.mul_zero, zero_add, smul_zero]
  have hPlus : wernerTritPairPlus X = wernerTritPairPlus W := by
    ext p q
    simp only [wernerTritPairPlus, Matrix.of_apply, X, wernerTritPairSym, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [← hPlus]
  exact werner_two_copy_trit_symmetric_projection X Q hQ hIQ hQQ htr hX hSupport

/-- The projection estimate for any matrix built from two orthonormal
columns on the first doubled slot, with arbitrary second-slot data. -/
theorem werner_two_copy_trit_two_column_projection
    (B : Matrix TritPair (Fin 2) ℂ) (C : Matrix (Fin 2) TritPair ℂ)
    (hB : Bᴴ*B = 1) :
    wernerPairMass ((B*Bᴴ)*wernerTritPairSym (B*C)*(B*Bᴴ)ᵀ) ≤
      2*wernerPairMass (wernerTritPairPlus (B*C)) := by
  let Q := B*Bᴴ
  have hQ : Q.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  have hQQ : Q*Q = Q := by
    calc
      Q*Q = B*(Bᴴ*B)*Bᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = Q := by rw [hB, Matrix.mul_one]
  have hR : (1-Q)ᴴ = 1-Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, show Qᴴ = Q from hQ.1]
  have hRR : (1-Q)*(1-Q) = 1-Q := by simp [Matrix.sub_mul, Matrix.mul_sub, hQQ]
  have hIQ : (1-Q).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1-Q)
    rwa [hR,hRR] at h
  have htr : Q.trace.re ≤ 2 := by
    dsimp [Q]
    rw [Matrix.trace_mul_comm, hB]
    norm_num
  have hW : Q*(B*C) = B*C := by
    calc
      Q*(B*C) = B*(Bᴴ*B)*C := by simp only [Q, Matrix.mul_assoc]
      _ = B*C := by rw [hB, Matrix.mul_one]
  exact werner_two_copy_trit_supported_projection (B*C) Q hQ hIQ hQQ htr hW

private theorem pairMass_isometric_congruence (B : Matrix TritPair (Fin 2) ℂ)
    (hB : Bᴴ*B = 1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    wernerPairMass (B*M*Bᵀ) = wernerPairMass M := by
  have hT : Bᵀ*(Bᵀ)ᴴ = 1 := by
    change Bᵀ*(Bᴴ)ᵀ = 1
    rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  unfold wernerPairMass wernerPairGram
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = ((B*(M*(Bᵀ*(Bᵀ)ᴴ)*Mᴴ))*Bᴴ).trace.re := by simp only [Matrix.mul_assoc]
    _ = (M*Mᴴ).trace.re := by
      rw [hT, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB, Matrix.one_mul]

/-- The projected term in the two-column bound may be evaluated using
only the two-by-two compression in the orthonormal basis. -/
theorem werner_two_copy_trit_two_column_compression
    (B : Matrix TritPair (Fin 2) ℂ) (C : Matrix (Fin 2) TritPair ℂ)
    (hB : Bᴴ*B = 1) :
    let D := C*(Bᴴ)ᵀ
    wernerPairMass ((1/2 : ℂ) • (D+Dᵀ)) ≤ 2*wernerPairMass (wernerTritPairPlus (B*C)) := by
  dsimp only
  let D := C*(Bᴴ)ᵀ
  have h := werner_two_copy_trit_two_column_projection B C hB
  have hcut : (B*Bᴴ)*wernerTritPairSym (B*C)*(B*Bᴴ)ᵀ =
      B*((1/2 : ℂ) • (D+Dᵀ))*Bᵀ := by
    have hLeft (M : Matrix (Fin 2) TritPair ℂ) : Bᴴ*(B*M) = M := by
      rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
    have hRight : Bᵀ*((Bᴴ)ᵀ*Bᵀ) = Bᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul Bᴴ B, hB,
        Matrix.transpose_one, Matrix.one_mul]
    unfold wernerTritPairSym
    simp only [D, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_transpose, hLeft, hRight]
  rw [hcut, pairMass_isometric_congruence B hB] at h
  exact h

private theorem pairMass_two_by_two_sym (D : Matrix (Fin 2) (Fin 2) ℂ) :
    wernerPairMass ((1/2 : ℂ) • (D+Dᵀ)) =
      Complex.normSq (D 0 0)+Complex.normSq (D 1 1)+Complex.normSq (D 0 1+D 1 0)/2 := by
  norm_num [wernerPairMass, wernerPairGram, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im]
  ring

/-- The doubled vector built by crossing the two right columns with
the left columns in the rank-two dyad expansion. -/
def wernerTritPairCross (B : Matrix TritPair (Fin 2) ℂ) (x y : TritPair → ℂ) :
    TritMatrix :=
  B * Matrix.of (fun i p => ![y p, -x p] i)

/-- Explicit overlap bound on the crossed doubled vector built from
the original orthonormal right columns of a rank-two matrix. -/
theorem werner_two_copy_trit_crossed_dyads
    (B : Matrix TritPair (Fin 2) ℂ) (x y : TritPair → ℂ) (hB : Bᴴ*B = 1) :
    Complex.normSq (∑ p, y p*star (B p 0)) +
    Complex.normSq (∑ p, x p*star (B p 1)) +
    Complex.normSq ((∑ p, y p*star (B p 1))-(∑ p, x p*star (B p 0)))/2 ≤
      2*wernerPairMass (wernerTritPairPlus (wernerTritPairCross B x y)) := by
  let C : Matrix (Fin 2) TritPair ℂ := Matrix.of (fun i p => ![y p, -x p] i)
  have h := werner_two_copy_trit_two_column_compression B C hB
  dsimp only at h
  rw [pairMass_two_by_two_sym] at h
  simpa [C, wernerTritPairCross, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Finset.sum_neg_distrib, sub_eq_add_neg] using h

/-- Swap the selected trit coordinates between the two doubled slots. -/
def wernerTritPairSwap (first second : Bool) (U : TritMatrix) : TritMatrix :=
  Matrix.of fun p q =>
    U (if first then q.1 else p.1, if second then q.2 else p.2)
      (if first then p.1 else q.1, if second then p.2 else q.2)

private theorem pairGram_entries (U V : TritMatrix) :
    wernerPairGram U V = (∑ p, ∑ q, U p q*star (V p q)).re := by
  simp only [wernerPairGram, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem pairGram_comm (U V : TritMatrix) : wernerPairGram U V = wernerPairGram V U := by
  simp only [pairGram_entries, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private def tritPairSwapIndex (a b : Bool) : (TritPair × TritPair) ≃ (TritPair × TritPair) where
  toFun p := ((if a then p.2.1 else p.1.1, if b then p.2.2 else p.1.2),
    (if a then p.1.1 else p.2.1, if b then p.1.2 else p.2.2))
  invFun p := ((if a then p.2.1 else p.1.1, if b then p.2.2 else p.1.2),
    (if a then p.1.1 else p.2.1, if b then p.1.2 else p.2.2))
  left_inv p := by cases a <;> cases b <;> rfl
  right_inv p := by cases a <;> cases b <;> rfl

private theorem trit_pair_swap_adjoint (a b : Bool) (U V : TritMatrix) :
    wernerPairGram (wernerTritPairSwap a b U) V = wernerPairGram U (wernerTritPairSwap a b V) := by
  let l : TritPair × TritPair → ℂ := fun p =>
    wernerTritPairSwap a b U p.1 p.2 * star (V p.1 p.2)
  let r : TritPair × TritPair → ℂ := fun p =>
    U p.1 p.2 * star (wernerTritPairSwap a b V p.1 p.2)
  rw [pairGram_entries, pairGram_entries, ← Fintype.sum_prod_type l, ← Fintype.sum_prod_type r]
  congr 1
  refine Fintype.sum_equiv (tritPairSwapIndex a b) l r ?_
  intro p
  cases a <;> cases b <;> rfl

private theorem trit_pair_plus_fixed_swap (a b : Bool) (U : TritMatrix) :
    wernerTritPairSwap a b (wernerTritPairPlus U) = wernerTritPairPlus U := by
  cases a <;> cases b <;> ext p q <;>
    simp only [wernerTritPairSwap, wernerTritPairPlus, Matrix.of_apply,
      Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem trit_pair_minus_swap_sign (a b : Bool) (U : TritMatrix) :
    wernerTritPairSwap a b (wernerTritPairMinus U) =
      if a = b then wernerTritPairMinus U else -wernerTritPairMinus U := by
  cases a <;> cases b <;> ext p q <;>
    simp only [wernerTritPairSwap, wernerTritPairMinus, Matrix.of_apply, Matrix.neg_apply,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] <;> ring

private theorem pairGram_add_left (U V W : TritMatrix) :
    wernerPairGram (U+V) W = wernerPairGram U W+wernerPairGram V W := by
  simp only [wernerPairGram, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private theorem pairGram_quarter_left (U V : TritMatrix) :
    wernerPairGram ((1/4 : ℂ) • U) V = wernerPairGram U V/4 := by
  rw [wernerPairGram, wernerPairGram, Matrix.smul_mul, Matrix.trace_smul]
  norm_num [smul_eq_mul, Complex.mul_re, Complex.div_re, Complex.div_im]
  ring

private theorem pairGram_neg_right (U V : TritMatrix) : wernerPairGram U (-V) = -wernerPairGram U V := by
  simp only [wernerPairGram, Matrix.conjTranspose_neg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

private theorem trit_pair_plus_gram (U V : TritMatrix) :
    4*wernerPairGram (wernerTritPairPlus U) V = wernerPairGram U V+
      wernerPairGram (wernerTritPairSwap true false U) V+
      wernerPairGram (wernerTritPairSwap false true U) V+
      wernerPairGram (wernerTritPairSwap true true U) V := by
  have h : wernerTritPairPlus U = (1/4 : ℂ) •
      (U + wernerTritPairSwap true false U + wernerTritPairSwap false true U +
      wernerTritPairSwap true true U) := by
    ext p q
    simp only [wernerTritPairPlus, wernerTritPairSwap, Matrix.of_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, ite_true, ite_false, Bool.false_eq_true]
    ring
  rw [h, pairGram_quarter_left]
  simp only [pairGram_add_left]
  ring

private theorem trit_pair_minus_gram (U V : TritMatrix) :
    4*wernerPairGram (wernerTritPairMinus U) V = wernerPairGram U V-
      wernerPairGram (wernerTritPairSwap true false U) V-
      wernerPairGram (wernerTritPairSwap false true U) V+
      wernerPairGram (wernerTritPairSwap true true U) V := by
  have h : wernerTritPairMinus U = (1/4 : ℂ) •
      (U - wernerTritPairSwap true false U - wernerTritPairSwap false true U +
      wernerTritPairSwap true true U) := by
    ext p q
    simp only [wernerTritPairMinus, wernerTritPairSwap, Matrix.of_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, ite_true, ite_false, Bool.false_eq_true]
    ring
  rw [h, pairGram_quarter_left]
  simp only [pairGram_add_left, pairGram_sub_left]
  ring

/-- The symmetric and antisymmetric squared masses are the signed
combinations of the two single swaps and the full swap. -/
theorem werner_two_copy_trit_projection_energies (U : TritMatrix) :
    let a := wernerPairGram (wernerTritPairSwap true false U) U
    let b := wernerPairGram (wernerTritPairSwap false true U) U
    let c := wernerPairGram (wernerTritPairSwap true true U) U
    4*wernerPairMass (wernerTritPairPlus U) = wernerPairMass U+a+b+c ∧
    4*wernerPairMass (wernerTritPairMinus U) = wernerPairMass U-a-b+c := by
  dsimp only
  constructor
  · have hp := trit_pair_plus_gram U (wernerTritPairPlus U)
    simp only [trit_pair_swap_adjoint, trit_pair_plus_fixed_swap] at hp
    rw [pairGram_comm U (wernerTritPairPlus U)] at hp
    change 4*wernerPairMass (wernerTritPairPlus U) = _ at hp
    change _ = wernerPairGram U U+_+_+_
    linarith only [hp,trit_pair_plus_gram U U]
  · have hm := trit_pair_minus_gram U (wernerTritPairMinus U)
    simp only [trit_pair_swap_adjoint, trit_pair_minus_swap_sign, Bool.true_eq_false,
      Bool.false_eq_true, ite_false, ite_true, pairGram_neg_right] at hm
    rw [pairGram_comm U (wernerTritPairMinus U)] at hm
    change 4*wernerPairMass (wernerTritPairMinus U) = _ at hm
    change _ = wernerPairGram U U-_-_+_
    linarith only [hm,trit_pair_minus_gram U U]

private theorem trit_pair_swap_add (a b : Bool) (S R : TritMatrix) :
    wernerTritPairSwap a b (S+R) = wernerTritPairSwap a b S+wernerTritPairSwap a b R := by
  ext p q
  rfl

private theorem trit_pair_swap_sub (a b : Bool) (S R : TritMatrix) :
    wernerTritPairSwap a b (S-R) = wernerTritPairSwap a b S-wernerTritPairSwap a b R := by
  ext p q
  rfl

private theorem trit_pair_swap_polarization (a b : Bool) (S R : TritMatrix) :
    let g := fun U V => wernerPairGram (wernerTritPairSwap a b U) V
    g (S+R) (S+R)+g (S-R) (S-R) = 2*(g S S+g R R) ∧
    g (S+R) (S+R)-g (S-R) (S-R) = 4*g S R := by
  dsimp only
  have add_right (U V W : TritMatrix) :
      wernerPairGram U (V+W) = wernerPairGram U V+wernerPairGram U W := by
    simp only [wernerPairGram, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h := trit_pair_swap_adjoint a b R S
  rw [pairGram_comm R (wernerTritPairSwap a b S)] at h
  simp only [trit_pair_swap_add, trit_pair_swap_sub, pairGram_add_left,
    pairGram_sub_left, add_right, pairGram_sub_right]
  constructor <;> linarith only [h]

/-- In the crossed pair of symmetric and antisymmetric projection
energies only the cross terms of the individual swaps survive. -/
theorem werner_two_copy_trit_cross_projection_energy (S R : TritMatrix) :
    4*(wernerPairMass (wernerTritPairMinus (S+R))+
      wernerPairMass (wernerTritPairPlus (S-R))) =
      2*(wernerPairMass S+wernerPairMass R)-
      4*(wernerPairGram (wernerTritPairSwap true false S) R+
        wernerPairGram (wernerTritPairSwap false true S) R)+
      2*(wernerPairGram (wernerTritPairSwap true true S) S+
        wernerPairGram (wernerTritPairSwap true true R) R) := by
  have hplus := (werner_two_copy_trit_projection_energies (S-R)).1
  have hminus := (werner_two_copy_trit_projection_energies (S+R)).2
  have hnorm := (trit_pair_swap_polarization false false S R).1
  change wernerPairMass (S+R)+wernerPairMass (S-R) =
    2*(wernerPairMass S+wernerPairMass R) at hnorm
  linarith only [hplus,hminus,hnorm,(trit_pair_swap_polarization true false S R).2,
    (trit_pair_swap_polarization false true S R).2,(trit_pair_swap_polarization true true S R).1]

private theorem trit_pair_first_swap_dyad (a b c d : TritPair → ℂ) :
    wernerPairGram (wernerTritPairSwap true false (Matrix.vecMulVec c d))
      (Matrix.vecMulVec a b) =
    (wernerTwoCopySwapFirst (fun i j => a (i,j)) (fun i j => b (i,j))
      (fun i j => c (i,j)) (fun i j => d (i,j))).re := by
  rw [pairGram_entries]
  unfold wernerTwoCopySwapFirst
  congr 1
  let f : TritPair × TritPair → ℂ := fun p =>
    (c (p.2.1,p.1.2)*d (p.1.1,p.2.2))*star (a p.1*b p.2)
  let g : Fin 3 × (Fin 3 × (Fin 3 × Fin 3)) → ℂ := fun p =>
    star (a (p.2.2.2,p.2.1)*b (p.2.2.1,p.1)) *
      (c (p.2.2.1,p.2.1)*d (p.2.2.2,p.1))
  change (∑ p : TritPair, ∑ q : TritPair, f (p,q)) =
    ∑ j, ∑ k, ∑ i, ∑ r, g (j,k,i,r)
  rw [← Fintype.sum_prod_type f]
  calc
    _ = ∑ p, g p := by
      let E : (TritPair × TritPair) ≃ (Fin 3 × (Fin 3 × (Fin 3 × Fin 3))) :=
        ⟨fun p => (p.2.2,p.1.2,p.2.1,p.1.1), fun p => ((p.2.2.2,p.2.1),(p.2.2.1,p.1)),
          fun _ => rfl, fun _ => rfl⟩
      exact Fintype.sum_equiv E f g (fun p => mul_comm _ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]

private theorem trit_pair_second_swap_dyad (a b c d : TritPair → ℂ) :
    wernerPairGram (wernerTritPairSwap false true (Matrix.vecMulVec c d))
      (Matrix.vecMulVec a b) =
    (wernerTwoCopySwapSecond (fun i j => a (i,j)) (fun i j => b (i,j))
      (fun i j => c (i,j)) (fun i j => d (i,j))).re := by
  rw [pairGram_entries]
  unfold wernerTwoCopySwapSecond
  congr 1
  let f : TritPair × TritPair → ℂ := fun p =>
    (c (p.1.1,p.2.2)*d (p.2.1,p.1.2))*star (a p.1*b p.2)
  let g : Fin 3 × (Fin 3 × (Fin 3 × Fin 3)) → ℂ := fun p =>
    star (a (p.2.1,p.2.2.2)*b (p.1,p.2.2.1)) *
      (c (p.2.1,p.2.2.1)*d (p.1,p.2.2.2))
  change (∑ p : TritPair, ∑ q : TritPair, f (p,q)) =
    ∑ i, ∑ k, ∑ j, ∑ r, g (i,k,j,r)
  rw [← Fintype.sum_prod_type f]
  calc
    _ = ∑ p, g p := by
      let E : (TritPair × TritPair) ≃ (Fin 3 × (Fin 3 × (Fin 3 × Fin 3))) :=
        ⟨fun p => (p.2.1,p.1.1,p.2.2,p.1.2), fun p => ((p.2.1,p.2.2.2),(p.1,p.2.2.1)),
          fun _ => rfl, fun _ => rfl⟩
      exact Fintype.sum_equiv E f g (fun p => mul_comm _ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]

private theorem trit_pair_gram_dyads (a b c d : TritPair → ℂ) :
    wernerPairGram (Matrix.vecMulVec a b) (Matrix.vecMulVec c d) =
      ((∑ p, a p*star (c p))*(∑ q, b q*star (d q))).re := by
  rw [pairGram_entries, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.vecMulVec_apply, star_mul]
  ring

private theorem trit_pair_scalar_square (z : ℂ) : (z*star z).re = Complex.normSq z := by
  simp [Complex.mul_conj]

private theorem trit_pair_full_swap_dyad (a b : TritPair → ℂ) :
    wernerPairGram (wernerTritPairSwap true true (Matrix.vecMulVec a b)) (Matrix.vecMulVec a b) =
      Complex.normSq (∑ p, b p*star (a p)) := by
  have ht : wernerTritPairSwap true true (Matrix.vecMulVec a b) = Matrix.vecMulVec b a := by
    ext p q
    exact mul_comm _ _
  have hs : (∑ p, a p*star (b p)) = star (∑ p, b p*star (a p)) := by
    simp only [star_sum, star_mul, star_star]
  rw [ht, trit_pair_gram_dyads, hs, trit_pair_scalar_square]

private theorem trit_pair_mass_unit_dyad (a b : TritPair → ℂ)
    (ha : (∑ p, a p*star (a p)) = 1) :
    wernerPairMass (Matrix.vecMulVec a b) = ∑ p, Complex.normSq (b p) := by
  rw [wernerPairMass, trit_pair_gram_dyads, ha, one_mul, Complex.re_sum]
  exact Finset.sum_congr rfl fun p _ => trit_pair_scalar_square _

/-- On the original two-copy coefficient matrix with orthonormal
right columns, the exact two partial traces are bounded by its
Frobenius mass and the full trace. -/
theorem werner_two_copy_trit_partial_trace_two_columns
    (B : Matrix TritPair (Fin 2) ℂ) (x y : TritPair → ℂ) (hB : Bᴴ*B = 1) :
    let e := fun p => B p 0
    let f := fun p => B p 1
    let x' := fun i j => x (i,j)
    let y' := fun i j => y (i,j)
    let e' := fun i j => e (i,j)
    let f' := fun i j => f (i,j)
    (∑ j, ∑ k, Complex.normSq (wernerDyadTraceFirst x' e' j k+wernerDyadTraceFirst y' f' j k))+
    (∑ i, ∑ k, Complex.normSq (wernerDyadTraceSecond x' e' i k+wernerDyadTraceSecond y' f' i k)) ≤
    2*(∑ p, ∑ q, Complex.normSq (x p*star (e q)+y p*star (f q)))+
      Complex.normSq (∑ p, (x p*star (e p)+y p*star (f p)))/2 := by
  dsimp only
  let e : TritPair → ℂ := fun p => B p 0
  let f : TritPair → ℂ := fun p => B p 1
  let U := Matrix.vecMulVec e x
  let V := Matrix.vecMulVec f y
  let S := Matrix.vecMulVec e y
  let R := Matrix.vecMulVec f x
  have he : (∑ p, e p*star (e p)) = 1 := by
    simpa [e, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hB
  have hf : (∑ p, f p*star (f p)) = 1 := by
    simpa [f, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hB
  have hef : (∑ p, e p*star (f p)) = 0 := by
    simpa [e,f, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hB
  have he' : (∑ p, Complex.normSq (e p)) = 1 := by
    simpa only [Complex.re_sum,trit_pair_scalar_square,Complex.one_re] using congrArg Complex.re he
  have hf' : (∑ p, Complex.normSq (f p)) = 1 := by
    simpa only [Complex.re_sum,trit_pair_scalar_square,Complex.one_re] using congrArg Complex.re hf
  have hW : wernerTritPairCross B x y = S-R := by
    ext p q
    simp only [wernerTritPairCross, S, R, e, f, Matrix.mul_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hcross := werner_two_copy_trit_crossed_dyads B x y hB
  rw [hW] at hcross
  change _ ≤ 2*wernerPairMass (wernerTritPairPlus (S-R)) at hcross
  have hpartial := werner_two_copy_two_column_trace_sum
    (fun i j => x (i,j)) (fun i j => e (i,j)) (fun i j => y (i,j)) (fun i j => f (i,j))
  have hfrob := werner_two_copy_orthonormal_column_frobenius x y e f he' hf' hef
  have hu := (werner_two_copy_trit_projection_energies U).2
  have hv := (werner_two_copy_trit_projection_energies V).2
  have hs := werner_two_copy_trit_cross_projection_energy S R
  have h0u := pairMass_nonneg (wernerTritPairMinus U)
  have h0v := pairMass_nonneg (wernerTritPairMinus V)
  have h0s := pairMass_nonneg (wernerTritPairMinus (S+R))
  simp only [U, V, S, R, trit_pair_mass_unit_dyad _ _ he, trit_pair_mass_unit_dyad _ _ hf,
    trit_pair_full_swap_dyad, trit_pair_first_swap_dyad, trit_pair_second_swap_dyad] at hu hv hs
  let α := ∑ p, x p*star (e p)
  let β := ∑ p, y p*star (f p)
  have hpar : Complex.normSq (α+β)+Complex.normSq (β-α) =
      2*(Complex.normSq α+Complex.normSq β) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [hpartial, hfrob, Finset.sum_add_distrib]
  simp only [Complex.add_re] at hu hv hs ⊢
  change Complex.normSq (∑ p, y p*star (e p)) + Complex.normSq (∑ p, x p*star (f p)) +
    Complex.normSq (β-α)/2 ≤ 2*wernerPairMass (wernerTritPairPlus (S-R)) at hcross
  change _ ≤ 2*((∑ p, Complex.normSq (x p))+(∑ p, Complex.normSq (y p)))+
    Complex.normSq (α+β)/2
  linarith only [hu,hv,hs,h0u,h0v,h0s,hcross,hpar]

local notation "TritSpace" => EuclideanSpace ℂ TritPair

private theorem trit_exists_plane (S : Submodule ℂ TritSpace)
    (hS : Module.finrank ℂ S ≤ 2) :
    ∃ T : Submodule ℂ TritSpace, S ≤ T ∧ Module.finrank ℂ T = 2 := by
  have grow (P : Submodule ℂ TritSpace) (hP : Module.finrank ℂ P < 2) :
      ∃ Q : Submodule ℂ TritSpace, P ≤ Q ∧ Module.finrank ℂ Q = Module.finrank ℂ P+1 := by
    have htop : P ≠ ⊤ := by
      intro h
      have he := Submodule.eq_top_iff_finrank_eq.mp h
      have hdim : Module.finrank ℂ TritSpace = 9 := by simp
      omega
    have hex : ¬ ∀ v : TritSpace, v ∈ P := fun h => htop (Submodule.eq_top_iff'.mpr h)
    obtain ⟨v,hv⟩ := not_forall.mp hex
    exact ⟨P ⊔ Submodule.span ℂ {v}, le_sup_left, Submodule.finrank_sup_span_singleton hv⟩
  by_cases he : Module.finrank ℂ S = 2
  · exact ⟨S, le_rfl, he⟩
  obtain ⟨P,hSP,hP⟩ := grow S (by omega)
  by_cases hp : Module.finrank ℂ P = 2
  · exact ⟨P,hSP,hp⟩
  obtain ⟨T,hPT,hT⟩ := grow P (by omega)
  exact ⟨T,hSP.trans hPT,by omega⟩

/-- Every pair of right columns is contained in a two-dimensional
orthonormal frame, including dependent and zero columns. -/
theorem werner_trit_right_column_frame (B : Matrix TritPair (Fin 2) ℂ) :
    ∃ (U : Matrix TritPair (Fin 2) ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ),
      Uᴴ*U = 1 ∧ B = U*F := by
  classical
  let v (j : Fin 2) : TritSpace := WithLp.toLp 2 (fun i => B i j)
  let S := Submodule.span ℂ (Set.range v)
  have hS : Module.finrank ℂ S ≤ 2 := by
    simpa only [S, Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℂ) v
  obtain ⟨T,hST,hT⟩ := trit_exists_plane S hS
  let b := (stdOrthonormalBasis ℂ T).reindex (finCongr hT)
  let w (j : Fin 2) : T := ⟨v j, hST (Submodule.subset_span (Set.mem_range_self j))⟩
  let U : Matrix TritPair (Fin 2) ℂ := Matrix.of fun i j => ((b j : T) : TritSpace).ofLp i
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (b.repr (w j)).ofLp i
  refine ⟨U,F,?_,?_⟩
  · ext i j
    have hi := b.inner_eq_ite i j
    change inner ℂ ((b i : T) : TritSpace) ((b j : T) : TritSpace) = _ at hi
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hi
    simpa only [Pi.star_apply, mul_comm] using hi
  · ext i j
    let L : T →ₗ[ℂ] ℂ := (LinearMap.proj i).comp
      (((WithLp.linearEquiv 2 ℂ (TritPair → ℂ)).toLinearMap).comp T.subtype)
    have h := congrArg L (b.sum_repr (w j))
    simp only [map_sum, map_smul] at h
    change (∑ r, F r j * U i r) = B i j at h
    simpa only [Matrix.mul_apply, mul_comm] using h.symm

/-- Trace over the first qutrit of the physical two-copy coefficient matrix. -/
def wernerTritTwoCopyTraceFirst (C : TritMatrix) (j k : Fin 3) : ℂ :=
  ∑ i, C (i,j) (i,k)

/-- Trace over the second qutrit of the same coefficient matrix. -/
def wernerTritTwoCopyTraceSecond (C : TritMatrix) (i k : Fin 3) : ℂ :=
  ∑ j, C (i,j) (k,j)

/-- The two-copy qutrit partial-trace inequality for every genuine
rank-at-most-two coefficient matrix in its two-column factorization. -/
theorem werner_two_copy_trit_partial_trace (C : TritMatrix)
    (h : ∃ A B : Matrix TritPair (Fin 2) ℂ, C = A*Bᴴ) :
    (∑ j, ∑ k, Complex.normSq (wernerTritTwoCopyTraceFirst C j k))+
    (∑ i, ∑ k, Complex.normSq (wernerTritTwoCopyTraceSecond C i k)) ≤
      2*wernerPairMass C+Complex.normSq C.trace/2 := by
  obtain ⟨A,B,hC⟩ := h
  obtain ⟨U,F,hU,hB⟩ := werner_trit_right_column_frame B
  let M := A*Fᴴ
  have hM : C = M*Uᴴ := by simp only [hC,hB,M,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hentry (p q : TritPair) : C p q = M p 0*star (U q 0)+M p 1*star (U q 1) := by
    simp only [hM, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hFirst (j k : Fin 3) : wernerTritTwoCopyTraceFirst C j k =
      wernerDyadTraceFirst (fun i j => M (i,j) 0) (fun i j => U (i,j) 0) j k +
      wernerDyadTraceFirst (fun i j => M (i,j) 1) (fun i j => U (i,j) 1) j k := by
    simp only [wernerTritTwoCopyTraceFirst, wernerDyadTraceFirst, hentry, Finset.sum_add_distrib]
  have hSecond (i k : Fin 3) : wernerTritTwoCopyTraceSecond C i k =
      wernerDyadTraceSecond (fun i j => M (i,j) 0) (fun i j => U (i,j) 0) i k +
      wernerDyadTraceSecond (fun i j => M (i,j) 1) (fun i j => U (i,j) 1) i k := by
    simp only [wernerTritTwoCopyTraceSecond, wernerDyadTraceSecond, hentry, Finset.sum_add_distrib]
  have hMass : wernerPairMass C = ∑ p, ∑ q, Complex.normSq
      (M p 0*star (U q 0)+M p 1*star (U q 1)) := by
    simp only [wernerPairMass,pairGram_entries,Complex.re_sum,trit_pair_scalar_square,hentry]
  have hTrace : C.trace = ∑ p, (M p 0*star (U p 0)+M p 1*star (U p 1)) := by
    simp only [Matrix.trace, Matrix.diag, hentry]
  rw [hMass,hTrace]
  simp only [hFirst,hSecond]
  exact werner_two_copy_trit_partial_trace_two_columns U (fun p => M p 0) (fun p => M p 1) hU

private theorem trit_pair_rectangular_mass {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (A*Aᴴ).trace.re = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, trit_pair_scalar_square]

/-- The trace overlap costs at most the two-column Frobenius budget. -/
private theorem trit_pair_rank_two_trace_mass (C : TritMatrix)
    (h : ∃ A B : Matrix TritPair (Fin 2) ℂ, C = A*Bᴴ) :
    Complex.normSq C.trace ≤ 2*wernerPairMass C := by
  obtain ⟨A,B,hC⟩ := h
  obtain ⟨U,F,hU,hB⟩ := werner_trit_right_column_frame B
  let M := A*Fᴴ
  have hM : C = M*Uᴴ := by simp only [hC,hB,M,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  let x (p : TritPair × Fin 2) := M p.1 p.2
  let y (p : TritPair × Fin 2) := star (U p.1 p.2)
  have hTrace : C.trace = ∑ p, x p*y p := by
    simp only [hM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, x,y]
  have hMass : wernerPairMass C = ∑ p, Complex.normSq (x p) := by
    have hgram : C*Cᴴ = M*Mᴴ := by
      simp only [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        _ = M*(Uᴴ*U)*Mᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU,Matrix.mul_one]
    rw [wernerPairMass, wernerPairGram, hgram, trit_pair_rectangular_mass]
    simp only [x,Fintype.sum_prod_type]
  have hCoeff : (∑ p, Complex.normSq (y p)) = 2 := by
    simp only [y, Complex.star_def, Complex.normSq_conj]
    rw [Fintype.sum_prod_type (fun p : TritPair × Fin 2 => Complex.normSq (U p.1 p.2)),
      ← trit_pair_rectangular_mass U, Matrix.trace_mul_comm, hU]
    norm_num
  have htriangle := norm_sum_le Finset.univ (fun p => x p*y p)
  simp only [norm_mul] at htriangle
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖x p‖) (fun p => ‖y p‖)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans hcs
  rw [hTrace,hMass, mul_comm]
  simpa only [← Complex.normSq_eq_norm_sq, hCoeff] using hsq

/-- The sharp two-site inequalities used by the finite-copy reserve,
applied to the traces of a physical rank-at-most-two matrix. -/
theorem werner_two_copy_trit_sector_comparison (C : TritMatrix)
    (h : ∃ A B : Matrix TritPair (Fin 2) ℂ, C = A*Bᴴ) :
    let f := wernerPairMass C
    let a := ∑ j, ∑ k, Complex.normSq (wernerTritTwoCopyTraceFirst C j k)
    let b := ∑ i, ∑ k, Complex.normSq (wernerTritTwoCopyTraceSecond C i k)
    let c := Complex.normSq C.trace
    let p0 := f-(a+b)/3+c/9
    let p2 := c/9
    let p1 := (a+b)/3-2*p2
    (2/9)*f ≤ p0 ∧ p2 ≤ p0 ∧ p1 ≤ 2*p0+p2/2 := by
  dsimp only
  exact werner_paired_sector_comparison _ _ _ _
    (werner_two_copy_trit_partial_trace C h) (trit_pair_rank_two_trace_mass C h)

end WernerNPT
