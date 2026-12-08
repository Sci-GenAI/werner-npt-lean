import WernerNPT.WernerTritProjectionBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.PiL2

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace WernerNPT

/-- Oriented complementary pair. Its middle component is the
negative of the increasing pair. -/
def wernerTritOrientedPair (i : Fin 3) : Fin 2 → Fin 3 :=
  ![![1,2],![2,0],![0,1]] i

/-- Unnormalized exterior basis matrix in a cyclic orientation. -/
def wernerTritWedge (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    if i = wernerTritOrientedPair k 0 ∧ j = wernerTritOrientedPair k 1 then 1
    else if i = wernerTritOrientedPair k 1 ∧ j = wernerTritOrientedPair k 0 then -1
    else 0

/-- The exterior coefficient matrix is the matrix of oriented minors. -/
def wernerTritCompound (U : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    U (wernerTritOrientedPair i 0) (wernerTritOrientedPair j 0) *
      U (wernerTritOrientedPair i 1) (wernerTritOrientedPair j 1) -
    U (wernerTritOrientedPair i 0) (wernerTritOrientedPair j 1) *
      U (wernerTritOrientedPair i 1) (wernerTritOrientedPair j 0)

set_option maxHeartbeats 1400000 in
/-- Cofactor identity in the orientation used by the doubled vectors. -/
theorem werner_trit_exterior_cofactor (U : Matrix (Fin 3) (Fin 3) ℂ) :
    Uᵀ*wernerTritCompound U = U.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [wernerTritCompound, wernerTritOrientedPair, Matrix.det_fin_three, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    ring

set_option maxHeartbeats 1400000 in
/-- A congruence on the physical trit acts by the oriented compound
on the coefficients of the same wedge basis. -/
theorem werner_trit_exterior_basis_covariance
    (U : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3) :
    U*wernerTritWedge k*Uᵀ = ∑ j, wernerTritCompound U j k • wernerTritWedge j := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp [wernerTritWedge, wernerTritCompound, wernerTritOrientedPair, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.sum_apply, smul_eq_mul, Fin.sum_univ_succ]
    try ring

private def tritEntryConj (U : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Uᴴ)ᵀ

/-- On unitaries the cofactor matrix is the determinant times the
entrywise conjugate. -/
theorem werner_trit_unitary_compound (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U*Uᴴ = 1) :
    wernerTritCompound U = U.det • tritEntryConj U := by
  have hinv : tritEntryConj U*Uᵀ = 1 := by
    have h := congrArg Matrix.transpose hU
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, tritEntryConj] using h
  calc
    _ = tritEntryConj U*(Uᵀ*wernerTritCompound U) := by
      rw [← Matrix.mul_assoc,hinv,one_mul]
    _ = _ := by rw [werner_trit_exterior_cofactor, Matrix.mul_smul, mul_one]

private theorem trit_det_adjoint (U : Matrix (Fin 3) (Fin 3) ℂ) :
    Uᴴ.det = star U.det := by
  simp only [Matrix.det_fin_three, Matrix.conjTranspose_apply, star_add, star_sub, star_mul]
  ring

private theorem trit_det_smul_adj_transpose (U : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) :
    (z • tritEntryConj U).det = z^3*star U.det := by
  simp only [Matrix.det_fin_three, Matrix.smul_apply, smul_eq_mul, tritEntryConj,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, star_add, star_sub, star_mul]
  ring

/-- Every unitary on the three exterior coordinates is induced
by a unitary on the original trit. -/
theorem werner_trit_unitary_compound_surjective (V : Matrix (Fin 3) (Fin 3) ℂ)
    (hV : Vᴴ*V = 1) (hV' : V*Vᴴ = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ,
      Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ wernerTritCompound U = V := by
  have hdet : star V.det * V.det = 1 := by
    have h := congrArg Matrix.det hV
    simpa only [Matrix.det_mul,Matrix.det_one,trit_det_adjoint] using h
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq V.det (by norm_num : 0 < (2 : ℕ))
  have hstarz : (star z)^2 = star V.det := by rw [← star_pow,hz]
  have hsq : (star z*z)^2 = 1 := by rw [mul_pow,hstarz,hz,hdet]
  have hnorm : star z*z = (Complex.normSq z : ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj]
  rw [hnorm, ← Complex.ofReal_pow] at hsq
  have hre : (Complex.normSq z)^2 = 1 := by
    have h := congrArg Complex.re hsq
    simpa only [Complex.ofReal_re,Complex.one_re] using h
  have hprod : (Complex.normSq z-1)*(Complex.normSq z+1) = 0 := by nlinarith only [hre]
  have hz₁ : Complex.normSq z = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith only [h]
    · linarith only [h,Complex.normSq_nonneg z]
  have hzunit : star z*z = 1 := by rw [hnorm,hz₁,Complex.ofReal_one]
  have hzunit' : z*star z = 1 := by rwa [mul_comm]
  let U : Matrix (Fin 3) (Fin 3) ℂ := z • tritEntryConj V
  have hUadj : Uᴴ = star z • Vᵀ := by
    ext i j
    simp [U,tritEntryConj,Matrix.conjTranspose_apply,Matrix.transpose_apply,
      Matrix.smul_apply,smul_eq_mul,star_mul,mul_comm]
  have hLeft : Vᵀ*tritEntryConj V = 1 := by
    have h := congrArg Matrix.transpose hV
    simpa only [tritEntryConj,Matrix.transpose_mul,Matrix.transpose_one] using h
  have hRight : tritEntryConj V*Vᵀ = 1 := by
    have h := congrArg Matrix.transpose hV'
    simpa only [tritEntryConj,Matrix.transpose_mul,Matrix.transpose_one] using h
  have hLeftU : Uᴴ*U = 1 := by
    rw [hUadj, show U=z • tritEntryConj V by rfl]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hLeft,hzunit',one_smul]
  have hRightU : U*Uᴴ = 1 := by
    rw [hUadj, show U=z • tritEntryConj V by rfl]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hRight,hzunit,one_smul]
  have hconjU : tritEntryConj U = star z • V := by
    ext i j
    simp [U,tritEntryConj,Matrix.conjTranspose_apply,Matrix.transpose_apply,
      Matrix.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨U,hLeftU,hRightU,?_⟩
  rw [werner_trit_unitary_compound U hRightU,hconjU,smul_smul]
  rw [show U.det=z^3*star V.det by exact trit_det_smul_adj_transpose V z]
  have hscalar : (z^3*star V.det)*star z = 1 := by
    calc
      _ = (star V.det*z^2)*(z*star z) := by ring
      _ = _ := by rw [hz,hdet,hzunit',one_mul]
  rw [hscalar,one_smul]

/-- Expand a skew matrix in the three actual wedge basis matrices. -/
theorem werner_trit_skew_basis_expansion (R : Matrix (Fin 3) (Fin 3) ℂ)
    (hR : Rᵀ = -R) :
    R = ∑ k, R (wernerTritOrientedPair k 0) (wernerTritOrientedPair k 1) • wernerTritWedge k := by
  have hflip (i j : Fin 3) : R j i = -R i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hR
  have hzero (i : Fin 3) : R i i = 0 := by
    have h := hflip i i
    linear_combination (1/2 : ℂ)*h
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wernerTritWedge,
      wernerTritOrientedPair, Fin.sum_univ_succ, hzero]
  all_goals exact hflip _ _

/-- The physical doubled matrix of a pair of three-dimensional
exterior coordinates. -/
def wernerTritDoubleExterior (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ k, ∑ l, M k l • (wernerTritWedge k ⊗ₖ wernerTritWedge l)

set_option maxHeartbeats 1400000 in
/-- Every genuinely double-antisymmetric matrix has the exterior
coefficient representation, including matrices of deficient rank. -/
theorem werner_trit_double_exterior_representation
    (Z : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hA : ∀ i a j b, Z (j,a) (i,b) = -Z (i,a) (j,b))
    (hB : ∀ i a j b, Z (i,b) (j,a) = -Z (i,a) (j,b)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, Z = wernerTritDoubleExterior M := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k l =>
    Z (wernerTritOrientedPair k 0,wernerTritOrientedPair l 0)
      (wernerTritOrientedPair k 1,wernerTritOrientedPair l 1)
  refine ⟨M, ?_⟩
  have hfirst (i a j b : Fin 3) :
      Z (i,a) (j,b) = ∑ k, Z (wernerTritOrientedPair k 0,a)
        (wernerTritOrientedPair k 1,b) * wernerTritWedge k i j := by
    let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r s => Z (r,a) (s,b)
    have hR : Rᵀ = -R := by ext r s; exact hA r a s b
    have h := werner_trit_skew_basis_expansion R hR
    simpa only [R, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun T : Matrix (Fin 3) (Fin 3) ℂ => T i j) h
  have hsecond (k a b : Fin 3) :
      Z (wernerTritOrientedPair k 0,a) (wernerTritOrientedPair k 1,b) =
        ∑ l, M k l * wernerTritWedge l a b := by
    let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r s =>
      Z (wernerTritOrientedPair k 0,r) (wernerTritOrientedPair k 1,s)
    have hR : Rᵀ = -R := by ext r s; exact hB _ r _ s
    have h := werner_trit_skew_basis_expansion R hR
    simpa only [R,M, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun T : Matrix (Fin 3) (Fin 3) ℂ => T a b) h
  ext ⟨i,a⟩ ⟨j,b⟩
  calc
    _ = ∑ k, Z (wernerTritOrientedPair k 0,a) (wernerTritOrientedPair k 1,b) *
      wernerTritWedge k i j := hfirst i a j b
    _ = ∑ k, (∑ l, M k l * wernerTritWedge l a b) * wernerTritWedge k i j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hsecond]
    _ = _ := by
      simp only [wernerTritDoubleExterior, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kronecker_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring

set_option maxHeartbeats 1800000 in
/-- Independent changes of the two trit bases give the exact
congruence of the doubled physical matrix. -/
theorem werner_trit_double_exterior_covariance
    (U V M : Matrix (Fin 3) (Fin 3) ℂ) :
    (U ⊗ₖ V)*wernerTritDoubleExterior M*(U ⊗ₖ V)ᵀ =
      wernerTritDoubleExterior (wernerTritCompound U * M * (wernerTritCompound V)ᵀ) := by
  have hT : (U ⊗ₖ V)ᵀ = Uᵀ ⊗ₖ Vᵀ := by ext i j; rfl
  calc
    _ = ∑ k, ∑ l, M k l •
      ((U*wernerTritWedge k*Uᵀ) ⊗ₖ (V*wernerTritWedge l*Vᵀ)) := by
      simp only [wernerTritDoubleExterior, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, hT, ← Matrix.mul_kronecker_mul]
    _ = _ := by
      simp_rw [werner_trit_exterior_basis_covariance]
      ext p q
      simp only [wernerTritDoubleExterior, Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring

set_option maxHeartbeats 1500000 in
/-- Cyclic orientation does not change the diagonal form, since
its middle wedge sign occurs twice. -/
theorem werner_trit_double_exterior_real_diagonal (s : Fin 3 → ℝ) (p q : Fin 3 × Fin 3) :
    wernerTritDoubleExterior (Matrix.diagonal (fun i => (s i : ℂ))) p q =
      (wernerTritDoubleSkewEntry s p q : ℂ) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := q
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b
  all_goals
    norm_num [wernerTritDoubleExterior, werner_two_copy_trit_double_skew_blocks,
      wernerTritWedge, wernerTritOrientedPair, Fin.sum_univ_succ, Matrix.sum_apply,
      Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Prod.ext_iff]
    try rfl

private theorem trit_star_entry_norm (x : ℂ) :
    (star x*x).re = Complex.normSq x := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 1600000 in
private theorem trit_factor_from_gram (A : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hA : Aᴴ*A = Matrix.diagonal (fun j => (s j : ℂ)^2)) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧
      A = U*Matrix.diagonal (fun j => (s j : ℂ)) := by
  classical
  let active : Set (Fin 3) := {j | 0 < s j}
  let cols (j : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 (fun k => A k j/(s j : ℂ))
  have hcols : Orthonormal ℂ (active.domRestrict cols) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt i.property)
    change inner ℂ (cols i) (cols j) = _
    dsimp only [cols]
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
    have hsum :
        (∑ k, (A k j/(s j : ℂ))*star (A k i/(s i : ℂ))) =
          (Aᴴ*A) i j / ((s i : ℂ)*(s j : ℂ)) := by
      rw [Matrix.mul_apply, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.conjTranspose_apply, star_div₀]
      rw [show star (s i : ℂ) = (s i : ℂ) by simp]
      rw [div_mul_div_comm, mul_comm (A k j) (star (A k i)),
        mul_comm (s j : ℂ) (s i : ℂ)]
    change (∑ k, (A k j/(s j : ℂ))*star (A k i/(s i : ℂ))) = _
    rw [hsum,hA]
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply_eq,pow_two,hi]
    · have hv : (i : Fin 3) ≠ (j : Fin 3) := fun h => hij (Subtype.ext h)
      simp [Matrix.diagonal_apply_ne _ hv,hij]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 3)) (ι := Fin 3) (v := cols) (s := active)
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = Fintype.card (Fin 3))
    hcols
  let std := EuclideanSpace.basisFun (Fin 3) ℂ
  let U : Matrix (Fin 3) (Fin 3) ℂ := std.toBasis.toMatrix b
  have hU : Uᴴ*U=1 := std.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hU' : U*Uᴴ=1 := std.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hUentry (i j : Fin 3) : U i j = (b j).ofLp i := by
    change (std.toBasis.repr (b j)) i = _
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr (Fin 3) ℂ (b j) i
  have hcol (i j : Fin 3) : A i j = U i j*(s j : ℂ) := by
    by_cases hj : 0 < s j
    · have heq := hb j hj
      rw [hUentry,heq]
      change A i j = (A i j/(s j : ℂ))*(s j : ℂ)
      exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')).symm
    · have hz : s j = 0 := le_antisymm (le_of_not_gt hj) (hs j)
      have hsum : (∑ k, Complex.normSq (A k j)) = 0 := by
        have hh := congrArg (fun T : Matrix (Fin 3) (Fin 3) ℂ => (T j j).re) hA
        simp only [Matrix.diagonal_apply_eq,hz,Complex.ofReal_zero,
          Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
          trit_star_entry_norm] at hh
        norm_num at hh
        exact hh
      have hle := Finset.single_le_sum
        (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => Complex.normSq_nonneg (A k j))
        (Finset.mem_univ i)
      rw [hsum] at hle
      rw [Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _)),hz]
      simp
  refine ⟨U,hU,hU',?_⟩
  ext i j
  simpa only [Matrix.mul_diagonal] using hcol i j

set_option maxHeartbeats 2000000 in
/-- A three-by-three exterior coefficient matrix has a unitary
singular-value decomposition, with zero singular columns included. -/
theorem werner_trit_exterior_svd (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ∃ (U V : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℝ),
      Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ Vᴴ*V=1 ∧ V*Vᴴ=1 ∧
      (∀ j, 0 ≤ s j) ∧ Uᴴ*M*V=Matrix.diagonal (fun j => (s j : ℂ)) := by
  classical
  let G := Mᴴ*M
  have hGp : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hG := hGp.isHermitian
  let V : Matrix (Fin 3) (Fin 3) ℂ := hG.eigenvectorUnitary
  let eigen := hG.eigenvalues
  let De : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun j => (eigen j : ℂ))
  have hV : Vᴴ*V=1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hV' : V*Vᴴ=1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hdiag : Vᴴ*G*V = De := by
    change Vᴴ*G*V = Matrix.diagonal (Complex.ofReal ∘ hG.eigenvalues)
    simpa only [V, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hG.conjStarAlgAut_star_eigenvectorUnitary
  have hDp : De.PosSemidef := hdiag ▸ hGp.conjTranspose_mul_mul_same V
  have he (j : Fin 3) : 0 ≤ eigen j := by
    have h := (Complex.nonneg_iff.mp (hDp.diag_nonneg (i := j))).1
    simpa only [De, Matrix.diagonal_apply_eq, Complex.ofReal_re] using h
  let A := M*V
  have hA : Aᴴ*A = De := by
    calc
      _ = Vᴴ*G*V := by simp only [A,G,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := hdiag
  let s (j : Fin 3) := Real.sqrt (eigen j)
  have hs (j : Fin 3) : 0 ≤ s j := Real.sqrt_nonneg _
  have hss (j : Fin 3) : s j^2 = eigen j := Real.sq_sqrt (he j)
  have hnew : Aᴴ*A = Matrix.diagonal (fun j => (s j : ℂ)^2) := by
    rw [hA]
    ext j k
    by_cases h : j = k
    · subst k
      simp only [De, Matrix.diagonal_apply_eq, ← Complex.ofReal_pow, hss]
    · simp [De,h]
  obtain ⟨U,hU,hU',hform⟩ := trit_factor_from_gram A s hs hnew
  refine ⟨U,V,s,hU,hU',hV,hV',hs,?_⟩
  rw [Matrix.mul_assoc]
  change Uᴴ*A = _
  rw [hform, ← Matrix.mul_assoc,hU,one_mul]

/-- Any two-axis skew matrix is brought to the exact nine-coordinate
canonical form by independent unitary actions on the original trits. -/
theorem werner_trit_double_exterior_canonical
    (Z : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hA : ∀ i a j b, Z (j,a) (i,b) = -Z (i,a) (j,b))
    (hB : ∀ i a j b, Z (i,b) (j,a) = -Z (i,a) (j,b)) :
    ∃ (T : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (s : Fin 3 → ℝ),
      Tᴴ*T=1 ∧ T*Tᴴ=1 ∧ (∀ i, 0 ≤ s i) ∧
      T*Z*Tᵀ = Matrix.of (fun p q => (wernerTritDoubleSkewEntry s p q : ℂ)) := by
  obtain ⟨M,hM⟩ := werner_trit_double_exterior_representation Z hA hB
  obtain ⟨U,V,s,hU,hU',hV,hV',hs,hform⟩ := werner_trit_exterior_svd M
  have hVt : (Vᵀ)ᴴ = (Vᴴ)ᵀ := by ext i j; rfl
  have hVtL : (Vᵀ)ᴴ*Vᵀ=1 := by rw [hVt, ← Matrix.transpose_mul,hV',Matrix.transpose_one]
  have hVtR : Vᵀ*(Vᵀ)ᴴ=1 := by rw [hVt, ← Matrix.transpose_mul,hV,Matrix.transpose_one]
  obtain ⟨X,hX,hX',hcx⟩ := werner_trit_unitary_compound_surjective Uᴴ
    (by rw [Matrix.conjTranspose_conjTranspose,hU'])
    (by rw [Matrix.conjTranspose_conjTranspose,hU])
  obtain ⟨Y,hY,hY',hcy⟩ := werner_trit_unitary_compound_surjective Vᵀ hVtL hVtR
  refine ⟨X ⊗ₖ Y,s,?_,?_,hs,?_⟩
  · rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hX,hY]
    simp
  · rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hX',hY']
    simp
  · rw [hM,werner_trit_double_exterior_covariance,hcx,hcy,Matrix.transpose_transpose,hform]
    ext p q
    exact werner_trit_double_exterior_real_diagonal s p q

private theorem trit_trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => A j j)

set_option maxHeartbeats 1800000 in
private theorem trit_canonical_gram_trace (s : Fin 3 → ℝ) :
    let W : Matrix (Fin 3 ⊕ (Fin 3 × Fin 2)) (Fin 3 ⊕ (Fin 3 × Fin 2)) ℂ :=
      Matrix.of (fun p q => (wernerTritDoubleSkewEntry s
        (wernerTritBlockOrdering p) (wernerTritBlockOrdering q) : ℂ))
    (W*Wᴴ).trace.re = 4*(∑ k, (s k)^2) := by
  dsimp only
  rw [werner_two_copy_trit_block_order_identity]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    werner_two_copy_trit_off_gram_diagonal]
  have hBlock (B : Matrix (Fin 3) (Fin 3) ℂ)
      (D : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
      (Matrix.fromBlocks B 0 0 D).trace = B.trace+D.trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [hBlock,Complex.add_re,Matrix.trace_diagonal,Complex.re_sum]
  have hB : (wernerTritMatchedSpectralMatrix s*(wernerTritMatchedSpectralMatrix s)ᴴ).trace.re =
      2*(∑ k, (s k)^2) := by
    norm_num [wernerTritMatchedSpectralMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Complex.re_sum, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hB]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

set_option maxHeartbeats 2200000 in
/-- An arbitrary double-antisymmetric qutrit coefficient matrix
satisfies the half-Frobenius trace bound against every positive
contraction of trace at most two. -/
theorem werner_trit_double_antisymmetric_rank_two_trace
    (Z Q : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hA : ∀ i a j b, Z (j,a) (i,b) = -Z (i,a) (j,b))
    (hB : ∀ i a j b, Z (i,b) (j,a) = -Z (i,a) (j,b))
    (hQ : Q.PosSemidef) (hIQ : (1-Q).PosSemidef) (htr : Q.trace.re ≤ 2) :
    (Q*(Z*Zᴴ)).trace.re ≤ (Z*Zᴴ).trace.re/2 := by
  classical
  obtain ⟨T,s,hT,hT',hs,hW⟩ := werner_trit_double_exterior_canonical Z hA hB
  let W := T*Z*Tᵀ
  let R := T*Q*Tᴴ
  have hR : R.PosSemidef := by
    simpa only [R,Matrix.conjTranspose_conjTranspose] using
      hQ.conjTranspose_mul_mul_same Tᴴ
  have hIR : (1-R).PosSemidef := by
    have he : (Tᴴ)ᴴ*(1-Q)*Tᴴ = 1-R := by
      simp only [R,Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,
        Matrix.mul_one,hT']
    exact he ▸ hIQ.conjTranspose_mul_mul_same Tᴴ
  have hRtrace : R.trace = Q.trace := by
    dsimp only [R]
    rw [Matrix.trace_mul_comm (T*Q) Tᴴ, ← Matrix.mul_assoc,hT,one_mul]
  let e : Fin 3 ⊕ (Fin 3 × Fin 2) ≃ Fin 3 × Fin 3 :=
    Equiv.ofBijective wernerTritBlockOrdering werner_two_copy_trit_block_order_bijective
  let P := R.submatrix e e
  let W' := W.submatrix e e
  have hP : P.PosSemidef := hR.submatrix e
  have hIP : (1-P).PosSemidef := by
    have he : (1-R).submatrix e e = 1-P := by
      ext i j
      simp [P, Matrix.submatrix_apply, Matrix.one_apply, Matrix.sub_apply, e.injective.eq_iff]
    exact he ▸ hIR.submatrix e
  have hPtr : P.trace.re ≤ 2 := by
    dsimp only [P]
    rw [trit_trace_reindex e,hRtrace]
    exact htr
  have hform : W' =
      Matrix.of (fun p q => (wernerTritDoubleSkewEntry s
        (wernerTritBlockOrdering p) (wernerTritBlockOrdering q) : ℂ)) := by
    change (T*Z*Tᵀ).submatrix e e = _
    rw [hW]
    rfl
  have hbound := werner_two_copy_trit_canonical_rank_two_trace s hs P hP hIP hPtr
  dsimp only at hbound
  rw [← hform] at hbound
  have htrace := trit_canonical_gram_trace s
  dsimp only at htrace
  rw [← hform] at htrace
  have hWtrace : (W'*W'ᴴ).trace = (W*Wᴴ).trace := by
    dsimp only [W']
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,trit_trace_reindex e]
  have hRtest : (P*(W'*W'ᴴ)).trace = (R*(W*Wᴴ)).trace := by
    dsimp only [P,W']
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,trit_trace_reindex e]
  have hRback : Tᴴ*R*T=Q := by
    calc
      _ = (Tᴴ*T)*Q*(Tᴴ*T) := by simp only [R, Matrix.mul_assoc]
      _ = _ := by rw [hT,one_mul,mul_one]
  have hNorm := werner_two_copy_congruence_trace 1 T Z hT
  have hTest := werner_two_copy_congruence_trace R T Z hT
  change (1*(W*Wᴴ)).trace = ((Tᴴ*1*T)*(Z*Zᴴ)).trace at hNorm
  change (R*(W*Wᴴ)).trace = ((Tᴴ*R*T)*(Z*Zᴴ)).trace at hTest
  rw [Matrix.mul_one,hT,one_mul,one_mul] at hNorm
  rw [hRback] at hTest
  rw [hRtest,hTest] at hbound
  rw [hWtrace,hNorm] at htrace
  linarith only [hbound,htrace]

end WernerNPT
