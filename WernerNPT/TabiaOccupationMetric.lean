import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Sets

open Matrix
open scoped ComplexOrder

namespace WernerNPT.Tabia

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The two diagonal changes of coordinates for positive occupation
multiplicities. Integral coordinates use one coefficient per word. -/
noncomputable def occupationScale (mass : n → ℝ) : Matrix n n ℂ :=
  diagonal fun i => (Real.sqrt (mass i) : ℂ)

noncomputable def occupationInvScale (mass : n → ℝ) : Matrix n n ℂ :=
  diagonal fun i => (↑((Real.sqrt (mass i))⁻¹) : ℂ)

theorem occupation_scale_hermitian (mass : n → ℝ) :
    (occupationScale mass).IsHermitian := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [occupationScale]
  · simp [occupationScale,h,Ne.symm h]

theorem occupation_inv_scale_hermitian (mass : n → ℝ) :
    (occupationInvScale mass).IsHermitian := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [occupationInvScale]
  · simp [occupationInvScale,h,Ne.symm h]

theorem occupation_scale_inverse (mass : n → ℝ) (h : ∀ i, 0 < mass i) :
    occupationScale mass * occupationInvScale mass = 1 := by
  rw [occupationScale,occupationInvScale,Matrix.diagonal_mul_diagonal']
  ext i j
  by_cases hij : i=j
  · subst j
    have hi : Real.sqrt (mass i) ≠ 0 := (Real.sqrt_pos.2 (h i)).ne'
    simpa [← Complex.ofReal_mul,hi]
  · simp [hij]

theorem occupation_inverse_scale (mass : n → ℝ) (h : ∀ i, 0 < mass i) :
    occupationInvScale mass * occupationScale mass = 1 := by
  rw [occupationScale,occupationInvScale,Matrix.diagonal_mul_diagonal']
  ext i j
  by_cases hij : i=j
  · subst j
    have hi : Real.sqrt (mass i) ≠ 0 := (Real.sqrt_pos.2 (h i)).ne'
    simpa [← Complex.ofReal_mul,hi]
  · simp [hij]

theorem occupation_scale_square (mass : n → ℝ) (h : ∀ i, 0 ≤ mass i) :
    occupationScale mass * occupationScale mass = diagonal (fun i => (mass i : ℂ)) := by
  rw [occupationScale,Matrix.diagonal_mul_diagonal']
  ext i j
  by_cases hij : i=j
  · subst j
    simp [← Complex.ofReal_mul,Real.mul_self_sqrt (h i)]
  · simp [hij]

/-- Each word lies in one occupation class. Its indicator columns
are orthogonal and have squared norm equal to the class size. -/
theorem occupation_indicator_gram (grade : m → n) :
    let C : Matrix m n ℂ := Matrix.of fun x i => if grade x=i then 1 else 0
    Cᴴ*C=diagonal (fun i => (Fintype.card {x : m // grade x=i} : ℂ)) := by
  classical
  dsimp only
  ext i j
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter,
      Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : grade x=i <;> simp [Matrix.conjTranspose_apply,hx]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : grade x=i
    · simp [Matrix.conjTranspose_apply,hx,h]
    · simp [Matrix.conjTranspose_apply,hx]

/-- A positive diagonal change of coordinates preserves
positive semidefiniteness of the whole Hermitian form. -/
theorem occupation_normalization_psd_iff (H : Matrix n n ℂ)
    (mass : n → ℝ) (h : ∀ i, 0 < mass i) :
    (occupationInvScale mass * H * occupationInvScale mass).PosSemidef ↔
      H.PosSemidef := by
  constructor
  · intro hp
    have hh := hp.conjTranspose_mul_mul_same (occupationScale mass)
    rw [(occupation_scale_hermitian mass).eq] at hh
    have he :
        occupationScale mass * (occupationInvScale mass * H * occupationInvScale mass) *
          occupationScale mass = H := by
      calc
        occupationScale mass * (occupationInvScale mass * H * occupationInvScale mass) *
            occupationScale mass =
          (occupationScale mass * occupationInvScale mass) * H *
            (occupationInvScale mass * occupationScale mass) := by
          simp only [Matrix.mul_assoc]
        _ = H := by simp [occupation_scale_inverse mass h,occupation_inverse_scale mass h]
    rwa [he] at hh
  · intro hp
    simpa only [(occupation_inv_scale_hermitian mass).eq] using
      hp.conjTranspose_mul_mul_same (occupationInvScale mass)

/-- Normalizing the occupation columns gives an isometry whenever
the unnormalized Gram matrix is the diagonal of their word counts. -/
theorem normalized_occupation_isometry
    (C : Matrix m n ℂ) (mass : n → ℝ) (h : ∀ i, 0 < mass i)
    (hGram : Cᴴ*C=diagonal (fun i => (mass i : ℂ))) :
    (C * occupationInvScale mass)ᴴ * (C * occupationInvScale mass) = 1 := by
  have hS := occupation_scale_inverse mass h
  have hI := occupation_inverse_scale mass h
  rw [Matrix.conjTranspose_mul,(occupation_inv_scale_hermitian mass).eq,
    Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hGram,
    ← occupation_scale_square mass (fun i => (h i).le)]
  simp only [Matrix.mul_assoc,hS,Matrix.mul_one,hI]

/-- A form compressed in normalized coordinates gives exactly the
same quadratic test when its columns are transported from the
integer occupation coordinates. -/
theorem normalized_occupation_compression
    (H : Matrix n n ℂ) (B : Matrix n k ℂ)
    (mass : n → ℝ) (h : ∀ i, 0 < mass i) :
    (occupationScale mass * B)ᴴ *
        (occupationInvScale mass * H * occupationInvScale mass) *
        (occupationScale mass * B) = Bᴴ * H * B := by
  have hS := occupation_scale_inverse mass h
  have hI := occupation_inverse_scale mass h
  rw [Matrix.conjTranspose_mul,(occupation_scale_hermitian mass).eq]
  calc
    _ = Bᴴ * ((occupationScale mass * occupationInvScale mass) * H *
        (occupationInvScale mass * occupationScale mass)) * B := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp [hS,hI]

/-- Both an action and its adjoint must preserve the occupation
range. Their intertwining equations transfer the commutator of a
physical form to the normalized compressed form. -/
theorem compressed_form_commutes
    (C : Matrix m n ℂ) (D T : Matrix m m ℂ) (R : Matrix n n ℂ)
    (hcomm : D*T=T*D) (hT : T*C=C*R) (hTstar : Tᴴ*C=C*Rᴴ) :
    (Cᴴ*D*C)*R=R*(Cᴴ*D*C) := by
  have hLeft : Cᴴ*T=R*Cᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hTstar
  calc
    _ = Cᴴ*(D*(C*R)) := by simp only [Matrix.mul_assoc]
    _ = Cᴴ*((D*T)*C) := by rw [← hT,Matrix.mul_assoc D]
    _ = (Cᴴ*T)*D*C := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hLeft]; simp only [Matrix.mul_assoc]

/-- For a usable integer occupation operator, conjugate the action
by the inverse of the change used for the form. -/
theorem normalized_occupation_action
    (C : Matrix m n ℂ) (T : Matrix m m ℂ) (R : Matrix n n ℂ)
    (mass : n → ℝ) (h : ∀ i, 0 < mass i) (hT : T*C=C*R) :
    T*(C*occupationInvScale mass) =
      (C*occupationInvScale mass)*(occupationScale mass*R*occupationInvScale mass) := by
  calc
    _ = (C*R)*occupationInvScale mass := by rw [← Matrix.mul_assoc,hT]
    _ = (C*(occupationInvScale mass*occupationScale mass))*R*occupationInvScale mass := by
      rw [occupation_inverse_scale mass h,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end WernerNPT.Tabia
