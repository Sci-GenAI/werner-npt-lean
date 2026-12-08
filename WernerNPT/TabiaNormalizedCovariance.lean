import WernerNPT.TabiaOccupationMetric

open Matrix

namespace WernerNPT.Tabia

/-- In normalized occupation coordinates, the action of the adjoint
physical generator is the adjoint of the induced action. -/
theorem normalized_occupation_action_adjoint {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (T : Matrix m m ℂ) (R S : Matrix n n ℂ)
    (mass : n → ℝ) (hMass : ∀ i, 0 < mass i)
    (hGram : Cᴴ*C=diagonal (fun i => (mass i : ℂ)))
    (hT : T*C=C*R) (hTstar : Tᴴ*C=C*S) :
    occupationScale mass*S*occupationInvScale mass =
      (occupationScale mass*R*occupationInvScale mass)ᴴ := by
  let Q := C*occupationInvScale mass
  let A := occupationScale mass*R*occupationInvScale mass
  let B := occupationScale mass*S*occupationInvScale mass
  have hQ : Qᴴ*Q=1 := normalized_occupation_isometry C mass hMass hGram
  have hA : T*Q=Q*A := normalized_occupation_action C T R mass hMass hT
  have hB : Tᴴ*Q=Q*B := normalized_occupation_action C Tᴴ S mass hMass hTstar
  have ht' : Qᴴ*T*Q=A := by rw [Matrix.mul_assoc,hA,← Matrix.mul_assoc,hQ,Matrix.one_mul]
  have hs' : Qᴴ*Tᴴ*Q=B := by rw [Matrix.mul_assoc,hB,← Matrix.mul_assoc,hQ,Matrix.one_mul]
  have hAdj := congrArg Matrix.conjTranspose ht'
  simpa only [A,B,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,hs'] using hAdj

/-- Commutation with the raw physical generator descends to the
normalized occupation form when both generator actions intertwine. -/
theorem tabia_normalized_occupation_commutes {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (D T : Matrix m m ℂ) (R S : Matrix n n ℂ)
    (mass : n → ℝ) (hMass : ∀ i, 0 < mass i)
    (hGram : Cᴴ*C=diagonal (fun i => (mass i : ℂ)))
    (hDT : D*T=T*D) (hT : T*C=C*R) (hTstar : Tᴴ*C=C*S) :
    let H := occupationInvScale mass*(Cᴴ*D*C)*occupationInvScale mass
    let A := occupationScale mass*R*occupationInvScale mass
    H*A=A*H := by
  let Q := C*occupationInvScale mass
  let A := occupationScale mass*R*occupationInvScale mass
  have hAction : T*Q=Q*A := normalized_occupation_action C T R mass hMass hT
  have hActionAdj : Tᴴ*Q=Q*Aᴴ := by
    have h := normalized_occupation_action C Tᴴ S mass hMass hTstar
    rw [normalized_occupation_action_adjoint C T R S mass hMass hGram hT hTstar] at h
    exact h
  have h := compressed_form_commutes Q D T A hDT hAction hActionAdj
  have hForm : Qᴴ*D*Q = occupationInvScale mass*(Cᴴ*D*C)*occupationInvScale mass := by
    simp only [Q,Matrix.conjTranspose_mul,(occupation_inv_scale_hermitian mass).eq,Matrix.mul_assoc]
  rw [hForm] at h
  exact h

end WernerNPT.Tabia
