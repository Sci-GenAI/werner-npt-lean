import WernerNPT.TabiaDiagramCovariance
import Mathlib.Analysis.Complex.Basic

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

/-- The canonical matched input vector is fixed by the mixed
action of an input generator and its dual. -/
theorem diagram_bell_anchor_infinitesimal {m R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) :
    (((1 : Matrix m m R) ⊗ₖ A)-(Aᵀ ⊗ₖ (1 : Matrix m m R))) *ᵥ
        (fun p : m × m => if p.1=p.2 then 1 else 0) = 0 := by
  classical
  funext p
  rw [Matrix.sub_mulVec]
  apply sub_eq_zero.mpr
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.transpose_apply, Matrix.one_apply]
  simp only [ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero]
  simp [Matrix.one_apply,ite_mul,mul_ite]

/-- A column for each output index, with a common input anchor. -/
def tensorAnchorColumns {m n R : Type*} [DecidableEq n] [Zero R] (u : m → R) :
    Matrix (m × n) n R :=
  Matrix.of fun i j => if i.2=j then u i.1 else 0

/-- On anchored columns the input generator vanishes, and the
remaining physical action is the output generator. -/
theorem diagram_anchor_columns_intertwine {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix n n R) (u : m → R) (hu : A *ᵥ u=0) :
    ((A ⊗ₖ (1 : Matrix n n R)) + ((1 : Matrix m m R) ⊗ₖ B)) * tensorAnchorColumns u =
      tensorAnchorColumns u * B := by
  classical
  ext i j
  rw [Matrix.add_mul,Matrix.add_apply]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    tensorAnchorColumns,Matrix.of_apply,ite_mul,mul_ite,mul_one,one_mul,zero_mul,mul_zero]
  by_cases hij : i.2=j
  · subst j
    have hz : ∑ a, A i.1 a*u a=0 := congrFun hu i.1
    simp [hz,Matrix.one_apply,ite_mul,mul_ite,mul_comm]
  · simp [hij,Matrix.one_apply,ite_mul,mul_ite,mul_comm]

/-- If a physical generator and its adjoint preserve the range of
the anchor columns with the corresponding output actions, its
positive anchor completion commutes with the generator. -/
theorem diagram_anchor_completion_commutes {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m m ℂ) (L : Matrix n n ℂ) (V : Matrix m n ℂ)
    (hT : T*V=V*L) (hAdj : Tᴴ*V=V*Lᴴ) :
    T*(V*Vᴴ)=(V*Vᴴ)*T := by
  have hLeft : Vᴴ*T=L*Vᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hAdj
  rw [← Matrix.mul_assoc T,hT,Matrix.mul_assoc V Vᴴ,hLeft,Matrix.mul_assoc V L]

end WernerNPT.Tabia
