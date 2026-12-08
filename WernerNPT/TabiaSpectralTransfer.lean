import WernerNPT.TabiaHighestWeightTransfer
import Mathlib.Analysis.Matrix.PosDef

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- It suffices to test one nonzero representative of every Hermitian
eigenspace. -/
theorem posSemidef_of_eigenvector_tests {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (hTest : ∀ l : ℝ, (∃ v : m → ℂ, v ≠ 0 ∧ H *ᵥ v = l • v) →
      ∃ v : m → ℂ, v ≠ 0 ∧ H *ᵥ v = l • v ∧
        0 ≤ (dotProduct (star v) (H *ᵥ v)).re) : H.PosSemidef := by
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro j
  have hx : (fun i => hH.eigenvectorBasis j i) ≠ (0 : m → ℂ) :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero j)
  obtain ⟨v,hv,he,hp⟩ := hTest (hH.eigenvalues j) ⟨_,hx,hH.mulVec_eigenvectorBasis j⟩
  have hn : 0 < (dotProduct (star v) v).re := by
    have h := (Matrix.PosDef.one (n := m) (R := ℂ)).dotProduct_mulVec_pos hv
    rw [Matrix.one_mulVec] at h
    exact (Complex.pos_iff.mp h).1
  rw [he,dotProduct_smul] at hp
  have hmul : 0 ≤ hH.eigenvalues j * (dotProduct (star v) v).re := by
    simpa [Complex.real_smul,Complex.mul_re] using hp
  exact nonneg_of_mul_nonneg_left hmul hn

/-- Positive tests on the joint raising kernels imply the full Choi
matrix is positive when the weight projections and raising maps commute. -/
theorem posSemidef_of_highest_weight_tests {m W A : Type*}
    [Fintype m] [DecidableEq m] [Fintype W]
    (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (P : W → (m → ℂ) →ₗ[ℂ] (m → ℂ)) (raise : A → (m → ℂ) →ₗ[ℂ] (m → ℂ))
    (score : W → ℤ)
    (hSum : ∀ v : m → ℂ, (∑ w, P w v)=v)
    (hProj : ∀ w v, P w (P w v)=P w v)
    (hP : ∀ w v, H *ᵥ P w v=P w (H *ᵥ v))
    (hRaise : ∀ a v, H *ᵥ raise a v=raise a (H *ᵥ v))
    (hWeight : ∀ a i v, P i v=v → raise a v≠0 →
      ∃ j, score i < score j ∧ P j (raise a v)=raise a v)
    (hBlock : ∀ i v, P i v=v → (∀ a, raise a v=0) →
      0 ≤ (dotProduct (star v) (H *ᵥ v)).re) : H.PosSemidef := by
  let T : (m → ℂ) →ₗ[ℂ] (m → ℂ) :=
    { toFun := fun v => H *ᵥ v
      map_add' := Matrix.mulVec_add H
      map_smul' := fun s v => Matrix.mulVec_smul H s v }
  apply posSemidef_of_eigenvector_tests H hH
  intro l ⟨v,hv,he⟩
  have he' : T v=(l : ℂ) • v := by
    simpa [T,Complex.real_smul] using he
  obtain ⟨i,w,hw,hwE,hwP,hwA⟩ :=
    exists_highest_weight_eigenvector T P raise score hSum hProj hP hRaise hWeight _ v hv he'
  refine ⟨w,hw,?_,hBlock i w hwP hwA⟩
  simpa [T,Complex.real_smul] using hwE

end WernerNPT.Tabia
