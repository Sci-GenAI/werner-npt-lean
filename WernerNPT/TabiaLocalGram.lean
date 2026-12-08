import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Module

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

/-- Sum of weighted rank-one terms arising from occupation vectors
with one fewer particle. -/
noncomputable def occupationGram {r m : Type*} [Fintype r]
    (w : r → ℝ) (v : r → m → ℂ) : Matrix m m ℂ :=
  ∑ i, w i • Matrix.vecMulVec (v i) (star (v i))

theorem occupation_gram_psd {r m : Type*} [Fintype r] [Finite m]
    (w : r → ℝ) (v : r → m → ℂ) (hw : ∀ i, 0 ≤ w i) :
    (occupationGram w v).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun i _ => (Matrix.posSemidef_vecMulVec_self_star _).smul (hw i)

/-- The unnormalized identity part of the local Choi matrix has at
least one unit on every occupation number. -/
theorem occupation_diagonal_floor {m : Type*} [DecidableEq m]
    (w : m → ℝ) (hw : ∀ i, 1 ≤ w i) :
    (Matrix.diagonal (fun i => (w i : ℂ)) - 1 : Matrix m m ℂ).PosSemidef := by
  have h : (Matrix.diagonal (fun i => (w i : ℂ)) - 1 : Matrix m m ℂ) =
      Matrix.diagonal (fun i => ((w i-1 : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,hij]
  rw [h]
  exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (hw i))

/-- Alice's occupation Gram term adds to the strictly positive
diagonal part. Bob's partial transpose is represented using a weighted
graph Laplacian, giving a positive common floor for both flags. -/
theorem occupation_local_choi_floors {m : Type*} [DecidableEq m]
    (D A L : Matrix m m ℂ) (b c : ℝ)
    (hb0 : b ≤ 0) (hb1 : -1 ≤ b) (hc : 0 ≤ c)
    (hD : (D-1).PosSemidef) (hA : A.PosSemidef) (hL : L.PosSemidef) :
    (D+c • A-(1+b) • (1 : Matrix m m ℂ)).PosSemidef ∧
      (D+b • (D-L)-(1+b) • (1 : Matrix m m ℂ)).PosSemidef := by
  constructor
  · have h := (hD.add (hA.smul hc)).add (Matrix.PosSemidef.one.smul (neg_nonneg.mpr hb0))
    convert h using 1
    module
  · have h := (hD.smul (by linarith only [hb1] : 0 ≤ 1+b)).add (hL.smul (neg_nonneg.mpr hb0))
    convert h using 1
    module

end WernerNPT.Tabia
