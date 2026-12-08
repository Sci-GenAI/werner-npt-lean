import WernerNPT.TabiaExactAnchorProbes
import WernerNPT.TabiaAnchorDenseTable

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem singleton_left_bilinear {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (r : α) (u : α → ℤ) :
    (∑ i : α, ∑ j : α, occupationSparseColumn [(r,1)] i * M i j * u j) =
      (M *ᵥ u) r := by
  have h (i : α) : (∑ j : α, occupationSparseColumn [(r,1)] i * M i j * u j) =
      if r=i then ∑ j : α, M r j*u j else 0 := by
    by_cases he : r=i
    · subst i
      simp [occupationSparseColumn]
    · simp [occupationSparseColumn,he]
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.mulVec,dotProduct]

private def weightedIntegerMatrix {m δ : Type*} [Fintype δ]
    (A : δ → Matrix m m ℕ) (q : δ → ℤ) : Matrix m m ℤ :=
  Matrix.of fun i j => ∑ d, q d * (A d i j : ℤ)

private theorem combined_weighted_matvec {m δ : Type*} [Fintype m] [Fintype δ]
    (A : δ → Matrix m m ℕ) (q t : δ → ℤ) (v : m → ℤ) (i : m) :
    ((weightedIntegerMatrix A q+weightedIntegerMatrix A t) *ᵥ v) i =
      ∑ d, (q d+t d)*((((A d).map fun x : ℕ => (x : ℤ)) *ᵥ v) i) := by
  simp only [weightedIntegerMatrix,Matrix.mulVec,dotProduct,Matrix.add_apply,Matrix.of_apply,
    Matrix.map_apply,← Finset.sum_add_distrib,← add_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum]

theorem tabia_core_anchor_matvec_eq_sum (r : TabiaCoreBasis) (c : Fin 2) :
    ((tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ occupationSparseColumn (tabiaProbeAnchorColumn c)) r =
      ∑ d : TabiaDiagram, (tabiaDefectNumerator d+tabiaCrossNumerator d) *
        diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
          tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn [(r,1)])
          (occupationSparseColumn (tabiaProbeAnchorColumn c)) := by
  calc
    _ = ∑ d : TabiaDiagram, (tabiaDefectNumerator d+tabiaCrossNumerator d) *
          (((tabiaCoreDiagram d).map (fun x : ℕ => (x : ℤ))) *ᵥ
            occupationSparseColumn (tabiaProbeAnchorColumn c)) r :=
      combined_weighted_matvec tabiaCoreDiagram tabiaDefectNumerator tabiaCrossNumerator
        (occupationSparseColumn (tabiaProbeAnchorColumn c)) r
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      exact congrArg (fun z : ℤ => (tabiaDefectNumerator d+tabiaCrossNumerator d)*z)
        (singleton_left_bilinear ((tabiaCoreDiagram d).map (fun x : ℕ => (x : ℤ)))
          r (occupationSparseColumn (tabiaProbeAnchorColumn c))).symm

/-- Once the diagram entries have been matched, the verified
arithmetic table yields the actual balanced-sector anchor equation. -/
theorem tabia_balanced_anchor_equation_of_table
    (physical : ∀ (d : TabiaDiagram) (c : Fin 2) (i : Fin 716),
      diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn [(tabiaBalancedCore i,1)])
        (occupationSparseColumn (tabiaProbeAnchorColumn c)) = tabiaAnchorTableEntry c i d)
    (c : Fin 2) (i : Fin 716) :
    ((tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ occupationSparseColumn (tabiaProbeAnchorColumn c))
      (tabiaBalancedCore i) = 0 := by
  rw [tabia_core_anchor_matvec_eq_sum]
  simp only [physical,tabia_anchor_table_dense_weighted_zero]

end WernerNPT.Tabia
