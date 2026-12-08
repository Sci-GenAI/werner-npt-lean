import WernerNPT.TabiaSparseOccupationMoment

open scoped BigOperators

namespace WernerNPT.Tabia

private theorem sum_sparse_column_mul {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (u : List (m × R)) (f : m → R) :
    (∑ i, occupationSparseColumn u i * f i) =
      (u.map fun p => p.2 * f p.1).sum := by
  induction u with
  | nil => simp [occupationSparseColumn]
  | cons a u ih =>
    change (∑ i, ((if a.1=i then a.2 else 0)+occupationSparseColumn u i) * f i) =
      a.2 * f a.1 + (u.map fun p => p.2 * f p.1).sum
    simp only [add_mul,Finset.sum_add_distrib,ih,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- For a diagram with an explicit entry formula, the contraction can
be verified using only the finite lists of nonzero test coefficients. -/
theorem sparse_matrix_contraction {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (u v : List (m × R)) :
    (∑ i, ∑ j, occupationSparseColumn u i * A i j * occupationSparseColumn v j) =
      (u.map fun p =>
        p.2 * (v.map fun q => q.2 * A p.1 q.1).sum).sum := by
  calc
    _ = ∑ i, occupationSparseColumn u i * ∑ j, occupationSparseColumn v j * A i j := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc,mul_comm (A i j) (occupationSparseColumn v j)]
    _ = _ := by
      simp only [sum_sparse_column_mul]

theorem sparse_matrix_left_sum {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (u : List (m × R)) (v : m → R) :
    (∑ i, ∑ j, occupationSparseColumn u i * A i j * v j) =
      (u.map fun p => p.2 * ∑ j, A p.1 j * v j).sum := by
  simp_rw [mul_assoc,← Finset.mul_sum]
  exact sum_sparse_column_mul u (fun i => ∑ j, A i j*v j)

theorem sparse_matrix_single_row {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (r : m) (v : m → R) :
    (∑ i, ∑ j, occupationSparseColumn [(r,1)] i * A i j * v j) = ∑ j, A r j * v j := by
  rw [sparse_matrix_left_sum]
  simp

end WernerNPT.Tabia
