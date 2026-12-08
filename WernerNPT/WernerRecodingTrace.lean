import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerNPT

/-- A signed diagonal test in any basis is bounded by the trace of
a positive matrix that dominates both signs of the tested matrix. -/
theorem werner_signed_trace_sandwich {ι : Type*} [Fintype ι]
    (X U : Matrix ι ι ℂ) (hplus : (U + X).PosSemidef)
    (hminus : (U - X).PosSemidef) (s : ι → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    (∑ i, s i * (X i i).re) ≤ U.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := (Complex.nonneg_iff.mp (hplus.diag_nonneg (i := i))).1
  have hm := (Complex.nonneg_iff.mp (hminus.diag_nonneg (i := i))).1
  simp only [Matrix.add_apply, Matrix.sub_apply, Complex.add_re, Complex.sub_re] at hp hm
  calc
    s i * (X i i).re ≤ |s i * (X i i).re| := le_abs_self _
    _ = |s i| * |(X i i).re| := abs_mul _ _
    _ ≤ |(X i i).re| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)
    _ ≤ (U i i).re := abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩

/-- The signed trace estimate also holds after a rectangular
congruence, including a change of basis after the local filter. -/
theorem werner_filtered_signed_trace_sandwich {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X U : Matrix ι ι ℂ) (V : Matrix κ ι ℂ)
    (hplus : (U + X).PosSemidef) (hminus : (U - X).PosSemidef)
    (s : κ → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    (∑ i, s i * ((V * X * Vᴴ) i i).re) ≤ (V * U * Vᴴ).trace.re := by
  apply werner_signed_trace_sandwich _ _ _ _ s hs
  · simpa only [Matrix.mul_add, Matrix.add_mul] using hplus.mul_mul_conjTranspose_same V
  · simpa only [Matrix.mul_sub, Matrix.sub_mul] using hminus.mul_mul_conjTranspose_same V

/-- Partial transpose on the second factor of a rectangular
bipartite index type with arbitrary local dimensions. -/
def wernerRecodingBobTranspose {α β : Type*} (X : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun a b => X (a.1,b.2) (b.1,a.2)

/-- The product-filter trace comparison moves the partial transpose
from the kernel to the filter's product Gram matrix. -/
theorem werner_recoding_transpose_trace_pair {α β : Type*} [Fintype α] [Fintype β]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    ((wernerRecodingBobTranspose X) * Y).trace =
      (X * (wernerRecodingBobTranspose Y)).trace := by
  let swapBob : ((α × β) × (α × β)) ≃ ((α × β) × (α × β)) :=
    { toFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      invFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc
    _ = ∑ p : (α × β) × (α × β), wernerRecodingBobTranspose X p.1 p.2 * Y p.2 p.1 :=
      (Fintype.sum_prod_type (fun p : (α × β) × (α × β) =>
        wernerRecodingBobTranspose X p.1 p.2 * Y p.2 p.1)).symm
    _ = ∑ p : (α × β) × (α × β), X p.1 p.2 * wernerRecodingBobTranspose Y p.2 p.1 := by
      apply Fintype.sum_equiv swapBob
      intro p
      rfl
    _ = _ := Fintype.sum_prod_type (fun p : (α × β) × (α × β) =>
      X p.1 p.2 * wernerRecodingBobTranspose Y p.2 p.1)

/-- Partial transpose on a two-dimensional logical row factor. -/
def wernerQubitRowTranspose {β : Type*} (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  Matrix.of fun p q => X (q.1,p.2) (p.1,q.2)

/-- The Bob marginal lifted to both components of a logical qubit. -/
def wernerQubitLiftMarginal {β : Type*} (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then X (0,p.2) (0,q.2) + X (1,p.2) (1,q.2) else 0

/-- The qubit reduction map applied on the row side. -/
def wernerQubitReduction {β : Type*} (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  wernerQubitLiftMarginal X - X

private def wernerQubitFlip (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private def wernerQubitSign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

private def wernerQubitSpinSwap {β : Type*} [DecidableEq β] :
    Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  Matrix.of fun p q => if q = (wernerQubitFlip p.1,p.2) then wernerQubitSign p.1 else 0

private theorem werner_qubit_spin_swap_entry {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (p q : Fin 2 × β) :
    ((wernerQubitSpinSwap * X * wernerQubitSpinSwapᴴ) :
      Matrix (Fin 2 × β) (Fin 2 × β) ℂ) p q =
      wernerQubitSign p.1 * X (wernerQubitFlip p.1,p.2) (wernerQubitFlip q.1,q.2) *
        wernerQubitSign q.1 := by
  have hleft (u v : Fin 2 × β) :
      ((wernerQubitSpinSwap * X) : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) u v =
        wernerQubitSign u.1 * X (wernerQubitFlip u.1,u.2) v := by
    rw [Matrix.mul_apply]
    simp [wernerQubitSpinSwap, ite_mul]
  have hright (u v : Fin 2 × β) :
      (wernerQubitSpinSwapᴴ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) u v =
        if u = (wernerQubitFlip v.1,v.2) then wernerQubitSign v.1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases h : u = (wernerQubitFlip v.1,v.2) <;> by_cases hv : v.1 = 0 <;>
      simp [wernerQubitSpinSwap, wernerQubitSign, h, hv]
  rw [Matrix.mul_apply]
  simp_rw [hleft, hright, mul_ite, mul_zero]
  simp

private theorem werner_qubit_spin_swap_involution {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    wernerQubitSpinSwap * (wernerQubitSpinSwap * X * wernerQubitSpinSwapᴴ) *
        wernerQubitSpinSwapᴴ = X := by
  ext p q
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  rw [werner_qubit_spin_swap_entry, werner_qubit_spin_swap_entry]
  fin_cases i <;> fin_cases j <;> simp [wernerQubitFlip, wernerQubitSign]

private theorem werner_qubit_spin_swap_row_transpose {β : Type*} [Fintype β]
    [DecidableEq β] (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    wernerQubitSpinSwap * wernerQubitRowTranspose X * wernerQubitSpinSwapᴴ =
      wernerQubitReduction X := by
  ext p q
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  rw [werner_qubit_spin_swap_entry]
  fin_cases i <;> fin_cases j <;>
    simp [wernerQubitFlip, wernerQubitSign, wernerQubitRowTranspose, wernerQubitReduction,
      wernerQubitLiftMarginal]

/-- With a logical qubit on the row side, partial-transpose positivity
is equivalent to domination by the lifted row marginal. -/
theorem werner_qubit_reduction_iff_row_transpose {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    (wernerQubitReduction X).PosSemidef ↔ (wernerQubitRowTranspose X).PosSemidef := by
  rw [← werner_qubit_spin_swap_row_transpose]
  constructor
  · intro h
    have h' := h.mul_mul_conjTranspose_same (wernerQubitSpinSwap (β := β))
    rwa [werner_qubit_spin_swap_involution] at h'
  · intro h
    exact h.mul_mul_conjTranspose_same _

/-- The basis-fixed physical compression before partial transpose can
be tested directly by its row-marginal reduction. -/
theorem werner_qubit_reduction_iff_bob_transpose {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    (wernerQubitReduction X).PosSemidef ↔ (wernerRecodingBobTranspose X).PosSemidef := by
  rw [werner_qubit_reduction_iff_row_transpose]
  have h : (wernerQubitRowTranspose X).transpose = wernerRecodingBobTranspose X := rfl
  rw [← h]
  constructor
  · exact Matrix.PosSemidef.transpose
  · intro hp
    simpa only [Matrix.transpose_transpose] using hp.transpose

private def wernerQubitDiagonalPhase {β : Type*} [DecidableEq β] :
    Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  Matrix.diagonal fun p => wernerQubitSign p.1

private theorem werner_qubit_diagonal_phase_entry {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (p q : Fin 2 × β) :
    ((wernerQubitDiagonalPhase * X * wernerQubitDiagonalPhaseᴴ) :
      Matrix (Fin 2 × β) (Fin 2 × β) ℂ) p q =
        wernerQubitSign p.1 * X p q * wernerQubitSign q.1 := by
  have hsign (i : Fin 2) : star (wernerQubitSign i) = wernerQubitSign i := by
    fin_cases i <;> simp [wernerQubitSign]
  simp [wernerQubitDiagonalPhase, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, hsign]

/-- The universal qubit marginal bound decomposes into the three
nonidentity Pauli conjugations. -/
theorem werner_qubit_twice_marginal_psd {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (hX : X.PosSemidef) :
    ((2 : ℝ) • wernerQubitLiftMarginal X - X).PosSemidef := by
  let J : Matrix (Fin 2 × β) (Fin 2 × β) ℂ := wernerQubitSpinSwap
  let U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ := wernerQubitDiagonalPhase
  have he : (2 : ℝ) • wernerQubitLiftMarginal X - X =
      U * X * Uᴴ + J * X * Jᴴ + U * (J * X * Jᴴ) * Uᴴ := by
    ext p q
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    simp only [U, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      werner_qubit_spin_swap_entry, werner_qubit_diagonal_phase_entry]
    fin_cases i <;> fin_cases j <;>
      simp [wernerQubitFlip, wernerQubitSign, wernerQubitLiftMarginal] <;> ring
  rw [he]
  exact ((hX.mul_mul_conjTranspose_same U).add (hX.mul_mul_conjTranspose_same J)).add
    ((hX.mul_mul_conjTranspose_same J).mul_mul_conjTranspose_same U)

private theorem werner_qubit_lift_marginal_sub {β : Type*}
    (X S : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    wernerQubitLiftMarginal (X-S) =
      wernerQubitLiftMarginal X - wernerQubitLiftMarginal S := by
  ext p q
  by_cases h : p.1 = q.1
  · simp [wernerQubitLiftMarginal, h]
    ring
  · simp [wernerQubitLiftMarginal, h]

/-- A PPT component with a lower bound on its Bob marginal pays for
a uniform upper gap in the positive compressed spectrum. -/
theorem werner_qubit_ppt_component_gap {β : Type*} [Fintype β] [DecidableEq β]
    (X S : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (δ : ℝ)
    (hres : (X-S).PosSemidef) (hpt : (wernerRecodingBobTranspose S).PosSemidef)
    (hmargin : (wernerQubitLiftMarginal S - δ • wernerQubitLiftMarginal X).PosSemidef) :
    ((2-δ) • wernerQubitLiftMarginal X - X).PosSemidef := by
  have hs := (werner_qubit_reduction_iff_bob_transpose S).2 hpt
  change (wernerQubitLiftMarginal S - S).PosSemidef at hs
  have hp := ((werner_qubit_twice_marginal_psd (X-S) hres).add hs).add hmargin
  rw [werner_qubit_lift_marginal_sub] at hp
  convert hp using 1
  ext p q
  simp [Complex.real_smul]
  ring

open scoped MatrixOrder in
private theorem werner_psd_trace_product_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X*Y).trace.re := by
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  have hg := (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same G).trace_nonneg).1
  rw [hG, Matrix.star_eq_conjTranspose, ← mul_assoc, Matrix.trace_mul_comm (X*Gᴴ) G,
    ← mul_assoc]
  exact hg

/-- A positive dual test whose partial transpose dominates the identity
bounds the trace of every dominated PPT component. -/
theorem werner_ppt_component_trace_dual {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (W S D : Matrix (α × β) (α × β) ℂ)
    (hdom : (W-S).PosSemidef) (hP : (wernerRecodingBobTranspose S).PosSemidef)
    (hD : D.PosSemidef) (hgap : (wernerRecodingBobTranspose D - 1).PosSemidef) :
    S.trace.re ≤ (W*D).trace.re := by
  have hd := werner_psd_trace_product_nonneg _ _ hdom hD
  have hp := werner_psd_trace_product_nonneg _ _ hP hgap
  have hpEq : ((wernerRecodingBobTranspose S) * (wernerRecodingBobTranspose D)).trace =
      (S*D).trace := werner_recoding_transpose_trace_pair S _
  have ht : (wernerRecodingBobTranspose S).trace = S.trace := rfl
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, hpEq, ht] at hp
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hd
  linarith only [hp, hd]

/-- The PPT component that matches the symmetric swap eigenvalue
has the same trace as the optimal positive dual test. -/
theorem werner_ppt_weight_factor (γ : ℝ) :
    8*(1-γ/2) = (8-γ)-3*γ := by ring

/-- Twirling an open qutrit pair bounds the lost success trace in
the PPT substitution by the smaller-copy conditional fidelity. -/
theorem werner_ppt_retained_success_floor (γ w f : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hw : 0 ≤ w) (hf : 0 ≤ f)
    (hcap : 2*w ≤ f*(3-w)) :
    1-9*γ*f/(4-2*γ+(8+5*γ)*f) ≤
      (2-γ)*(1+w)/(2-γ+2*(1+γ)*w) := by
  have hlocal : 0 < 2-γ := by linarith
  have hD : 0 < 2-γ+2*(1+γ)*w := by positivity
  have hD' : 0 < 4-2*γ+(8+5*γ)*f := by
    have h : 0 < 4-2*γ := by linarith
    positivity
  have hscaled := mul_nonneg
    (mul_nonneg (show 0 ≤ 3*γ by positivity) hlocal.le)
    (sub_nonneg.mpr hcap)
  have hfrac : 3*γ*w/(2-γ+2*(1+γ)*w) ≤ 9*γ*f/(4-2*γ+(8+5*γ)*f) := by
    apply (div_le_div_iff₀ hD hD').2
    nlinarith only [hscaled]
  calc
    _ ≤ 1-3*γ*w/(2-γ+2*(1+γ)*w) := sub_le_sub_left hfrac _
    _ = _ := by
      field_simp [hD.ne']
      ring

/-- At a first violating copy count the preceding fidelity is one
half, fixing the sharp substitution constant in the scalar bound. -/
theorem werner_ppt_first_fidelity_step (γ : ℝ) (hγ : 0 ≤ γ) :
    1-(1-9*γ*(1/2)/(4-2*γ+(8+5*γ)*(1/2)))/2 =
      1/2+9*γ/(2*(16+γ)) := by
  rw [show 4-2*γ+(8+5*γ)*(1/2) = (16+γ)/2 by ring]
  have hD : 16+γ ≠ 0 := by positivity
  field_simp [hD]
  ring

/-- One-hot markers and their complements on a single block of site labels. -/
def wernerOrbitMarker {G : Type*} [DecidableEq G] (side : Bool) (g i : G) : Bool :=
  if i = g then !side else side

/-- Permuting the site labels implements the same permutation on
the one-hot markers and their complements. -/
theorem werner_orbit_marker_permute {G : Type*} [DecidableEq G]
    (π : G ≃ G) (side : Bool) (g i : G) :
    wernerOrbitMarker side (π g) (π i) = wernerOrbitMarker side g i := by
  simp [wernerOrbitMarker]

/-- Matched opposite markers disagree everywhere. Unmatched opposite
markers agree exactly at the two distinguished labels. -/
theorem werner_orbit_marker_opposite_count {G : Type*} [Fintype G] [DecidableEq G]
    (g h : G) :
    (Finset.univ.filter fun i => wernerOrbitMarker false g i =
      wernerOrbitMarker true h i).card = if g = h then 0 else 2 := by
  by_cases hgh : g = h
  · subst h
    have he : (Finset.univ.filter fun i => wernerOrbitMarker false g i =
        wernerOrbitMarker true g i) = ∅ := by
      ext i
      by_cases hi : i = g <;> simp [wernerOrbitMarker, hi]
    simp [he]
  · have he : (Finset.univ.filter fun i => wernerOrbitMarker false g i =
        wernerOrbitMarker true h i) = ({g,h} : Finset G) := by
      ext i
      by_cases hi : i = g <;> by_cases hj : i = h <;>
        simp_all [wernerOrbitMarker]
    simp [he, hgh]

/-- Two distinct one-hot markers of the same side disagree at exactly
the two distinguished labels. -/
theorem werner_orbit_marker_same_distance {G : Type*} [Fintype G] [DecidableEq G]
    (side : Bool) (g h : G) (hgh : g ≠ h) :
    (Finset.univ.filter fun i => wernerOrbitMarker side g i ≠
      wernerOrbitMarker side h i).card = 2 := by
  have he : (Finset.univ.filter fun i => wernerOrbitMarker side g i ≠
      wernerOrbitMarker side h i) = ({g,h} : Finset G) := by
    ext i
    cases side <;> by_cases hi : i = g <;> by_cases hj : i = h <;>
      simp_all [wernerOrbitMarker]
  simp [he, hgh]

private def wernerBellPauliXSign : Fin 4 → ℂ := ![1,1,-1,-1]

private def wernerBellPauliZSign : Fin 4 → ℂ := ![1,-1,-1,1]

private def wernerBellTripletCycle : Fin 4 → Fin 4 := ![0,2,3,1]

/-- The two Pauli signs distinguish all four Bell states. Cycling the
three triplets then forces the exact logical Werner block. -/
theorem werner_bell_pauli_cycle_invariant (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hx : ∀ i j, wernerBellPauliXSign i * wernerBellPauliXSign j * M i j = M i j)
    (hz : ∀ i j, wernerBellPauliZSign i * wernerBellPauliZSign j * M i j = M i j)
    (hc : ∀ i j, M (wernerBellTripletCycle i) (wernerBellTripletCycle j) = M i j)
    (i j : Fin 4) :
    M i j = if i = j then (if i = 0 then M 0 0 else M 1 1) else 0 := by
  have h21 : M 2 2 = M 1 1 := by simpa [wernerBellTripletCycle] using hc 1 1
  have h32 : M 3 3 = M 2 2 := by simpa [wernerBellTripletCycle] using hc 2 2
  have h31 := h32.trans h21
  by_cases hij : i = j
  · subst j
    fin_cases i <;> simp [h21,h31]
  · simp only [ite_eq_right hij]
    have hs : wernerBellPauliXSign i * wernerBellPauliXSign j = -1 ∨
        wernerBellPauliZSign i * wernerBellPauliZSign j = -1 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | norm_num [wernerBellPauliXSign, wernerBellPauliZSign]
    rcases hs with hs | hs
    · have he := hx i j
      rw [hs] at he
      linear_combination (-1/2 : ℂ)*he
    · have he := hz i j
      rw [hs] at he
      linear_combination (-1/2 : ℂ)*he

/-- Uniform perturbations of the success trace and its singlet
numerator give a bound on the normalized fidelity. -/
theorem werner_orbit_fidelity_error (s f e d ε : ℝ) (hs : 0 < s)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hε : 0 ≤ ε) (hε' : ε < 1)
    (he : |e| ≤ ε*s) (hd : |d| ≤ ε*s) :
    |(s*f+e)/(s+d)-f| ≤ 2*ε/(1-ε) := by
  have ht : 0 < s*(1-ε) := mul_pos hs (sub_pos.mpr hε')
  have hb : s*(1-ε) ≤ s+d := by
    have h := (abs_le.mp hd).1
    linarith only [h]
  have hp := ht.trans_le hb
  have hval : (s*f+e)/(s+d)-f = (e-f*d)/(s+d) := by
    field_simp [hp.ne']
    ring
  have hnum : |e-f*d| ≤ 2*ε*s := by
    calc
      _ ≤ |e|+|f*d| := abs_sub _ _
      _ ≤ ε*s+ε*s := by
        rw [abs_mul, abs_of_nonneg hf]
        exact add_le_add he ((mul_le_of_le_one_left (abs_nonneg d) hf').trans hd)
      _ = _ := by ring
  rw [hval, abs_div, abs_of_pos hp]
  calc
    _ ≤ 2*ε*s/(s+d) := div_le_div_of_nonneg_right hnum hp.le
    _ ≤ 2*ε*s/(s*(1-ε)) :=
      div_le_div_of_nonneg_left (by positivity) ht hb
    _ = _ := by
      field_simp [hs.ne', (sub_pos.mpr hε').ne']

/-- Twelve repetitions keep the relative output error below one
part in 256 for the 48-marker binary tetrahedral construction. -/
theorem werner_orbit_twelve_repeat_budget :
    (47 : ℝ)*(2/3)^24 + 48^2*(1/2)^24 < 1/256 := by
  norm_num

private abbrev WernerPauliFive := Fin 32 × Fin 32

private def wernerPauliFiveAdd (p q : WernerPauliFive) : WernerPauliFive :=
  (⟨(Nat.xor p.1.val q.1.val) % 32, Nat.mod_lt _ (by decide)⟩,
   ⟨(Nat.xor p.2.val q.2.val) % 32, Nat.mod_lt _ (by decide)⟩)

private def wernerPauliFiveWeight (p : WernerPauliFive) : ℕ :=
  ((List.range 5).filter fun i => p.1.val.testBit i || p.2.val.testBit i).length

private def wernerPauliFiveCommutes (p q : WernerPauliFive) : Bool :=
  ((List.range 5).filter fun i =>
    (p.1.val.testBit i && q.2.val.testBit i) !=
      (p.2.val.testBit i && q.1.val.testBit i)).length % 2 == 0

private def wernerFiveStabilizerGenerator : Fin 4 → WernerPauliFive :=
  ![(9,6),(18,12),(5,24),(10,17)]

private def wernerFiveStabilizerLabels : List WernerPauliFive :=
  (List.finRange 16).map fun m => (List.finRange 4).foldl
    (fun a i => if m.val.testBit i.val then
      wernerPauliFiveAdd a (wernerFiveStabilizerGenerator i) else a) (0,0)

private def wernerFiveStabilizerCoset (p : WernerPauliFive) : List WernerPauliFive :=
  wernerFiveStabilizerLabels.map (wernerPauliFiveAdd p)

private def wernerFiveWeightHistogram (L : List WernerPauliFive) : List ℕ :=
  (List.range 6).map fun w => (L.filter fun p => wernerPauliFiveWeight p == w).length

private def wernerFiveNormalizerLabels : List WernerPauliFive :=
  ((List.finRange 32).flatMap fun x => (List.finRange 32).map fun z => (x,z)).filter
    fun p => (List.finRange 4).all fun i =>
      wernerPauliFiveCommutes p (wernerFiveStabilizerGenerator i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The independent commuting generators have even weight. Modulo
phase, the four indicated stabilizer cosets exhaust the normalizer. -/
theorem werner_five_qubit_normalizer :
    ((List.finRange 4).all fun i =>
      wernerPauliFiveWeight (wernerFiveStabilizerGenerator i) == 4 &&
      (List.finRange 4).all fun j => wernerPauliFiveCommutes
        (wernerFiveStabilizerGenerator i) (wernerFiveStabilizerGenerator j)) = true ∧
    wernerFiveStabilizerLabels.eraseDups.length = 16 ∧
    wernerFiveNormalizerLabels.length = 64 ∧
    let labels := ([(0,0),(31,0),(0,31),(31,31)] : List WernerPauliFive).flatMap
      wernerFiveStabilizerCoset
    labels.eraseDups.length = 64 ∧
    (labels.all fun p => wernerFiveNormalizerLabels.contains p) = true := by
  decide +kernel

/-- Exact weight enumerators for the accepted identity and the three
nonidentity logical Pauli classes of the five-qubit code. -/
theorem werner_five_qubit_coset_weights :
    wernerFiveWeightHistogram (wernerFiveStabilizerCoset (0,0)) = [1,0,0,0,15,0] ∧
    wernerFiveWeightHistogram (wernerFiveStabilizerCoset (31,0)) = [0,0,0,10,0,6] ∧
    wernerFiveWeightHistogram (wernerFiveStabilizerCoset (0,31)) = [0,0,0,10,0,6] ∧
    wernerFiveWeightHistogram (wernerFiveStabilizerCoset (31,31)) = [0,0,0,10,0,6] := by
  decide +kernel

/-- The per-triplet odds strictly decrease under the five-qubit
common compression whenever the input singlet fraction exceeds one half. -/
theorem werner_five_qubit_odds_contract (r : ℝ) (hr : 0 < r) (hr' : r < 1/3) :
    0 < (10*r^3+6*r^5)/(1+15*r^4) ∧ (10*r^3+6*r^5)/(1+15*r^4) < r := by
  have hd : 0 < 1+15*r^4 := by positivity
  refine ⟨div_pos (by positivity) hd, (div_lt_iff₀ hd).2 ?_⟩
  have h₁ : 0 < 1-r^2 := by
    nlinarith only [mul_pos (show 0 < 1-r by linarith) (show 0 < 1+r by linarith)]
  have h₂ : 0 < 1-9*r^2 := by
    nlinarith only [mul_pos (show 0 < 1-3*r by linarith) (show 0 < 1+3*r by linarith)]
  nlinarith only [mul_pos (mul_pos hr h₁) h₂]

private def wernerPauliFiveIdentityAt (p : WernerPauliFive) (i : Fin 5) : Bool :=
  !(p.1.val.testBit i.val || p.2.val.testBit i.val)

private def wernerFiveClassAvoids (p : WernerPauliFive) (i j : Fin 5) : Bool :=
  (wernerFiveStabilizerCoset p).any fun q =>
    wernerPauliFiveIdentityAt q i && wernerPauliFiveIdentityAt q j

/-- Both logical Pauli generators have representatives avoiding any
two erased blocks, including the case of just one erased block. -/
theorem werner_five_qubit_erasure_representatives :
    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      wernerFiveClassAvoids (31,0) i j && wernerFiveClassAvoids (0,31) i j) = true := by
  decide +kernel

/-- A parity imbalance under the tail weight, witnessed by a
local marginal, gives a bound on the full Werner singlet fraction. -/
theorem werner_weighted_marginal_fidelity_cap
    (p q A B l u Δ : ℝ) (hpq : p+q = 1)
    (hl : 0 < l) (hu : 0 < u) (hΔ : Δ^2 ≤ 4*p*q)
    (hA : l*p ≤ A) (hB : B ≤ u*q) (htrace : 0 < 3*A+B) :
    B/(3*A+B) ≤
      u*(1+Real.sqrt (1-Δ^2)) /
        (3*l*(1-Real.sqrt (1-Δ^2))+u*(1+Real.sqrt (1-Δ^2))) := by
  let r := Real.sqrt (1-Δ^2)
  have hparity : 4*p*q = 1-(p-q)^2 := by
    have hs := congrArg (fun x : ℝ => x^2) hpq
    nlinarith only [hs]
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r ≤ 1 := by
    change Real.sqrt (1-Δ^2) ≤ 1
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith only [sq_nonneg Δ])
      _ = _ := Real.sqrt_one
  have habs : |p-q| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith only [hΔ,hparity]
  have hlo : 1-r ≤ 2*p := by linarith only [hpq,(abs_le.mp habs).1]
  have hhi : 2*q ≤ 1+r := by linarith only [hpq,(abs_le.mp habs).1]
  have hlA : l*(1-r) ≤ 2*A := by
    nlinarith only [mul_le_mul_of_nonneg_left hlo hl.le,hA]
  have huB : 2*B ≤ u*(1+r) := by
    nlinarith only [mul_le_mul_of_nonneg_left hhi hu.le,hB]
  have hl₀ : 0 ≤ l*(1-r) := mul_nonneg hl.le (sub_nonneg.mpr hr₁)
  have hu₀ : 0 < u*(1+r) := mul_pos hu (by linarith only [hr₀])
  have hden : 0 < 3*l*(1-r)+u*(1+r) := by linarith only [hl₀,hu₀]
  change B/(3*A+B) ≤ u*(1+r)/(3*l*(1-r)+u*(1+r))
  apply (div_le_div_iff₀ htrace hden).2
  have hx := mul_le_mul_of_nonneg_right huB hl₀
  have hy := mul_le_mul_of_nonneg_left hlA hu₀.le
  nlinarith only [hx,hy]

/-- High singlet fidelity bounds every tail-weighted marginal
distinguishability without a denominator involving the success trace. -/
theorem werner_weighted_marginal_from_fidelity
    (p q A B l u Δ : ℝ) (hp : 0 ≤ p) (hq' : q ≤ 1)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hA : l*p ≤ A)
    (hB : B ≤ u*q) (hB₀ : 0 ≤ B) (hΔ : Δ^2 ≤ 4*p*q) :
    Δ^2*l*B ≤ 4*u*A := by
  have hD : Δ^2 ≤ 4*p := by
    nlinarith only [hΔ,mul_le_of_le_one_right hp hq']
  have hBu : B ≤ u := hB.trans (mul_le_of_le_one_right hu hq')
  have hAp : 0 ≤ A := (mul_nonneg hl hp).trans hA
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hl) hB₀
  have hprod' := mul_le_mul_of_nonneg_right hA hB₀
  have hprod'' := mul_le_mul_of_nonneg_left hBu hAp
  nlinarith only [hprod,hprod',hprod'']

/-- A bounded local operator has controlled norm in any positive
weight with specified lower and upper spectral bounds. -/
theorem werner_relative_congruence_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (l u m : ℝ)
    (hl : 0 < l) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hlo : (A-l • 1).PosSemidef) (hhi : (u • 1-A).PosSemidef)
    (hB : (m • 1-Bᴴ*B).PosSemidef) :
    ((u*m/l) • A-Bᴴ*A*B).PosSemidef := by
  have hx := hlo.smul (show 0 ≤ u*m/l by positivity)
  have hy := hB.smul hu
  have hz := hhi.conjTranspose_mul_mul_same B
  have hsum := (hx.add hy).add hz
  have hcoef : (u*m/l)*l = u*m := div_mul_cancel₀ _ hl.ne'
  have he :
      (u*m/l) • (A-l • 1) + u • (m • 1-Bᴴ*B) +
          Bᴴ*(u • 1-A)*B = (u*m/l) • A-Bᴴ*A*B := by
    simp only [smul_sub, smul_smul, hcoef, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    abel
  exact he ▸ hsum

/-- An operator that approximately maps a triplet to a singlet
pays a squared norm cost in the physical Werner metric. -/
theorem werner_logical_transfer_fidelity_cap (A B c e : ℝ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (_hc : 0 ≤ c) (he : e < 1) (htrace : 0 < 3*A+B)
    (htransfer : (1-e)*Real.sqrt B ≤ c*Real.sqrt A) :
    B/(3*A+B) ≤ c^2/(c^2+3*(1-e)^2) := by
  have he' : 0 < 1-e := sub_pos.mpr he
  have hD : 0 < c^2+3*(1-e)^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg c) (mul_pos (by norm_num) (pow_pos he' 2))
  have hsq := pow_le_pow_left₀ (mul_nonneg he'.le (Real.sqrt_nonneg B)) htransfer 2
  have hquad : (1-e)^2*B ≤ c^2*A := by
    simpa only [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] using hsq
  apply (div_le_div_iff₀ htrace hD).2
  nlinarith only [hquad]

/-- The angular cost of a logical Pauli, combined with the retained
physical sector bounds, gives a lower bound on the restricted norm. -/
theorem werner_restricted_transfer_obstruction {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (p : ι → ℝ) (g η q C : ℝ)
    (hg : 0 < g) (hη : 0 ≤ η) (hq : 0 < q)
    (hcard : (Fintype.card ι : ℝ) = 2*g)
    (hrow : ∀ c, p c ≤ (2*g)*(∑ a, M c a))
    (hcol : ∀ a, η*(∑ c, M c a) ≤ g*C^2*q)
    (hangle : 4*g/3 ≤ ∑ c, p c) :
    η/(3*g^2*q) ≤ C^2 := by
  have hrows : (∑ c, p c) ≤ (2*g)*(∑ c, ∑ a, M c a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ hrow c
  have hcols : η*(∑ c, ∑ a, M c a) ≤ (2*g)*(g*C^2*q) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      (∑ a, η*(∑ c, M c a)) ≤ ∑ _ : ι, g*C^2*q :=
        Finset.sum_le_sum fun a _ ↦ hcol a
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hscaled : η*(4*g/3) ≤ (2*g)*((2*g)*(g*C^2*q)) := calc
    η*(4*g/3) ≤ η*((2*g)*(∑ c, ∑ a, M c a)) :=
      mul_le_mul_of_nonneg_left (hangle.trans hrows) hη
    _ = (2*g)*(η*(∑ c, ∑ a, M c a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcols (by positivity)
  have hcancel : g*(4/3*η) ≤ g*(4*g^2*q*C^2) := by
    convert hscaled using 1 <;> ring
  have hr := (mul_le_mul_iff_right₀ hg).1 hcancel
  apply (div_le_iff₀ (by positivity : 0 < 3*g^2*q)).2
  nlinarith only [hr]

private def wernerPairExchange {α : Type*} [DecidableEq α] :
    Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q => if q = p.swap then 1 else 0

private def wernerFirstArm {α : Type*} [DecidableEq α] (A : Matrix α α ℂ) :
    Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then A p.1 q.1 else 0

private theorem werner_pair_exchange_conjugate_entry {α : Type*}
    [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (p q : α × α) :
    ((wernerPairExchange * wernerFirstArm A * wernerPairExchange) :
      Matrix (α × α) (α × α) ℂ) p q =
        if p.1 = q.1 then A p.2 q.2 else 0 := by
  have hl (x y : α × α) :
      ((wernerPairExchange * wernerFirstArm A) :
        Matrix (α × α) (α × α) ℂ) x y = wernerFirstArm A x.swap y := by
    rw [Matrix.mul_apply]
    simp [wernerPairExchange, ite_mul]
  have hr (x y : α × α) : y = x.swap ↔ x = y.swap := by
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := y
    simp [Prod.mk.injEq,eq_comm,and_comm]
  rw [Matrix.mul_apply]
  simp_rw [hl, wernerPairExchange, Matrix.of_apply, hr _ q, mul_ite, mul_one, mul_zero]
  simp [wernerFirstArm]

/-- Exchanging one lifted factor moves it to the other physical arm
and separates the trace pairing exactly. -/
theorem werner_exchange_left_factors_trace {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    (wernerPairExchange * wernerFirstArm A * wernerPairExchange *
      wernerFirstArm B).trace = A.trace*B.trace := by
  have hdiag (p : α × α) :
      ((wernerPairExchange * wernerFirstArm A * wernerPairExchange *
        wernerFirstArm B) : Matrix (α × α) (α × α) ℂ) p p =
        A p.2 p.2*B p.1 p.1 := by
    obtain ⟨i,j⟩ := p
    rw [Matrix.mul_apply]
    simp_rw [werner_pair_exchange_conjugate_entry]
    simp [Fintype.sum_prod_type, wernerFirstArm, ite_mul, mul_ite, eq_comm]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

private noncomputable def wernerTwoOrientationMetric (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 1 else -(t : ℂ)

/-- The relative trace on a pair of different physical letters under
a unilateral diagonal unitary, before division by the determinant. -/
theorem werner_orientation_relative_trace (t : ℝ) (z w : ℂ)
    (hz : star z*z = 1) (hw : star w*w = 1) :
    ((wernerTwoOrientationMetric (-t)) *
      (Matrix.of fun (i j : Fin 2) =>
        star (![z,w] i)*wernerTwoOrientationMetric t i j*(![z,w] j))).trace.re =
      2-2*t^2*(star z*w).re := by
  have h :
      ((wernerTwoOrientationMetric (-t)) *
        (Matrix.of fun (i j : Fin 2) =>
          star (![z,w] i)*wernerTwoOrientationMetric t i j*(![z,w] j))).trace =
        2-(t : ℂ)^2*(star z*w+star w*z) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      wernerTwoOrientationMetric]
    change (starRingEnd ℂ) z*z = 1 at hz
    change (starRingEnd ℂ) w*w = 1 at hw
    linear_combination hz + hw
  rw [h]
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, pow_two,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- A triple of logical qubits in the computational basis. -/
abbrev WernerTripleQubit := Fin 2 × Fin 2 × Fin 2

private def wernerTripleSwap (swap : WernerTripleQubit → WernerTripleQubit) :
    Matrix WernerTripleQubit WernerTripleQubit ℂ :=
  Matrix.of fun p q => if q = swap p then 1 else 0

private def wernerTripleSwap12 := wernerTripleSwap fun p => (p.2.1, p.1, p.2.2)
private def wernerTripleSwap13 := wernerTripleSwap fun p => (p.2.2, p.2.1, p.1)
private def wernerTripleSwap23 := wernerTripleSwap fun p => (p.1, p.2.2, p.2.1)

private def wernerTripleWeightVector (w : ℕ) (p : WernerTripleQubit) : ℂ :=
  if p.1.val + p.2.1.val + p.2.2.val = w then 1 else 0

private def wernerTripleWeightProjector (w : ℕ) :
    Matrix WernerTripleQubit WernerTripleQubit ℂ :=
  Matrix.vecMulVec (wernerTripleWeightVector w) (star (wernerTripleWeightVector w))

private theorem werner_qubit_triple_swap_sum :
    wernerTripleSwap12 + wernerTripleSwap13 + wernerTripleSwap23 =
      (3 : ℝ) • (wernerTripleWeightProjector 0 + wernerTripleWeightProjector 3) +
        wernerTripleWeightProjector 1 + wernerTripleWeightProjector 2 := by
  ext ⟨a,b,c⟩ ⟨i,j,k⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [wernerTripleSwap12, wernerTripleSwap13, wernerTripleSwap23,
      wernerTripleSwap, wernerTripleWeightProjector, wernerTripleWeightVector,
      Matrix.vecMulVec, Complex.real_smul]

/-- In a positive three-qubit operator with equal pair swap traces,
the swap trace of each pair is nonnegative. -/
theorem werner_qubit_triple_swap_nonnegative
    (R : Matrix WernerTripleQubit WernerTripleQubit ℂ) (hR : R.PosSemidef)
    (h13 : (R * wernerTripleSwap13).trace.re = (R * wernerTripleSwap12).trace.re)
    (h23 : (R * wernerTripleSwap23).trace.re = (R * wernerTripleSwap12).trace.re) :
    0 ≤ (R * wernerTripleSwap12).trace.re := by
  have hweight (w : ℕ) : 0 ≤ (R * wernerTripleWeightProjector w).trace.re := by
    simpa only [wernerTripleWeightProjector, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      dotProduct_comm] using
        (Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg (wernerTripleWeightVector w))).1
  have h := congrArg (fun A : Matrix WernerTripleQubit WernerTripleQubit ℂ =>
    (R*A).trace.re) werner_qubit_triple_swap_sum
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, h13, h23] at h
  linarith only [h, hweight 0, hweight 1, hweight 2, hweight 3]

private def wernerTripleTwoSwapVector (w anchor : ℕ) (middle : Bool)
    (p : WernerTripleQubit) : ℂ :=
  if p.1.val + p.2.1.val + p.2.2.val = w then
    if p.1.val = anchor then 1
    else if (if middle then p.2.1.val else p.2.2.val) = anchor then 2 else 0
  else 0

private def wernerTripleTwoSwapProjector (w anchor : ℕ) (middle : Bool) :
    Matrix WernerTripleQubit WernerTripleQubit ℂ :=
  Matrix.vecMulVec (wernerTripleTwoSwapVector w anchor middle)
    (star (wernerTripleTwoSwapVector w anchor middle))

set_option maxHeartbeats 1000000 in
/-- The sum of the two singlet projectors sharing the first logical
qubit is at most three halves times identity. -/
theorem werner_qubit_two_singlet_order :
    ((1 : Matrix WernerTripleQubit WernerTripleQubit ℂ) +
      wernerTripleSwap12 + wernerTripleSwap13).PosSemidef := by
  have hrank (w anchor : ℕ) (middle : Bool) :
      (wernerTripleTwoSwapProjector w anchor middle).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have hweight (w : ℕ) : (wernerTripleWeightProjector w).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have h :
      (1 : Matrix WernerTripleQubit WernerTripleQubit ℂ) +
          wernerTripleSwap12 + wernerTripleSwap13 =
        (3 : ℝ) • (wernerTripleWeightProjector 0 + wernerTripleWeightProjector 3) +
          (1/2 : ℝ) •
            (wernerTripleTwoSwapProjector 1 1 true + wernerTripleTwoSwapProjector 1 1 false +
             wernerTripleTwoSwapProjector 2 0 true + wernerTripleTwoSwapProjector 2 0 false) := by
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]
    ext ⟨a,b,c⟩ ⟨i,j,k⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [wernerTripleSwap12, wernerTripleSwap13, wernerTripleSwap,
        wernerTripleWeightProjector, wernerTripleWeightVector, wernerTripleTwoSwapProjector,
        wernerTripleTwoSwapVector, Matrix.vecMulVec, Matrix.one_apply, Complex.real_smul, htwo]
  rw [h]
  exact (((hweight 0).add (hweight 3)).smul (by norm_num)).add
    (((((hrank 1 1 true).add (hrank 1 1 false)).add (hrank 2 0 true)).add
       (hrank 2 0 false)).smul (by norm_num))

/-- A triangle-free pair relation pays for every triple in its
computational support using the three possible nonedges. -/
theorem werner_triangle_free_incidence {ι : Type*} [Fintype ι]
    (D : ι → Prop) [DecidablePred D] (E : ι → ι → Prop) [DecidableRel E]
    (W : ι → ι → ι → ℝ) (hW : ∀ a b c, 0 ≤ W a b c)
    (hE : ∀ a b c, D a → D b → D c → ¬ E a b ∨ ¬ E a c ∨ ¬ E b c) :
    (∑ a, ∑ b, ∑ c, if D a ∧ D b ∧ D c then W a b c else 0) ≤
      ∑ a, ∑ b, ∑ c,
        ((if D a ∧ D b ∧ ¬ E a b then W a b c else 0) +
         (if D a ∧ D c ∧ ¬ E a c then W a b c else 0) +
         (if D b ∧ D c ∧ ¬ E b c then W a b c else 0)) := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => ?_
  have hn (P : Prop) [Decidable P] : 0 ≤ if P then W a b c else 0 :=
    ite_nonneg (hW a b c) le_rfl
  have hab := hn (D a ∧ D b ∧ ¬ E a b)
  have hac := hn (D a ∧ D c ∧ ¬ E a c)
  have hbc := hn (D b ∧ D c ∧ ¬ E b c)
  by_cases hD : D a ∧ D b ∧ D c
  · rw [ite_eq_left hD]
    rcases hE a b c hD.1 hD.2.1 hD.2.2 with h | h | h
    · have hAB : D a ∧ D b ∧ ¬ E a b := ⟨hD.1, hD.2.1, h⟩
      rw [ite_eq_left hAB]
      linarith only [hac, hbc]
    · have hAC : D a ∧ D c ∧ ¬ E a c := ⟨hD.1, hD.2.2, h⟩
      rw [ite_eq_left hAC]
      linarith only [hab, hbc]
    · have hBC : D b ∧ D c ∧ ¬ E b c := ⟨hD.2.1, hD.2.2, h⟩
      rw [ite_eq_left hBC]
      linarith only [hab, hac]
  · rw [ite_eq_right hD]
    exact add_nonneg (add_nonneg hab hac) hbc

/-- The trace matched on the symmetric part of the three-qubit
extension gives an infidelity bound after the third filter succeeds. -/
theorem werner_tripartite_filter_infidelity (X Y S A : ℝ)
    (hX : 0 < X) (hS : (Y+S)/2 ≤ A) :
    (Y+S)/(2*X) ≤ A/X := by
  rw [show (Y+S)/(2*X) = ((Y+S)/2)/X by ring]
  exact div_le_div_of_nonneg_right hS hX.le

/-- No positive fully symmetric qutrit extension consistently has a
larger pair-dominating coefficient than this local value. -/
theorem werner_tripartite_reserve_upper (t η a b : ℝ) (ht : t < 1)
    (ha : η*(1-t) ≤ a) (hb : η*(1+t) ≤ b)
    (hmarginal : 20*a+16*b = 12*(1-t)) :
    η ≤ 3*(1-t)/(9-t) := by
  apply (le_div_iff₀ (show 0 < 9-t by linarith)).2
  nlinarith only [ha, hb, hmarginal]

/-- The optimal pair-dominating coefficient is attained by an explicit
choice of the three irreducible-sector weights. -/
theorem werner_tripartite_reserve_attained (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    let η := 3*(1-t)/(9-t)
    let a := η*(1-t)
    let b := η*(1+t)
    let c := (3-8*η)*(1+t)
    0 ≤ η ∧ η*(1+t) ≤ c ∧
      20*a+16*b = 12*(1-t) ∧ 16*b+2*c = 6*(1+t) := by
  dsimp only
  have hden : 0 < 9-t := by linarith
  have hη : 3*(1-t)/(9-t) ≤ 1/3 := by
    apply (div_le_iff₀ hden).2
    linarith only [ht]
  refine ⟨div_nonneg (by linarith) hden.le, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hη]) (by linarith)
  · field_simp [hden.ne']
    ring
  · ring

/-- Equal arm-swap responses cancel the crossed terms of a logical
Pauli paired with its code projector. -/
theorem werner_symmetric_bilinear_pauli_response {E F : Type*}
    [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (L : E →ₗ[ℝ] E →ₗ[ℝ] F) (v w : E) (h : L v w = L w v) :
    L (v-w) (v+w) = L v v-L w w := by
  simp only [map_sub, LinearMap.sub_apply, map_add, h]
  abel

/-- Computational indices of three physical qutrits. -/
abbrev WernerTripleQutrit := Fin 3 × Fin 3 × Fin 3

private def wernerCycleEntry (p q : WernerTripleQutrit) : ℂ :=
  if q = (p.2.1, p.2.2, p.1) then 1 else 0

private def wernerInverseCycleEntry (p q : WernerTripleQutrit) : ℂ :=
  if q = (p.2.2, p.1, p.2.1) then 1 else 0

private noncomputable def wernerPhysicalTripleCentralEntry (a b c : ℂ) (p q : WernerTripleQutrit) : ℂ :=
  (a+4*b+c)/6 * (if q = p then 1 else 0) +
    (a-c)/6 * ((if q = (p.2.1,p.1,p.2.2) then 1 else 0) +
      (if q = (p.2.2,p.2.1,p.1) then 1 else 0) +
      (if q = (p.1,p.2.2,p.2.1) then 1 else 0)) +
    (a-2*b+c)/6 * (wernerCycleEntry p q + wernerInverseCycleEntry p q)

set_option maxHeartbeats 800000 in
/-- The difference of the two cycles has zero two-arm marginal. -/
theorem werner_qutrit_cycle_difference_marginal (i j k l : Fin 3) :
    (∑ z : Fin 3, (wernerCycleEntry (i,j,z) (k,l,z) -
      wernerInverseCycleEntry (i,j,z) (k,l,z))) = 0 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [wernerCycleEntry, wernerInverseCycleEntry]

/-- A diagonal third-arm test exposes the signed difference of the
two letter outcomes at a swapped pair. -/
theorem werner_qutrit_cycle_difference_flag (m : Fin 3 → ℂ) :
    (∑ z : Fin 3, m z * (wernerCycleEntry (0,1,z) (1,0,z) -
      wernerInverseCycleEntry (0,1,z) (1,0,z))) = m 0-m 1 := by
  norm_num [Fin.sum_univ_succ, wernerCycleEntry, wernerInverseCycleEntry, sub_eq_add_neg]

/-- On an unchanged distinct pair, the weighted difference of the
other two swaps picks the standard-sector coefficient. -/
theorem werner_qutrit_standard_swap_difference_flag (a b c : ℂ) (m : Fin 3 → ℂ) :
    (∑ z : Fin 3, m z *
      (wernerPhysicalTripleCentralEntry a b c (0,1,z) (z,1,0) -
       wernerPhysicalTripleCentralEntry a b c (0,1,z) (0,z,1))) = b*(m 0-m 1) := by
  norm_num [Fin.sum_univ_succ, wernerPhysicalTripleCentralEntry,
    wernerCycleEntry, wernerInverseCycleEntry]
  ring

/-- Conjugating an operator between minus and plus identity supplies
both allowed signs of a weighted extension perturbation. -/
theorem werner_two_sign_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H C : Matrix ι ι ℂ) (hpos : (1+H).PosSemidef) (hneg : (1-H).PosSemidef) :
    (Cᴴ*C+Cᴴ*H*C).PosSemidef ∧ (Cᴴ*C-Cᴴ*H*C).PosSemidef := by
  constructor
  · simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one] using
      hpos.conjTranspose_mul_mul_same C
  · simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using
      hneg.conjTranspose_mul_mul_same C

/-- Retain the logical rows of a pair Gram matrix while contracting
its revealed slice labels against an auxiliary weight. -/
def wernerAuxiliaryWeightedTrace {ι κ : Type*} [Fintype κ]
    (G : Matrix κ κ ℂ) (Y : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ b, ∑ a, G b a * Y (i,a) (j,b)

/-- Logical testing after the weighted auxiliary trace is exactly
one tensor-product trace pairing on the original Gram matrix. -/
theorem werner_auxiliary_trace_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℂ) (G : Matrix κ κ ℂ)
    (Y : Matrix (ι × κ) (ι × κ) ℂ) :
    (P * wernerAuxiliaryWeightedTrace G Y).trace = ((P ⊗ₖ G)*Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, wernerAuxiliaryWeightedTrace,
    Matrix.of_apply, Matrix.kronecker_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The erased auxiliary labels retain the positive order of their
weights in any positive logical trace test. -/
theorem werner_auxiliary_trace_mono {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι ι ℂ) (G H : Matrix κ κ ℂ)
    (Y : Matrix (ι × κ) (ι × κ) ℂ)
    (hP : P.PosSemidef) (hY : Y.PosSemidef) (hGH : (G-H).PosSemidef) :
    (P * wernerAuxiliaryWeightedTrace H Y).trace.re ≤
      (P * wernerAuxiliaryWeightedTrace G Y).trace.re := by
  have hh := werner_psd_trace_product_nonneg (P ⊗ₖ (G-H)) Y (hP.kronecker hGH) hY
  have he : P ⊗ₖ (G-H) = (P ⊗ₖ G)-(P ⊗ₖ H) := by
    ext i j
    simp [mul_sub]
  rw [he, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    ← werner_auxiliary_trace_pairing, ← werner_auxiliary_trace_pairing] at hh
  linarith only [hh]

/-- In a symmetric tripartite extension, the singlet-conditioned
third-arm slice occupation is bounded by the erased triplet mass. -/
theorem werner_erased_third_occupation_bound (lo hi d a b p qPlus qMinus occ : ℝ)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hd : 0 ≤ d) (hb : 0 < b)
    (hTriplet : lo*p ≤ 3*a) (hPair : qPlus ≤ d*p)
    (hSwap : qMinus ≤ qPlus) (hOcc : occ ≤ hi*qMinus) :
    occ/b ≤ (hi*d/lo)*(3*a/b) := by
  have hp : p ≤ 3*a/lo := (le_div_iff₀ hlo).2 (by simpa [mul_comm] using hTriplet)
  have ho : occ ≤ (hi*d/lo)*(3*a) := calc
    occ ≤ hi*qMinus := hOcc
    _ ≤ hi*(d*p) := mul_le_mul_of_nonneg_left (hSwap.trans hPair) hhi
    _ ≤ hi*(d*(3*a/lo)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hd) hhi
    _ = _ := by ring
  calc
    occ/b ≤ ((hi*d/lo)*(3*a))/b := div_le_div_of_nonneg_right ho hb.le
    _ = _ := by ring

/-- The triply compressed extension pays at least half of its trace
in the erased logical triplet sector on each pair. -/
theorem werner_erased_triple_trace_bound (lo d a p qPlus qMinus : ℝ)
    (hlo : 0 < lo) (hd : 0 ≤ d)
    (hTriplet : lo*p ≤ 3*a) (hPair : qPlus ≤ d*p) (hSwap : qMinus ≤ qPlus) :
    qPlus+qMinus ≤ 6*d*a/lo := by
  have hp : p ≤ 3*a/lo := (le_div_iff₀ hlo).2 (by simpa [mul_comm] using hTriplet)
  have hq := hPair.trans (mul_le_mul_of_nonneg_left hp hd)
  have he : 6*d*a/lo = 2*(d*(3*a/lo)) := by ring
  rw [he]
  linarith only [hq, hSwap]

/-- A finite orthonormal family reproduces its moments through the
sum of its paired evaluation coefficients. -/
theorem werner_low_moment_reproducing_kernel {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (φ : ι → Ω → ℝ) (z : Ω)
    (horth : ∀ i j, (∑ x, μ x*φ i x*φ j x) = if i=j then 1 else 0)
    (j : ι) :
    (∑ x, μ x*(∑ i, φ i z*φ i x)*φ j x) = φ j z := by
  calc
    _ = ∑ i, φ i z*(∑ x, μ x*φ i x*φ j x) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by simp [horth, mul_ite]

/-- Move mass to a selected pattern and compensate it using a test's
reproducing equation. The expectation of that test is preserved. -/
theorem werner_low_moment_compensation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ K F : Ω → ℝ) (z : Ω) (δ : ℝ)
    (hK : (∑ x, μ x*K x*F x) = F z) :
    (∑ x, (μ x*(1-δ*K x)+(if x=z then δ else 0))*F x) =
      ∑ x, μ x*F x := by
  calc
    _ = ∑ x, ((μ x*F x-δ*(μ x*K x*F x))+(if x=z then δ*F x else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x=z <;> simp [hx] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hK]
      simp

/-- The compensating background remains positive and has controlled
density relative to the original independent distribution. -/
theorem werner_low_moment_positive_background (μ δ K : ℝ) (hμ : 0 ≤ μ)
    (hK : |δ*K| ≤ 1/2) :
    μ/2 ≤ μ*(1-δ*K) ∧ μ*(1-δ*K) ≤ 3*μ/2 := by
  have hlo : 1/2 ≤ 1-δ*K := by linarith only [(abs_le.mp hK).2]
  have hhi : 1-δ*K ≤ 3/2 := by linarith only [(abs_le.mp hK).1]
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hμ
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hhi hμ
    linarith only [h]

/-- The two quadratic values on opposite and equal phase GHZ columns
are bounded by the same three-site Werner coefficient. -/
theorem werner_ghz_block_background (t : ℝ) (hlo : 1/3 ≤ t) (hhi : t ≤ 1/2) :
    (1+(1-t)^3-t^3)/2 ≤ (1+(1-t)^3+t^3)/2 ∧
    (1+(1-t)^3+t^3)/2 ≤ 2/3 := by
  have ht : 0 ≤ t := by linarith
  have hprod : 0 ≤ (t-1/3)*(2/3-t) := mul_nonneg (by linarith) (by linarith)
  constructor
  · nlinarith only [pow_nonneg ht 3]
  · nlinarith only [hprod]

/-- The density correction and the GHZ background give strict
exponential separation at the fixed candidate parameter. -/
theorem werner_ghz_correlated_rate_constants :
    8*(9/8 : ℝ)^8 < (3/2)^8 ∧ (2/3 : ℝ) ≤ (7/8)^3 ∧ 525 < (532 : ℕ) := by
  norm_num

/-- Vanishing differences on every one-coordinate erasure leave
only the full parity function on the exchange patterns. -/
theorem werner_proper_marginal_parity {ι : Type*} [DecidableEq ι]
    (D : Finset ι → ℝ)
    (h : ∀ (A : Finset ι) (i : ι), i ∉ A → D A+D (insert i A) = 0)
    (A : Finset ι) : D A = (-1)^A.card*D ∅ := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
      have hh := h A i hi
      calc
        D (insert i A) = -D A := by linarith only [hh]
        _ = _ := by rw [ih, Finset.card_insert_of_notMem hi, pow_succ]; ring

private theorem werner_parity_sign (n : ℕ) :
    (-1 : ℝ)^n = 1 ∨ (-1 : ℝ)^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h <;> simp [h]

/-- Sharp positivity interval for the full-parity perturbation of
independent exchange signs. -/
theorem werner_proper_marginal_parity_interval
    (n : ℕ) (hn : 1 ≤ n) (p q c : ℝ) (hq : 0 ≤ q) (hp : q ≤ p) :
    (∀ k : ℕ, k ≤ n → 0 ≤ p^k*q^(n-k)+(-1)^k*c) ↔
      -q^n ≤ c ∧ c ≤ p*q^(n-1) := by
  constructor
  · intro h
    have h0 := h 0 (Nat.zero_le n)
    have h1 := h 1 hn
    norm_num at h0 h1
    exact ⟨by linarith only [h0], by linarith only [h1]⟩
  · rintro ⟨hl, hu⟩ k hk
    have h0 : q^n ≤ p^k*q^(n-k) := calc
      q^n = q^k*q^(n-k) := by rw [← pow_add, show k+(n-k)=n by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hp _) (pow_nonneg hq _)
    rcases werner_parity_sign k with h | h
    · rw [h, one_mul]
      linarith only [h0, hl]
    · have hk0 : k ≠ 0 := by
        intro hz
        subst k
        norm_num at h
      have h1 : p*q^(n-1) ≤ p^k*q^(n-k) := calc
        p*q^(n-1) = p*(q^(k-1)*q^(n-k)) := by
          rw [← pow_add, show (k-1)+(n-k)=n-1 by omega]
        _ ≤ p*(p^(k-1)*q^(n-k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hp _) (pow_nonneg hq _))
            (hq.trans hp)
        _ = _ := by
          rw [← mul_assoc, ← pow_succ', show (k-1)+1=k by omega]
      rw [h, neg_one_mul]
      linarith only [h1, hu]

/-- The full parity coefficient shifts a signed swap test by the
sum of its underlying sector responses. -/
theorem werner_parity_trace_shift {ι : Type*} [Fintype ι]
    (w a s : ι → ℝ) (c : ℝ) (hs : ∀ i, s i*s i = 1) :
    (∑ i, s i*((w i+c*s i)*a i)) =
      (∑ i, s i*(w i*a i))+c*(∑ i, a i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = s i*(w i*a i)+c*(s i*s i)*a i := by ring
    _ = _ := by rw [hs, mul_one]

/-- The spectator block's product weight strictly dominates its
full-parity coefficient after partial conditioning. -/
theorem werner_parity_spectator_strict_ratio (s u : ℝ)
    (hs : 0 < s) (hu : 2*s < u) :
    0 ≤ 6*s^2/(2*s^2+u^2) ∧ 6*s^2/(2*s^2+u^2) < 1 := by
  have hd : 0 < 2*s^2+u^2 := by positivity
  have hprod : 0 < (u-2*s)*(u+2*s) :=
    mul_pos (by linarith) (by linarith)
  refine ⟨div_nonneg (by positivity) hd.le, ?_⟩
  apply (div_lt_iff₀ hd).2
  nlinarith only [hprod]

/-- The marker conditioning of a negative full-parity completion
has exactly this normalized logical singlet weight. -/
theorem werner_parity_flag_singlet_fraction (ε q : ℝ)
    (he : 0 ≤ ε) (hq : 0 ≤ q) :
    ((1-ε*q)/3)/(3*(ε*q/6)+(1-ε*q)/3) =
      2*(1-ε*q)/(2+ε*q) := by
  have h : 0 ≤ ε*q := mul_nonneg he hq
  have hd : 0 < 2+ε*q := by linarith
  have hd' : 0 < 3*(ε*q/6)+(1-ε*q)/3 := by linarith
  apply (div_eq_div_iff hd'.ne' hd.ne').2
  ring

/-- Equality of a cube marginal and nonnegative probabilities bounds
the excess mass at each individual pattern in that cube. -/
theorem werner_proper_cube_pointwise_reserve {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι) (err μ : ι → ℝ) (hx : x ∈ S)
    (hzero : ∑ y ∈ S, err y = 0)
    (hlo : ∀ y ∈ S, -μ y ≤ err y) :
    err x ≤ ∑ y ∈ S.erase x, μ y := by
  have hsplit := Finset.sum_erase_add S err hx
  rw [hzero] at hsplit
  have hother : (∑ y ∈ S.erase x, -μ y) ≤ ∑ y ∈ S.erase x, err y :=
    Finset.sum_le_sum fun y hy => hlo y (Finset.mem_of_mem_erase hy)
  rw [Finset.sum_neg_distrib] at hother
  linarith only [hsplit,hother]

/-- Conditioning on a positive spectator effect transfers pointwise
relative pattern bounds to the remaining data. -/
theorem werner_padded_relative_weight {ι : Type*} [Fintype ι]
    (err μ tilt w : ι → ℝ) (K : ℝ) (hw : ∀ j, 0 ≤ w j)
    (herr : ∀ j, |err j| ≤ K*(μ j*tilt j)) :
    |∑ j, err j*w j| ≤ K*(∑ j, μ j*tilt j*w j) := by
  calc
    _ ≤ ∑ j, |err j*w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (hw j)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (herr j) (hw j)

private def wernerFlagStack {α β : Type*} (P Q : Matrix α β ℂ) :
    Matrix (Fin 2 × α) β ℂ :=
  Matrix.of fun p b => if p.1 = 0 then P p.2 b else Q p.2 b

private def wernerFlagDiagonal {α : Type*} (W U : Matrix α α ℂ) :
    Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if p.1 = 0 then W p.2 q.2 else U p.2 q.2) else 0

/-- Compressing after a two-flag isometric dilation retains the
two diagonal contributions with no cross term. -/
theorem werner_flag_compression {α β : Type*} [Fintype α]
    (P Q : Matrix α β ℂ) (W U : Matrix α α ℂ) :
    (wernerFlagStack P Q)ᴴ * wernerFlagDiagonal W U * wernerFlagStack P Q =
      Pᴴ * W * P + Qᴴ * U * Q := by
  have hleft (b : β) (p : Fin 2 × α) :
      (((wernerFlagStack P Q)ᴴ * wernerFlagDiagonal W U) : Matrix β (Fin 2 × α) ℂ) b p =
        if p.1 = 0 then ((Pᴴ * W) : Matrix β α ℂ) b p.2
        else ((Qᴴ * U) : Matrix β α ℂ) b p.2 := by
    obtain ⟨j,a⟩ := p
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases j <;>
      simp [wernerFlagStack, wernerFlagDiagonal, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.mul_apply]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hleft, wernerFlagStack, Matrix.of_apply]
  simp [Fin.sum_univ_two, Matrix.mul_apply]

/-- The physical filter branch can be implemented using only an
isometry on Alice when the second flag is suppressed on Bob. -/
theorem werner_flag_stack_isometry {α β : Type*} [Fintype α] [DecidableEq β]
    (P Q : Matrix α β ℂ) (h : Pᴴ * P + Qᴴ * Q = 1) :
    (wernerFlagStack P Q)ᴴ * wernerFlagStack P Q = 1 := by
  classical
  have hflag : wernerFlagDiagonal (1 : Matrix α α ℂ) 1 =
      (1 : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) := by
    ext p q
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    fin_cases i <;> fin_cases j <;>
      simp [wernerFlagDiagonal, Matrix.one_apply, Prod.mk.injEq]
  simpa only [hflag, Matrix.mul_one] using
    (werner_flag_compression P Q (1 : Matrix α α ℂ) 1).trans
      (by simpa only [Matrix.mul_one] using h)

/-- The fidelity recurrence after a bilateral CNOT, accepting equal
target measurements and twirling the surviving pair. -/
noncomputable def wernerBellFidelityStep (f : ℝ) : ℝ :=
  (10*f^2-2*f+1)/(8*f^2-4*f+5)

/-- Any initial Bell fidelity above one half gives a uniform
contraction of the fidelity deficit along successive rounds. -/
theorem werner_bell_fidelity_step (f f₀ : ℝ) (h₀ : 1/2 ≤ f₀)
    (hf : f₀ ≤ f) (h₁ : f ≤ 1) :
    f ≤ wernerBellFidelityStep f ∧
      wernerBellFidelityStep f ≤ 1 ∧
      1-wernerBellFidelityStep f ≤ (1-(2*f₀-1)/9)*(1-f) := by
  let d := 8*f^2-4*f+5
  have hpos : 0 < d := by
    dsimp [d]
    nlinarith only [mul_nonneg (show 0 ≤ f by linarith) (show 0 ≤ 2*f-1 by linarith)]
  have hcap : d ≤ 9 := by
    dsimp [d]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ f by linarith), h₁]
  have hgap : wernerBellFidelityStep f-f = (1-f)*(2*f-1)*(4*f-1)/d := by
    unfold wernerBellFidelityStep
    change (10*f^2-2*f+1)/d-f = _
    field_simp [hpos.ne']
    dsimp [d]
    ring
  have hn : 0 ≤ 1-f := sub_nonneg.mpr h₁
  have hβ : 0 ≤ 2*f₀-1 := by linarith
  have hα : 2*f₀-1 ≤ 2*f-1 := by linarith
  have hγ : 1 ≤ 4*f-1 := by linarith
  have hgain : 0 ≤ (1-f)*(2*f₀-1) := mul_nonneg hn hβ
  have hstep : (1-f)*(2*f₀-1)/9 ≤ wernerBellFidelityStep f-f := by
    rw [hgap]
    calc
      _ ≤ (1-f)*(2*f₀-1)/d := div_le_div_of_nonneg_left hgain hpos hcap
      _ ≤ _ := div_le_div_of_nonneg_right
        (calc
          _ ≤ (1-f)*(2*f-1) := mul_le_mul_of_nonneg_left hα hn
          _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hn (hβ.trans hα)) hγ)
        hpos.le
  have hf' : wernerBellFidelityStep f ≤ 1 := by
    unfold wernerBellFidelityStep
    change (10*f^2-2*f+1)/d ≤ 1
    apply (div_le_iff₀ hpos).2
    dsimp [d]
    nlinarith only [mul_nonneg hn (show 0 ≤ f+2 by linarith)]
  refine ⟨?_, hf', ?_⟩
  · linarith only [hstep, div_nonneg hgain (by norm_num : (0 : ℝ) ≤ 9)]
  · nlinarith only [hstep]

/-- Adding a positive failed-filter branch dilutes the original
target overlap by at most its trace relative to the success branch. -/
theorem werner_flag_fidelity_floor (p q w F r : ℝ) (hp : 0 < p)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (h : r*(p+w*q) ≤ F*p) :
    r ≤ F*p/(p+w*q) :=
  (le_div_iff₀ (add_pos_of_pos_of_nonneg hp (mul_nonneg hw hq))).2 h

/-- The absolute-partial-transpose comparison costs at most three
on either swap sector, uniformly in the auxiliary local dimension. -/
theorem werner_reflected_swap_trace_bound (d t σ : ℝ) (hd : 0 < d)
    (ht : 0 ≤ t) (hcap : t ≤ 1/2)
    (hσ : σ = 1 ∨ σ = -1) :
    let u := if 1 ≤ d*t then 2/d-t else t
    0 ≤ 1-u*σ ∧ 1-u*σ ≤ 3*(1-t*σ) := by
  have hu0 : 0 ≤ 2/d := by positivity
  by_cases h : 1 ≤ d*t
  · have hu : 2/d - t ≤ t := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hd).2
      nlinarith only [h]
    rcases hσ with rfl | rfl <;> simp only [ite_eq_left h, mul_one, mul_neg, sub_neg_eq_add] <;>
      constructor <;> linarith only [ht, hcap, hu0, hu]
  · rcases hσ with rfl | rfl <;> simp only [ite_eq_right h, mul_one, mul_neg, sub_neg_eq_add] <;>
      constructor <;> linarith only [ht, hcap]

/-- For a qutrit auxiliary factor the sharper cost is
the ratio of the two symmetric-swap eigenvalues. -/
theorem werner_qutrit_swap_trace_bound (c σ : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hσ : σ = 1 ∨ σ = -1) :
    1-((1-c)/3)*σ ≤ ((2+c)/(2-c))*(1-((1+c)/3)*σ) := by
  have hd : 0 < 2-c := by linarith
  rcases hσ with rfl | rfl
  · simp only [mul_one]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).2
    nlinarith
  · simp only [mul_neg, mul_one, sub_neg_eq_add]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).2
    nlinarith only [hc]

/-- A tangent formula for the scalar function in the rank-one
secular equation of a filtered Werner factor. -/
theorem werner_filter_tangent_gap (a w l : ℝ) (hl : 0 < l) :
    a^2/(a^2+l) + (2*a*l/(a^2+l)^2)*(w-a) - w^2/(w^2+l) =
      l*(w-a)^2*(2*a*w+a^2-l)/((a^2+l)^2*(w^2+l)) := by
  have ha : a^2+l ≠ 0 := ne_of_gt (by positivity)
  have hw : w^2+l ≠ 0 := ne_of_gt (by positivity)
  field_simp [ha, hw]
  ring

/-- The tangent deficit controls a squared deviation at the
negative strength of a single near-PPT factor. -/
theorem werner_filter_tangent_curvature (a w l : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/3) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ a^2/2) :
    2*a*(w^2+l) ≤ 2*a*w+a^2-l := by
  have hW := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)
    (mul_nonneg hw (sub_nonneg.mpr hw'))
  have hL := mul_le_mul_of_nonneg_right (show 1+2*a ≤ (2 : ℝ) by linarith) hl
  nlinarith only [hW, hL, hl']

/-- For isometric embeddings the strongest possible normalized
absolute trace of a single auxiliary Werner factor is 8/7. -/
theorem werner_isometric_auxiliary_trace_cap (d : ℕ) (t : ℝ)
    (ht : t ≤ 1/2) :
    (d : ℝ)^2 - 2 + (d : ℝ)*t ≤ (8/7)*((d : ℝ)^2 - (d : ℝ)*t) := by
  have hsize : 0 ≤ (d : ℝ)^2 - (15/2)*(d : ℝ) + 14 := by
    by_cases h : d ≤ 3
    · have hd : (d : ℝ) ≤ 3 := by exact_mod_cast h
      nlinarith only [mul_nonneg
        (show 0 ≤ (7/2 : ℝ)-(d : ℝ) by linarith)
        (show 0 ≤ (4 : ℝ)-(d : ℝ) by linarith)]
    · have hd : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_of_not_ge h
      nlinarith only [mul_nonneg
        (show 0 ≤ (d : ℝ)-(7/2 : ℝ) by linarith)
        (sub_nonneg.mpr hd)]
  have hweight := mul_nonneg (show 0 ≤ (d : ℝ) by positivity)
    (sub_nonneg.mpr ht)
  nlinarith only [hsize, hweight]

/-- A rational upper bound on the largest total strength of an
isometric reduction to the five-copy qutrit certificate. -/
theorem werner_isometric_five_trace_ceiling :
    let c : ℝ := 831361/2000000
    5*(c+c^3/(3*(64-c^2))) < 2081/1000 := by
  norm_num

/-- Matching compression followed by the sharp single-factor filter
bound changes the total weak strength by only a cubic correction. -/
theorem werner_joint_filter_cubic_budget (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/3) :
    let c := u*(1+u^2/12)
    u ≤ c ∧ c ≤ 1/2 ∧ u^2/16 ≤ 1-u/c ∧
      c+c^3/(3*(64-c^2)) ≤ u+u^3/10 := by
  let c : ℝ := u*(1+u^2/12)
  change u ≤ c ∧ c ≤ 1/2 ∧ u^2/16 ≤ 1-u/c ∧
    c+c^3/(3*(64-c^2)) ≤ u+u^3/10
  have hu2 : u^2 ≤ (1/9 : ℝ) := by
    nlinarith only [hu', mul_nonneg hu.le (sub_nonneg.mpr hu')]
  have hδ : c-u = u^3/12 := by dsimp [c]; ring
  have hcu : u ≤ c := by linarith only [hδ, pow_nonneg hu.le 3]
  have hc : 0 < c := hu.trans_le hcu
  have hc' : c ≤ (9/8)*u := by
    nlinarith only [hδ, mul_nonneg hu.le (show 0 ≤ (1/8 : ℝ)-u^2/12 by linarith)]
  have hhalf : c ≤ 1/2 := by linarith only [hc', hu']
  refine ⟨hcu, hhalf, ?_, ?_⟩
  · have hid : 1-u/c = (c-u)/c := by rw [sub_div, div_self hc.ne']
    rw [hid]
    apply (le_div_iff₀ hc).2
    nlinarith only [hδ, pow_nonneg hu.le 3,
      mul_le_mul_of_nonneg_right hc' (show 0 ≤ u^2 by positivity)]
  · have hcsq : c^2 ≤ (1/4 : ℝ) := by
      nlinarith only [hhalf, mul_nonneg hc.le (sub_nonneg.mpr hhalf)]
    have hden : (189 : ℝ) ≤ 3*(64-c^2) := by linarith
    have hcube := pow_le_pow_left₀ hc.le hc' 3
    have htail : c^3/(3*(64-c^2)) ≤ u^3/60 := calc
      _ ≤ c^3/(189 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ ≤ ((9/8)*u)^3/(189 : ℝ) := div_le_div_of_nonneg_right hcube (by norm_num)
      _ ≤ _ := by nlinarith only [pow_nonneg hu.le 3]
    linarith only [hδ, htail]

/-- A bounded-copy auxiliary family can cover only a bounded
absolute trace per unit trace, while a trace-nonnegative remainder
must carry the gap. -/
theorem werner_recoding_remainder_trace_bound
    (signedTrace absTrace branchTrace branchAbs remainderTrace remainderAbs cap : ℝ)
    (hcap : 0 ≤ cap)
    (htrace : signedTrace = branchTrace + remainderTrace)
    (habs : absTrace ≤ branchAbs + remainderAbs)
    (hbranch : branchAbs ≤ cap * branchTrace)
    (hrem : 0 ≤ remainderTrace) :
    absTrace - cap*signedTrace ≤ remainderAbs := by
  have hscaled := mul_nonneg hcap hrem
  have hbudget := congrArg (fun x : ℝ => cap*x) htrace
  nlinarith only [htrace, hbudget, habs, hbranch, hscaled]

/-- If the remainder has nonnegative trace, its negative spectral
mass must account for half the excess of absolute trace over the
auxiliary bound. -/
theorem werner_recoding_remainder_negative_trace
    (signedTrace absTrace branchTrace branchAbs remainderTrace remainderAbs cap : ℝ)
    (hcap : 1 ≤ cap)
    (htrace : signedTrace = branchTrace + remainderTrace)
    (habs : absTrace ≤ branchAbs + remainderAbs)
    (hbranch : branchAbs ≤ cap * branchTrace)
    (hrem : 0 ≤ remainderTrace) :
    (absTrace - cap*signedTrace)/2 ≤ (remainderAbs-remainderTrace)/2 := by
  have hscaled := mul_nonneg (sub_nonneg.mpr hcap) hrem
  have hbudget := congrArg (fun x : ℝ => cap*x) htrace
  nlinarith only [htrace, hbudget, habs, hbranch, hscaled]


/-- The lower binomial tail gives a legal parity adjustment and
eliminates odd patterns below the mark threshold. -/
theorem werner_marked_parity_multiplier (k d : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    let f := ∑ i ∈ (Finset.range (k+1)).filter (· < d),
      b^i * (1-b)^(k-i) * (k.choose i : ℝ)
    (0 ≤ 1+(-1)^k*f ∧ 1+(-1)^k*f ≤ 2) ∧
      (k < d → (-1 : ℝ)^k = -1 → 1+(-1)^k*f = 0) := by
  let w (i : ℕ) : ℝ := b^i * (1-b)^(k-i) * (k.choose i : ℝ)
  let F := (Finset.range (k+1)).filter (· < d)
  change (0 ≤ 1+(-1)^k*(∑ i ∈ F, w i) ∧
    1+(-1)^k*(∑ i ∈ F, w i) ≤ 2) ∧
    (k < d → (-1 : ℝ)^k = -1 → 1+(-1)^k*(∑ i ∈ F, w i) = 0)
  have hw (i : ℕ) : 0 ≤ w i := by
    dsimp [w]
    have h₁ : 0 ≤ 1-b := sub_nonneg.mpr hb₁
    positivity
  have hfull : (∑ i ∈ Finset.range (k+1), w i) = 1 := by
    simpa [w, show b+(1-b)=1 by ring] using (add_pow b (1-b) k).symm
  have hlow : 0 ≤ ∑ i ∈ F, w i := Finset.sum_nonneg fun i _ => hw i
  have hhigh : (∑ i ∈ F, w i) ≤ 1 := by
    rw [← hfull]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => hw i)
  constructor
  · rcases werner_parity_sign k with h | h <;> rw [h] <;>
      constructor <;> linarith only [hlow, hhigh]
  · intro hkd hsign
    have hF : F = Finset.range (k+1) := by
      ext i
      simp only [F, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact And.left
      · intro hi
        exact ⟨hi, by omega⟩
    rw [hsign, hF, hfull]
    norm_num

/-- The mark-count moment on a two-site spectator. -/
theorem werner_marked_spectator_moment (a b x : ℝ) :
    1-a+a*(1-b*x)^2 = 1-2*a*b*x*(1-b*x/2) := by
  ring

/-- The exact rational slack in the lower-tail exponent after padding. -/
theorem werner_marked_spectator_exponent (γ N j d a b : ℝ)
    (hγ : 0 ≤ γ) (hN : 0 ≤ N) (hd : d ≤ (7/16)*γ*N)
    (hj : (31/64)*N ≤ j) (h : (63/64)*γ ≤ 2*a*b*(1-b/32)) :
    d/15 - (2*a*b*(1-b/32)/16)*j ≤ -(γ*N)/2048 := by
  have hj₀ : 0 ≤ j := by linarith only [hN, hj]
  have h₁ := mul_le_mul_of_nonneg_right h hj₀
  have h₂ := mul_le_mul_of_nonneg_left hj hγ
  nlinarith only [hd, h₁, h₂, mul_nonneg hγ hN]

/-- The exact rational slack in the unfiltered upper-tail exponent. -/
theorem werner_marked_exchange_exponent (γ N d ν : ℝ)
    (hN : 0 ≤ N) (hd : (7/16)*γ*N-1 ≤ d) (hν : ν ≤ (2/5)*γ) :
    N*ν/16 - d/17 ≤ 1/17 - γ*N/1360 := by
  nlinarith only [hd, mul_le_mul_of_nonneg_left hν hN]

/-- The completion supplies a repetition-code negative expectation
outside the logical singlet direction. -/
theorem werner_marked_completion_repetition_gap (s t : ℝ)
    (hs : 0 < s) (ht : 0 ≤ t) (hts : t ≤ s) (n : ℕ) (hn : 3 ≤ n) :
    2*s^n < ((3/2)*s)^n - t^n := by
  rw [mul_pow]
  have ht' := pow_le_pow_left₀ ht hts n
  have hbase : 3 < (3/2 : ℝ)^n := calc
    3 < (3/2 : ℝ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  nlinarith only [ht', mul_pos (sub_pos.mpr hbase) (pow_pos hs n)]


/-- Compression of a Bell coefficient matrix with a physical
spin flip that preserves the code. -/
theorem werner_marked_spin_flip_compression {ι κ : Type*} [Fintype ι]
    [Fintype κ] (V : Matrix ι κ ℂ) (E J : Matrix ι ι ℂ) (Jlog : Matrix κ κ ℂ)
    (h : J * V.map star = V * Jlog) :
    V.conjTranspose * (E * J) * V.map star = (V.conjTranspose * E * V) * Jlog := by
  calc
    _ = V.conjTranspose * (E * (J * V.map star)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

/-- The minimum number of logical errors bounds the maximal
degree of the triplet marker polynomial. -/
theorem werner_marked_code_degree_bound (m w D a c : ℕ)
    (hw : w ≤ m) (hD : D ≤ w) (ha : a ≤ c) :
    (m-w)*c + w*a ≤ m*c - D*(c-a) := by
  have hac : a+(c-a)=c := by omega
  have balance : (m-w)*c+w*a+w*(c-a)=m*c := calc
    _ = (m-w)*c+w*(a+(c-a)) := by ring
    _ = _ := by rw [hac, ← Nat.add_mul, Nat.sub_add_cancel hw]
  have hle := Nat.mul_le_mul_right (c-a) hD
  omega

/-- Uniform upper bound on the binomial tail of the accepted mark count. -/
theorem werner_marked_binomial_upper (n d : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∑ i ∈ (Finset.range (n+1)).filter (d ≤ ·),
      b^i*(1-b)^(n-i)*(n.choose i : ℝ)) ≤ 2^n*b^d := by
  let F := (Finset.range (n+1)).filter (d ≤ ·)
  change (∑ i ∈ F, b^i*(1-b)^(n-i)*(n.choose i : ℝ)) ≤ 2^n*b^d
  have hres : 0 ≤ 1-b := sub_nonneg.mpr hb₁
  have hfull : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
    simpa [show (1 : ℝ)+1 = 2 by norm_num] using (add_pow (1 : ℝ) 1 n).symm
  calc
    _ ≤ ∑ i ∈ F, (n.choose i : ℝ)*b^d := by
      apply Finset.sum_le_sum
      intro i hi
      have hdi : d ≤ i := (Finset.mem_filter.mp hi).2
      have hpow : b^i ≤ b^d := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hdi
        rw [pow_add]
        simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hb₁ j) (pow_nonneg hb d)
      have hone : (1-b)^(n-i) ≤ 1 := by
        simpa using pow_le_pow_left₀ hres (show 1-b ≤ 1 by linarith) (n-i)
      calc
        _ ≤ (b^i*1)*(n.choose i : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hone (pow_nonneg hb _))
            (by positivity)
        _ ≤ _ := by
          rw [mul_one, mul_comm (n.choose i : ℝ)]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*b^d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
        intro i hi hnot
        positivity)
    _ = _ := by rw [← Finset.sum_mul, hfull]

/-- The normalized high-marker singlet weight is controlled by the
true success whenever the entire original even mass is low-marker. -/
theorem werner_marked_pure_tail_fidelity (H E O η : ℝ)
    (hH : 0 ≤ H) (hE : 0 < E) (hOE : O ≤ E) (hη : 0 ≤ η)
    (h : H ≤ η*(E+O)) :
    H/(H+2*E) ≤ η := by
  apply (div_le_iff₀ (by linarith only [hH, hE])).2
  have hh := mul_le_mul_of_nonneg_left (show E+O ≤ H+2*E by linarith only [hH, hOE]) hη
  simpa only [mul_comm η (H+2*E)] using h.trans hh

/-- The explicit exponent when the high event marks at least
fifteen sixteenths of the active sites. -/
theorem werner_marked_tail_exponent (n d : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ (1/2 : ℝ)^256) (hd : 15*n ≤ 16*d) :
    (2 : ℝ)^n*b^d ≤ (1/2 : ℝ)^(239*n) := by
  have he : 240*n ≤ 256*d := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  have hpow : (1/2 : ℝ)^(256*d) ≤ (1/2 : ℝ)^(240*n) := by
    rw [hk, pow_add]
    have hfactor : (1/2 : ℝ)^k ≤ 1 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) ≤ 1) k
    simpa using mul_le_mul_of_nonneg_left hfactor (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (240*n))
  have h := pow_le_pow_left₀ hb hb' d
  rw [← pow_mul] at h
  calc
    _ ≤ (2 : ℝ)^n*(1/2 : ℝ)^(240*n) :=
      mul_le_mul_of_nonneg_left (h.trans hpow) (by positivity)
    _ = _ := by
      rw [show 240*n = n+239*n by omega, pow_add, ← mul_assoc, ← mul_pow]
      norm_num


/-- The two swap moment eigenvalues and the rank-three Bell deficit. -/
theorem werner_rank_three_swap_moment_spectrum (z : ℝ)
    (hz₀ : 1 ≤ z) (hz₁ : z ≤ 2) :
    0 ≤ 2-z ∧ 2-z ≤ (1+z)/2 ∧ (1+z)/2-(2-z) = (3/2)*(z-1) := by
  exact ⟨by linarith only [hz₁], by linarith only [hz₀], by ring⟩

/-- The isotropic rank-two overlap bound gives exactly the higher
Bernoulli budget in the one-site telescope. -/
theorem werner_rank_two_swap_moment_budget (z cap : ℝ) :
    cap-(2-z) ≤ (2/3)*(8*(cap-(1+z)/2)+cap-(2-z)) ↔
      1+(3/5)*(z-1) ≤ cap := by
  constructor <;> intro h <;> linarith only [h]

/-- Relative comparison after padding transfers the rank-three
upper tail to the odd dominance coefficient. -/
theorem werner_rank_three_odd_budget (lam α ε tail : ℝ)
    (hα : 0 ≤ α) (hε : ε ≤ 1/2) (htail : 0 ≤ tail)
    (h : lam*(1-ε)/4 ≤ 3*α*(1+ε)*tail) :
    lam ≤ 36*α*tail := by
  by_cases hlam : 0 ≤ lam
  · have hleft := mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ 1-ε by linarith) hlam
    have hright := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 1+ε ≤ (3/2 : ℝ) by linarith) hα) htail
    nlinarith only [h, hleft, hright]
  · exact (le_of_lt (lt_of_not_ge hlam)).trans (by positivity)


/-- The dual support function clips the even coefficients and
uses the lower bounds on the odd coordinates. -/
theorem werner_exchange_dual_support_bound {ι : Type*} [DecidableEq ι]
    (even odd : Finset ι) (x y c : ι → ℝ) (lam : ℝ)
    (hy₀ : ∀ i ∈ even, 0 ≤ y i)
    (hye : ∀ i ∈ even, y i ≤ x i)
    (hyo : ∀ i ∈ odd, lam*x i ≤ y i)
    (hco : ∀ i ∈ odd, c i ≤ 0) :
    (∑ i ∈ even, y i*c i) + (∑ i ∈ odd, y i*c i) ≤
      (∑ i ∈ even, x i*max (c i) 0) + lam*(∑ i ∈ odd, x i*c i) := by
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ y i*max (c i) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hy₀ i hi)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hye i hi) (le_max_right _ _)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonpos_right (hyo i hi) (hco i hi)

/-- The two exchange-tilt constants at the physical marking law. -/
theorem werner_exchange_tilt_scale (g : ℝ) (hg : 0 ≤ g) (hg₁ : g ≤ 1) :
    let nu := 3*g/(8-g)
    3/(3+nu) = 1-g/8 ∧ 4*nu/(3+nu) = g/2 := by
  let nu : ℝ := 3*g/(8-g)
  change 3/(3+nu) = 1-g/8 ∧ 4*nu/(3+nu) = g/2
  have hd : 0 < 8-g := by linarith
  have hnu : 0 ≤ nu := by dsimp [nu]; positivity
  have hs : 0 < 3+nu := by linarith
  have hid : 3+nu = 24/(8-g) := by
    dsimp [nu]
    field_simp [hd.ne'] <;> ring
  constructor
  · apply (div_eq_iff hs.ne').2
    rw [hid]
    field_simp [hd.ne'] <;> ring
  · apply (div_eq_iff hs.ne').2
    rw [hid]
    dsimp [nu]
    field_simp [hd.ne'] <;> ring

/-- The scalar comparison that controls every paired marginal on
at most nine fourteenths of the sites. -/
theorem werner_exchange_dual_marginal_power (n s : ℕ)
    (hs : 14*s ≤ 9*n) :
    (8/9 : ℝ)^(n-s)*(16/15 : ℝ)^s ≤ 1 := by
  let r : ℝ := 8/9
  let u : ℝ := 16/15
  let x := r^(n-s)*u^s
  change x ≤ 1
  have hsize : 5*n ≤ 14*(n-s) := by omega
  have hr (i j : ℕ) (hij : j ≤ i) : r^i ≤ r^j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add]
    have hk : r^k ≤ 1 := by
      simpa using pow_le_pow_left₀ (by norm_num [r] : 0 ≤ r) (by norm_num [r] : r ≤ 1) k
    simpa using mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ r^j)
  have hp : x^14 ≤ 1 := calc
    _ = r^(14*(n-s))*u^(14*s) := by
      simp only [x, mul_pow, ← pow_mul, Nat.mul_comm _ 14]
    _ ≤ r^(5*n)*u^(9*n) :=
      mul_le_mul (hr _ _ hsize)
        (pow_le_pow_right₀ (by norm_num [u] : 1 ≤ u) hs) (by positivity) (by positivity)
    _ = (r^5*u^9)^n := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 1 := by
      simpa using pow_le_pow_left₀ (by norm_num [r,u] : 0 ≤ r^5*u^9)
        (by norm_num [r,u] : r^5*u^9 ≤ 1) n
  by_contra! hx
  have h13 : 1 ≤ x^13 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx.le 13
  have h14 : x ≤ x^14 := by
    simpa only [one_mul, ← pow_succ] using
      mul_le_mul_of_nonneg_right h13 (by linarith : 0 ≤ x)
  exact (not_le_of_gt hx) (h14.trans hp)

/-- The signed profile of the separating operator has exact
nonpositive odd coefficients. -/
theorem werner_exchange_dual_odd_profile (r w : ℝ) :
    1-r*w+(1-r)*(-1) = r*(1-w) := by
  ring


/-- The one-site contact equations determine the complete
coefficient list of the twirled supporting ray. -/
theorem werner_exchange_no_click_contact {ι : Type*} [DecidableEq ι]
    (w : Finset ι → ℝ)
    (h : ∀ (A : Finset ι) (i : ι), i ∉ A → 8*w A+16*w (insert i A) = 0)
    (A : Finset ι) : w A = (-1/2)^A.card*w ∅ := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
      have hh := h A i hi
      calc
        w (insert i A) = (-1/2)*w A := by linarith only [hh]
        _ = _ := by rw [ih, Finset.card_insert_of_notMem hi, pow_succ]; ring


/-- If the terminal no-click moment saturates the calibrated
multipliers, every earlier moment saturates. -/
theorem werner_calibrated_moment_chain (b : ℝ) (hb : 0 < b)
    (g : ℕ → ℝ) (h₀ : g 0 = 1) (n : ℕ)
    (h : ∀ j < n, g (j+1) ≤ b*g j) :
    g n ≤ b^n ∧ (g n = b^n → ∀ j ≤ n, g j = b^j) := by
  induction n with
  | zero =>
      refine ⟨by simp [h₀], ?_⟩
      intro _ j hj
      have hj₀ : j = 0 := by omega
      simp [hj₀, h₀]
  | succ n ih =>
      obtain ⟨hcap, hsat⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have hlast := h n (Nat.lt_succ_self n)
      have hstep : g (n+1) ≤ b^(n+1) := calc
        _ ≤ b*g n := hlast
        _ ≤ b*b^n := mul_le_mul_of_nonneg_left hcap hb.le
        _ = _ := by rw [pow_succ']
      refine ⟨hstep, ?_⟩
      intro he j hj
      have hn : g n = b^n := by
        apply le_antisymm hcap
        rw [he, pow_succ'] at hlast
        exact le_of_mul_le_mul_left hlast hb
      by_cases hle : j ≤ n
      · exact hsat hn _ hle
      · have hj' : j = n+1 := by omega
        simpa only [hj'] using he

/-- The coefficient obtained by telescoping the allowed
positive calibration terms on the Boolean layers. -/
noncomputable def wernerCalibrationPrefix
    (b c e : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (c-e*(∑ r ∈ Finset.range (j+1), b^r*u r))/b^(j+1)

/-- The calibration coefficients reproduce the initial and
internal coefficients of the target polynomial. -/
theorem werner_calibration_prefix_recurrence (b c e : ℝ) (hb : b ≠ 0)
    (u : ℕ → ℝ) (j : ℕ) :
    b*wernerCalibrationPrefix b c e u 0 = c-e*u 0 ∧
      b*wernerCalibrationPrefix b c e u (j+1) -
        wernerCalibrationPrefix b c e u j = -e*u (j+1) := by
  constructor
  · simp [wernerCalibrationPrefix, hb, mul_div_cancel₀]
  · unfold wernerCalibrationPrefix
    rw [Finset.sum_range_succ (n := j+1)]
    rw [pow_succ b (j+1)]
    have hn : b^(j+1) ≠ 0 := pow_ne_zero _ hb
    field_simp [hb, hn] <;> ring

/-- A strict weighted pairing below zero sets the final coefficient
of the same calibration telescope. -/
theorem werner_calibration_prefix_terminal (b c e : ℝ) (hb : b ≠ 0)
    (u : ℕ → ℝ) (j : ℕ)
    (hc : c = b^(j+1)+e*(∑ r ∈ Finset.range (j+2), b^r*u r)) :
    wernerCalibrationPrefix b c e u j = 1+e*u (j+1) := by
  unfold wernerCalibrationPrefix
  rw [hc, Finset.sum_range_succ (n := j+1)]
  apply (div_eq_iff (pow_ne_zero _ hb)).2
  ring

/-- A bounded prefix and a bounded negative pairing make the
calibration multiplier nonnegative at the chosen scale. -/
theorem werner_calibration_prefix_nonnegative (b cap Δ L S : ℝ)
    (hb : 0 < b) (hc : 0 < cap) (hL : 0 < L)
    (hΔ : Δ ≤ L) (hS : S ≤ L) (j : ℕ) :
    0 ≤ (cap-(cap/(4*L))*Δ-(cap/(4*L))*S)/b^(j+1) := by
  apply div_nonneg _ (pow_nonneg hb.le _)
  have h₁ := mul_le_mul_of_nonneg_left hΔ (by positivity : 0 ≤ cap/(4*L))
  have h₂ := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ cap/(4*L))
  have hfix : cap/(4*L)*L = cap/4 := by field_simp [hL.ne']
  linarith only [hc, h₁, h₂, hfix]

/-- A finite deficit propagates through repeated copies of a block
and any remainder under submultiplicativity. -/
theorem werner_calibrated_block_bound (m : ℕ → ℝ) (b : ℝ)
    (hm : ∀ n, 0 ≤ m n)
    (hcap : ∀ n, m n ≤ b^n)
    (hsub : ∀ n k, m (n+k) ≤ m n*m k) (r s k : ℕ) :
    m (k*r+s) ≤ (m r)^k*b^s := by
  induction k with
  | zero => simpa using hcap s
  | succ k ih =>
      rw [show (k+1)*r+s = r+(k*r+s) by ring, pow_succ']
      calc
        _ ≤ m r*m (k*r+s) := hsub _ _
        _ ≤ m r*((m r)^k*b^s) := mul_le_mul_of_nonneg_left ih (hm _)
        _ = _ := by ring


/-- Choosing a prefix of minimal normalized moment gives lower
moment bounds throughout the conditioned suffix. -/
theorem werner_gauge_suffix_moment (g : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (N t j : ℕ) (ht : 0 < g t) (hj : t+j ≤ N)
    (hmin : ∀ k ≤ N, g t / b^t ≤ g k / b^k) :
    b^j ≤ g (t+j) / g t := by
  have hcross := (div_le_div_iff₀ (pow_pos hb t) (pow_pos hb (t+j))).1 (hmin _ hj)
  rw [pow_add] at hcross
  apply (le_div_iff₀ ht).2
  apply le_of_mul_le_mul_right _ (pow_pos hb t)
  calc
    _ = g t*(b^t*b^j) := by ring
    _ ≤ _ := hcross


/-- A positive quadratic form on a sum is bounded by twice the sum of its
values on the two components. This controls the cross terms of a local filter. -/
theorem werner_filter_quadratic_split {ι : Type*} [Fintype ι]
    (X : Matrix ι ι ℂ) (hX : X.PosSemidef) (u v : ι → ℂ)
    (a b : ℝ)
    (hu : (star u ⬝ᵥ X *ᵥ u).re ≤ a)
    (hv : (star v ⬝ᵥ X *ᵥ v).re ≤ b) :
    (star (u+v) ⬝ᵥ X *ᵥ (u+v)).re ≤ 2*(a+b) := by
  have hdiff := (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg (u-v))).1
  have hparallelogram :
      (star (u+v) ⬝ᵥ X *ᵥ (u+v)).re +
          (star (u-v) ⬝ᵥ X *ᵥ (u-v)).re =
        2*((star u ⬝ᵥ X *ᵥ u).re + (star v ⬝ᵥ X *ᵥ v).re) := by
    simp only [star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      Complex.add_re, Complex.sub_re]
    ring
  linarith only [hparallelogram, hdiff, hu, hv]

/-- Trace-one spectral weights above the white-noise cutoff fit in the
finite-rank part of the filter. -/
theorem werner_filter_head_rank {ι : Type*} [Fintype ι]
    (δ : ℝ) (hδ : 0 < δ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (s : Finset ι)
    (hs : ∀ i ∈ s, δ/(1+δ) ≤ p i) :
    (s.card : ℝ)-1 ≤ 1/δ := by
  classical
  have hweight : (s.card : ℝ)*(δ/(1+δ)) ≤ 1 := calc
    _ = ∑ i ∈ s, δ/(1+δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, p i := Finset.sum_le_sum hs
    _ ≤ ∑ i, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hp i)
    _ = 1 := hsum
  have hmul : (s.card : ℝ)*δ ≤ 1+δ := by
    rw [← mul_div_assoc] at hweight
    exact (div_le_iff₀ (by positivity : 0 < 1+δ)).1 hweight |>.trans_eq (one_mul _)
  apply (le_div_iff₀ hδ).2
  linarith only [hmul]

/-- The copy count makes the whole retained spectral part eligible for the
one-sided separability estimate. -/
theorem werner_filter_copy_budget (δ n r : ℝ) (hδ : 0 < δ)
    (hn : δ⁻¹^4 ≤ n) (hr : r-1 ≤ 1/δ) :
    (r-1)/Real.sqrt n ≤ δ := by
  have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hs : (δ⁻¹)^2 ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (show 0 ≤ (δ⁻¹)^2 by positivity)]
    apply Real.sqrt_le_sqrt
    calc
      _ = (δ⁻¹)^4 := by ring
      _ ≤ _ := hn
  have hspos : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) hs
  apply (div_le_iff₀ hspos).2
  calc
    r-1 ≤ 1/δ := hr
    _ = δ*(δ⁻¹)^2 := by field_simp
    _ ≤ δ*Real.sqrt n := mul_le_mul_of_nonneg_left hs hδ.le


/-- A conditional swap success probability of at least one quarter bounds
the next step of the negative exponential moment. -/
theorem werner_swap_moment_step (m₀ m₁ v : ℝ)
    (hv : v ≤ 1) (hprob : (m₀+m₁)/4 ≤ m₁) :
    m₀+v*m₁ ≤ (3/4+v/4)*(m₀+m₁) := by
  have h := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hprob)
  nlinarith only [h]

private theorem werner_swap_exponential_bound (s : ℝ) (hs : 0 ≤ s) :
    3/4+Real.exp (-s)/4 ≤ Real.exp (-s/4+s^2/8) := by
  have hp : 0 ≤ 1-s+s^2/2 := by nlinarith only [sq_nonneg (s-1)]
  have hquad := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hs) hp
  have hprod : 1 ≤ (1-s+s^2/2)*(1+s+s^2/2) := by
    nlinarith only [sq_nonneg (s^2)]
  have hneg : Real.exp (-s) ≤ 1-s+s^2/2 := by
    rw [Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (Real.exp_pos s)).2 (hprod.trans hquad)
  calc
    _ ≤ (-s/4+s^2/8)+1 := by linarith only [hneg]
    _ ≤ _ := Real.add_one_le_exp _

/-- Dominance by the separable swap-count law forces an exponential rank
bound when the observed mean falls below the negative-expectation cutoff. -/
theorem werner_swap_rank_bound_of_moments {ι : Type*} [Fintype ι]
    (N : ℕ) (δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (count p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hdom : ∀ i, p i ≤ r*q i)
    (hneg : ∑ i, p i*count i < (N : ℝ)*(1-3*δ)/4)
    (hsep : ∑ i, q i*Real.exp (-(3*δ)*count i) ≤
      (3/4+Real.exp (-(3*δ))/4)^N) :
    Real.exp (9/8*δ^2*(N : ℝ)) < r := by
  let s := 3*δ
  let u := -s/4+s^2/8
  have hs : 0 < s := by dsimp [s]; positivity
  have hsum : ∑ i, p i*(-s*count i) = -s*∑ i, p i*count i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hJ : Real.exp (-s*∑ i, p i*count i) ≤ ∑ i, p i*Real.exp (-s*count i) := by
    simpa only [smul_eq_mul, hsum] using
      (convexOn_exp.map_sum_le (t := Finset.univ) (w := p) (p := fun i => -s*count i)
        (fun i _ => hp i) hp₁ (fun _ _ => Set.mem_univ _))
  have hpow : (3/4+Real.exp (-s)/4)^N ≤ Real.exp ((N : ℝ)*u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (werner_swap_exponential_bound s hs.le) N
  have hupper : Real.exp (-s*∑ i, p i*count i) ≤ r*Real.exp ((N : ℝ)*u) := calc
    _ ≤ ∑ i, p i*Real.exp (-s*count i) := hJ
    _ ≤ ∑ i, r*(q i*Real.exp (-s*count i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdom i) (Real.exp_nonneg _)
    _ = r*(∑ i, q i*Real.exp (-s*count i)) := by rw [Finset.mul_sum]
    _ ≤ r*((3/4+Real.exp (-s)/4)^N) := mul_le_mul_of_nonneg_left hsep hr
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hr
  have hstrict : 9/8*δ^2*(N : ℝ)+(N : ℝ)*u < -s*∑ i, p i*count i := by
    have h := mul_lt_mul_of_neg_left hneg (neg_lt_zero.mpr hs)
    dsimp [u, s] at h ⊢
    nlinarith only [h]
  apply lt_of_mul_lt_mul_right _ (Real.exp_nonneg ((N : ℝ)*u))
  rw [← Real.exp_add]
  exact (Real.exp_lt_exp.mpr hstrict).trans_le hupper


private def wernerSwapReadoutPair (i : Fin 3) : Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 2)] i

private noncomputable def wernerSwapReadoutPhase (j : Fin 4) : ℂ :=
  ![1, -1, Complex.I, -Complex.I] j

private noncomputable def wernerSwapReadoutRay (i : Fin 3) (j : Fin 4) (a : Fin 3) : ℂ :=
  if a = (wernerSwapReadoutPair i).1 then 1
  else if a = (wernerSwapReadoutPair i).2 then wernerSwapReadoutPhase j
  else 0

/-- An entry of twice a normalized projector in the finite qutrit
measurement frame. -/
noncomputable def wernerSwapReadoutEntry (i : Fin 3) (j : Fin 4) (a b : Fin 3) : ℂ :=
  wernerSwapReadoutRay i j a * star (wernerSwapReadoutRay i j b)

set_option maxHeartbeats 16000000 in
/-- Dividing the scaled projectors by eight gives a qutrit POVM. -/
theorem werner_qutrit_swap_readout_normalized (a b : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 4, wernerSwapReadoutEntry i j a b) =
      if a = b then (8 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [wernerSwapReadoutEntry, wernerSwapReadoutRay, wernerSwapReadoutPair,
      wernerSwapReadoutPhase, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 16000000 in
/-- The two parties' measurement of the same qutrit ray gives the
effect \((I+F)/4\), after scaling the displayed sum by \(1/16\). -/
theorem werner_qutrit_swap_readout_frame (a b c d : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 4,
      wernerSwapReadoutEntry i j a b * wernerSwapReadoutEntry i j c d) =
      (if a = b ∧ c = d then (4 : ℂ) else 0) +
      (if a = d ∧ c = b then (4 : ℂ) else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [wernerSwapReadoutEntry, wernerSwapReadoutRay, wernerSwapReadoutPair,
      wernerSwapReadoutPhase, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]

/-- At the fixed dyadic noise size the exponential rank bound already
covers the retained filter once the number of copies reaches \(2^{528}\). -/
theorem werner_fixed_swap_filter_cutoff (δ : ℝ) (N : ℕ)
    (hδ : (1/2 : ℝ)^260 ≤ δ) (hN : 2^528 ≤ N) :
    (1+δ)/δ ≤ Real.exp (9/8*δ^2*(N : ℝ)) := by
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hcast : (2 : ℝ)^528 ≤ N := by exact_mod_cast hN
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1/2 : ℝ)^260) hδ 2
  have hinverse : (2 : ℝ)^260*(1/2 : ℝ)^260 = 1 := by
    rw [← mul_pow, show (2 : ℝ)*(1/2)=1 by norm_num, one_pow]
  have hfactor : (2 : ℝ)^528 = ((2 : ℝ)^260)^2*(2 : ℝ)^8 := by
    rw [← pow_mul, ← pow_add]
  have harith : (9/8 : ℝ)*(((1/2 : ℝ)^260)^2)*(2 : ℝ)^528 = 288 := calc
    _ = (9/8 : ℝ)*((2 : ℝ)^260*(1/2 : ℝ)^260)^2*(2 : ℝ)^8 := by
      rw [hfactor]
      ring
    _ = _ := by rw [hinverse]; norm_num
  have hcost : (261 : ℝ) ≤ 9/8*δ^2*(N : ℝ) := calc
    _ ≤ (9/8 : ℝ)*(((1/2 : ℝ)^260)^2)*(2 : ℝ)^528 := by rw [harith]; norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
      hcast (by positivity) (by positivity)
  have hi : 1/δ ≤ (2 : ℝ)^260 := (div_le_iff₀ hδpos).2 (calc
    (1 : ℝ) = (2 : ℝ)^260*((1/2 : ℝ)^260) := hinverse.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity))
  have htwo : (2 : ℝ)^260+1 ≤ (2 : ℝ)^261 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ)^260 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2) 260
    calc
      _ ≤ (2 : ℝ)^260+(2 : ℝ)^260 := add_le_add le_rfl hpow
      _ = (2 : ℝ)^260*2 := (mul_two _).symm
      _ = (2 : ℝ)^261 := (pow_succ (2 : ℝ) 260).symm
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [add_div, div_self hδpos.ne']
  calc
    _ ≤ (2 : ℝ)^260+1 := add_le_add hi le_rfl
    _ ≤ (2 : ℝ)^261 := htwo
    _ ≤ (Real.exp 1)^261 := pow_le_pow_left₀ (by norm_num) hexp _
    _ = Real.exp 261 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr hcost


/-- A diagonal entry of the reconstructed tensor changes by at most
four thirds per differing coordinate of the two readout strings. -/
theorem werner_readout_product_distance {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ι → Bool → ℝ) (x y : ι → Bool)
    (hz : ∀ i b, |z i b| ≤ 1) (hd : ∀ i, |z i false-z i true| ≤ 4/3) :
    |(∏ i ∈ s, z i (x i))-(∏ i ∈ s, z i (y i))| ≤
      (4/3 : ℝ)*∑ i ∈ s, if x i = y i then (0 : ℝ) else 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      let X := ∏ j ∈ s, z j (x j)
      let Y := ∏ j ∈ s, z j (y j)
      have hY : |Y| ≤ 1 := by
        dsimp [Y]
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hz j _)
      have ha : |z i (x i)-z i (y i)| ≤ (4/3 : ℝ)*(if x i = y i then 0 else 1) := by
        cases x i <;> cases y i
        · simp
        · simpa using hd i
        · rw [abs_sub_comm]
          simpa using hd i
        · simp
      change |z i (x i)*X-z i (y i)*Y| ≤ _
      calc
        _ = |z i (x i)*(X-Y)+(z i (x i)-z i (y i))*Y| := by congr 1; ring
        _ ≤ |z i (x i)*(X-Y)|+|(z i (x i)-z i (y i))*Y| := abs_add_le _ _
        _ ≤ |X-Y|+|z i (x i)-z i (y i)| := by
          rw [abs_mul, abs_mul]
          apply add_le_add
          · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz i _) (abs_nonneg (X-Y))
          · simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hY (abs_nonneg (z i (x i)-z i (y i)))
        _ ≤ _ := by
          change |X-Y| ≤ _ at ih
          linarith only [ih, ha]

/-- The Hamming cost of a finite coupling controls the difference of
the reconstructed Bell-pattern entries. -/
theorem werner_readout_coupled_entry_bound {ι κ : Type*}
    [DecidableEq ι] [Fintype κ] (s : Finset ι)
    (z : ι → Bool → ℝ) (x y : κ → ι → Bool)
    (hz : ∀ i b, |z i b| ≤ 1) (hd : ∀ i, |z i false-z i true| ≤ 4/3)
    (w : κ → ℝ) (hw : ∀ a, 0 ≤ w a) (B : ℝ)
    (hB : (∑ a, w a*(∑ i ∈ s, if x a i = y a i then (0 : ℝ) else 1)) ≤ 3*B/4) :
    |(∑ a, w a*(∏ i ∈ s, z i (x a i)))-(∑ a, w a*(∏ i ∈ s, z i (y a i)))| ≤ B := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, |w a*(∏ i ∈ s, z i (x a i))-w a*(∏ i ∈ s, z i (y a i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (4/3 : ℝ)*(w a*(∑ i ∈ s, if x a i = y a i then (0 : ℝ) else 1)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw a)]
      calc
        _ ≤ w a*((4/3 : ℝ)*∑ i ∈ s, if x a i = y a i then (0 : ℝ) else 1) :=
          mul_le_mul_of_nonneg_left (werner_readout_product_distance s z (x a) (y a) hz hd) (hw a)
        _ = _ := by ring
    _ = (4/3 : ℝ)*∑ a, w a*(∑ i ∈ s, if x a i = y a i then (0 : ℝ) else 1) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by linarith only [hB]

/-- A uniform decrease while a one-site moment is above a threshold
gives a finite cutoff for the hierarchy. -/
theorem werner_one_site_threshold_drop (g : ℕ → ℝ) (hg : Antitone g)
    (start stride steps : ℕ) (β ε : ℝ)
    (hstep : ∀ j, β ≤ g j → ε ≤ g j-g (j+stride))
    (hbudget : g start-β < (steps : ℝ)*ε) :
    g (start+steps*stride) < β := by
  by_contra! hcut
  have hprefix : ∀ j ≤ steps, β ≤ g (start+j*stride) := fun j hj =>
    hcut.trans (hg (Nat.add_le_add_left (Nat.mul_le_mul_right stride hj) start))
  have hiter : ∀ j ≤ steps, g (start+j*stride) ≤ g start-(j : ℝ)*ε := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        have hj' := Nat.le_of_succ_le hj
        have h := hstep _ (hprefix j hj')
        rw [show start+(j+1)*stride = (start+j*stride)+stride by ring]
        push_cast
        linarith only [ih hj', h]
  linarith only [hcut, hiter steps le_rfl, hbudget]


/-- A two-dimensional plane obtained by deleting one of the finite qutrit
readout rays. -/
noncomputable def wernerReadoutPlaneEntry (i : Fin 3) (j : Fin 4) (a b : Fin 3) : ℂ :=
  (if a = b then 1 else 0)-wernerSwapReadoutEntry i j a b/2

/-- The complement-plane products average to the same identity and swap
coordinates as the ray products. -/
theorem werner_readout_plane_frame (a b c d : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 4,
      wernerReadoutPlaneEntry i j a b * wernerReadoutPlaneEntry i j c d) =
      (if a = b ∧ c = d then (5 : ℂ) else 0) +
      (if a = d ∧ c = b then (1 : ℂ) else 0) := by
  let x : ℂ := if a = b then 1 else 0
  let y : ℂ := if c = d then 1 else 0
  let e : Fin 3 → Fin 4 → ℂ := fun i j => wernerSwapReadoutEntry i j a b
  let f : Fin 3 → Fin 4 → ℂ := fun i j => wernerSwapReadoutEntry i j c d
  have hprod : x*y = if a = b ∧ c = d then (1 : ℂ) else 0 := by
    by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [x,y,hab,hcd]
  have he : (∑ i, ∑ j, e i j) = 8*x := by
    dsimp [e,x]
    rw [werner_qutrit_swap_readout_normalized]
    split <;> norm_num
  have hf : (∑ i, ∑ j, f i j) = 8*y := by
    dsimp [f,y]
    rw [werner_qutrit_swap_readout_normalized]
    split <;> norm_num
  have hcross : (∑ i, ∑ j, e i j*f i j) =
      4*(x*y)+(if a = d ∧ c = b then (4 : ℂ) else 0) := by
    dsimp [e,f]
    rw [werner_qutrit_swap_readout_frame, hprod]
    split_ifs <;> norm_num
  have hconst : (∑ _ : Fin 3, ∑ _ : Fin 4, x*y) = 12*(x*y) := by
    simp [Finset.sum_const, nsmul_eq_mul] <;> ring
  have hleft : (∑ i, ∑ j, (x/2)*f i j) = (x/2)*(8*y) := by
    simp only [← Finset.mul_sum, hf]
  have hright : (∑ i, ∑ j, e i j*(y/2)) = (8*x)*(y/2) := by
    simp only [← Finset.sum_mul, he]
  have hboth : (∑ i, ∑ j, (1/4 : ℂ)*(e i j*f i j)) =
      (1/4 : ℂ)*(4*(x*y)+(if a = d ∧ c = b then (4 : ℂ) else 0)) := by
    simp only [← Finset.mul_sum, hcross]
  change (∑ i, ∑ j, (x-e i j/2)*(y-f i j/2)) = _
  calc
    _ = ∑ i, ∑ j, (x*y-(x/2)*f i j-e i j*(y/2)+(1/4 : ℂ)*(e i j*f i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 5*(x*y)+(if a = d ∧ c = b then (1 : ℂ) else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hconst,hleft,hright,hboth]
      split_ifs <;> ring
    _ = _ := by rw [hprod]; split_ifs <;> norm_num

/-- A finite sum of embedded \(2I-F\) terms on the frame planes. -/
theorem werner_readout_plane_kernel_sum (a b c d : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 4,
      (2*(wernerReadoutPlaneEntry i j a c * wernerReadoutPlaneEntry i j b d) -
        wernerReadoutPlaneEntry i j a d * wernerReadoutPlaneEntry i j b c)) =
      (if a = c ∧ b = d then (9 : ℂ) else 0) -
      (if a = d ∧ b = c then (3 : ℂ) else 0) := by
  calc
    _ = 2*(∑ i : Fin 3, ∑ j : Fin 4,
          wernerReadoutPlaneEntry i j a c * wernerReadoutPlaneEntry i j b d) -
        (∑ i : Fin 3, ∑ j : Fin 4,
          wernerReadoutPlaneEntry i j a d * wernerReadoutPlaneEntry i j b c) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      rw [werner_readout_plane_frame, werner_readout_plane_frame]
      split_ifs <;> norm_num

/-- The twelve branch kernels at the weaker parameter average exactly
to a positive multiple of the target physical Werner kernel. -/
theorem werner_readout_average_physical_core (t : ℂ) (ht : 1+t ≠ 0)
    (a b c d : Fin 3) :
    let u := 4*t/(3*(1+t))
    ((∑ i : Fin 3, ∑ j : Fin 4,
      ((if a = c ∧ b = d then 1 else 0) -
        u*(if a = d ∧ b = c then 1 else 0) -
        u*(2*(wernerReadoutPlaneEntry i j a c * wernerReadoutPlaneEntry i j b d) -
          wernerReadoutPlaneEntry i j a d * wernerReadoutPlaneEntry i j b c)))/12) =
      ((if a = c ∧ b = d then 1 else 0) - t*(if a = d ∧ b = c then 1 else 0))/(1+t) := by
  dsimp only
  let u := 4*t/(3*(1+t))
  let p : ℂ := if a = c ∧ b = d then 1 else 0
  let q : ℂ := if a = d ∧ b = c then 1 else 0
  let r := p-u*q
  let J : Fin 3 → Fin 4 → ℂ := fun i j =>
    2*(wernerReadoutPlaneEntry i j a c * wernerReadoutPlaneEntry i j b d) -
      wernerReadoutPlaneEntry i j a d * wernerReadoutPlaneEntry i j b c
  change ((∑ i, ∑ j, (r-u*J i j))/12) = (p-t*q)/(1+t)
  have hconst : (∑ _ : Fin 3, ∑ _ : Fin 4, r) = 12*r := by
    simp [Finset.sum_const, nsmul_eq_mul] <;> ring
  have hsplit : (∑ i, ∑ j, (r-u*J i j)) =
      (∑ _ : Fin 3, ∑ _ : Fin 4, r)-u*(∑ i, ∑ j, J i j) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hJ : (∑ i, ∑ j, J i j) = 9*p-3*q := by
    dsimp [J]
    rw [werner_readout_plane_kernel_sum]
    dsimp [p,q]
    split_ifs <;> norm_num
  rw [hsplit,hconst,hJ]
  dsimp [r,u]
  field_simp [ht] <;> ring

/-- Choice of hopping coefficient for a freely chosen mismatch weight.
The finite branch average then has the fixed Werner parameter. -/
theorem werner_weighted_star_parameter (γ s : ℝ) (hγ : 8-γ ≠ 0) :
    let h := 1+3*γ*(3+2*s)/(2*(8-γ))
    2*s+6*h-3 = ((1+γ)/3)*(7+6*s+2*h) := by
  dsimp only
  field_simp [hγ] <;> ring


/-- The vacuum line in computational coordinates. -/
def wernerVacuumLine : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun a => if a = 0 then 1 else 0

/-- A unitary sending the vacuum line to the selected readout ray.
The scalar \((1+\mathrm{i})/2\) gives normalized columns with Gaussian
rational entries. -/
noncomputable def wernerReadoutUnitary (i : Fin 3) (j : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b =>
    if b = 0 then ((1+Complex.I)/2)*wernerSwapReadoutRay i j a
    else if b = 1 then
      ((1+Complex.I)/2)*
        (if a = (wernerSwapReadoutPair i).1 then 1
          else if a = (wernerSwapReadoutPair i).2 then -wernerSwapReadoutPhase j
          else 0)
    else if a = (![2,1,0] : Fin 3 → Fin 3) i then 1 else 0

set_option maxHeartbeats 16000000 in
theorem werner_readout_unitary_mul_conjTranspose (i : Fin 3) (j : Fin 4) :
    wernerReadoutUnitary i j * (wernerReadoutUnitary i j)ᴴ = 1 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;>
    norm_num [wernerReadoutUnitary, wernerSwapReadoutRay, wernerSwapReadoutPair,
      wernerSwapReadoutPhase, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem werner_readout_unitary_vacuum (i : Fin 3) (j : Fin 4) (a b : Fin 3) :
    (wernerReadoutUnitary i j * wernerVacuumLine * (wernerReadoutUnitary i j)ᴴ) a b =
      wernerSwapReadoutEntry i j a b/2 := by
  have hU (c : Fin 3) :
      wernerReadoutUnitary i j c 0 = ((1+Complex.I)/2)*wernerSwapReadoutRay i j c := by
    simp [wernerReadoutUnitary]
  have hscalar : ((1+Complex.I)/2 : ℂ)*star ((1+Complex.I)/2 : ℂ) = 1/2 := by
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [Matrix.mul_apply]
  simp only [wernerVacuumLine, Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hU,hU, star_mul]
  calc
    _ = (((1+Complex.I)/2 : ℂ)*star ((1+Complex.I)/2 : ℂ)) *
          (wernerSwapReadoutRay i j a * star (wernerSwapReadoutRay i j b)) := by ring
    _ = _ := by rw [hscalar]; unfold wernerSwapReadoutEntry; ring

end WernerNPT
