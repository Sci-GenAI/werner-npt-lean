import WernerNPT.EvenRainbow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace WernerNPT

local notation "markerKernel" => oneCopyCoefficient

/-- Keeping or tracing a copy gives the two summands of the local kernel. -/
theorem marker_tensor_expansion {ι : Type*} [DecidableEq ι] (sites : Finset ι)
    (t : ℝ) (a b c d : ι → Fin 3) :
    (∏ i ∈ sites, markerKernel t (a i) (b i) (c i) (d i)) =
      ∑ traced ∈ sites.powerset, (-t) ^ traced.card *
        (∏ i ∈ traced, if a i = b i ∧ c i = d i then (1 : ℝ) else 0) *
        ∏ i ∈ sites \ traced, if a i = c i ∧ b i = d i then (1 : ℝ) else 0 := by
  let keep := fun i => if a i = c i ∧ b i = d i then (1 : ℝ) else 0
  let trace := fun i => if a i = b i ∧ c i = d i then (1 : ℝ) else 0
  calc
    _ = ∏ i ∈ sites, ((-t) * trace i + keep i) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : a i = b i ∧ c i = d i
      · simp [oneCopyCoefficient, trace, keep, hi, sub_eq_add_neg, add_comm]
      · simp [oneCopyCoefficient, trace, keep, hi]
    _ = ∑ traced ∈ sites.powerset,
        (∏ i ∈ traced, (-t) * trace i) * ∏ i ∈ sites \ traced, keep i :=
      Finset.prod_add (fun i => (-t) * trace i) keep sites
    _ = _ := by
      apply Finset.sum_congr rfl
      intro traced _
      rw [Finset.prod_mul_distrib]
      simp [trace, keep]

/-- Each position supplies two different symbols. The chosen label receives
zero and all other labels receive a nonzero symbol. -/
def separatingMarker {ι : Type*} [DecidableEq ι] (pivot label : ι × Bool) : Fin 3 :=
  if label.1 = pivot.1 then
    if label.2 = pivot.2 then 0 else 1
  else if label.2 then 2 else 1

theorem separatingMarker_unequal_pair {ι : Type*} [DecidableEq ι]
    (pivot : ι × Bool) (i : ι) :
    separatingMarker pivot (i, false) ≠ separatingMarker pivot (i, true) := by
  by_cases hi : i = pivot.1
  · cases hp : pivot.2 <;> simp [separatingMarker, hi, hp]
  · simp [separatingMarker, hi]

theorem separatingMarker_pivot_ne {ι : Type*} [DecidableEq ι]
    (pivot label : ι × Bool) (h : pivot ≠ label) :
    separatingMarker pivot pivot ≠ separatingMarker pivot label := by
  have hzero : separatingMarker pivot pivot = 0 := by simp [separatingMarker]
  rw [hzero]
  by_cases hi : label.1 = pivot.1
  · have hb : label.2 ≠ pivot.2 := by
      intro hbit
      exact h (Prod.ext hi.symm hbit.symm)
    simp [separatingMarker, hi, hb]
  · cases hb : label.2 <;> simp [separatingMarker, hi, hb]

theorem marker_pivot_left_vanish (t : ℝ) (a b c d : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) : markerKernel t a b c d = 0 := by
  simp [oneCopyCoefficient, hab, hac]

theorem marker_pivot_right_vanish (t : ℝ) (a b c d : Fin 3)
    (hab : a ≠ b) (hbd : b ≠ d) : markerKernel t a b c d = 0 := by
  simp [oneCopyCoefficient, hab, hbd]

/-- A non-diagonal ordered pair of distinct labels can be separated from
any other ordered pair. All marker choices still obey the unequal-symbol rule. -/
theorem marker_cross_can_vanish {ι : Type*} [DecidableEq ι]
    (t : ℝ) (a b c d : ι × Bool) (hab : a ≠ b) (hp : (a, b) ≠ (c, d)) :
    ∃ marker : ι × Bool → Fin 3,
      (∀ i, marker (i, false) ≠ marker (i, true)) ∧
        markerKernel t (marker a) (marker b) (marker c) (marker d) = 0 := by
  by_cases hac : a = c
  · have hbd : b ≠ d := fun h => hp (Prod.ext hac h)
    let marker := separatingMarker b
    refine ⟨marker, separatingMarker_unequal_pair b, ?_⟩
    have hmab : marker a ≠ marker b := (separatingMarker_pivot_ne b a hab.symm).symm
    have hmbd : marker b ≠ marker d := separatingMarker_pivot_ne b d hbd
    exact marker_pivot_right_vanish t _ _ _ _ hmab hmbd
  · let marker := separatingMarker a
    refine ⟨marker, separatingMarker_unequal_pair a, ?_⟩
    have hmab : marker a ≠ marker b := separatingMarker_pivot_ne a b hab
    have hmac : marker a ≠ marker c := separatingMarker_pivot_ne a c hac
    exact marker_pivot_left_vanish t _ _ _ _ hmab hmac

theorem markerKernel_same_entry (t : ℝ) (a b : Fin 3) :
    markerKernel t a b a b = if a = b then 1 - t else 1 := by
  by_cases h : a = b <;> simp [oneCopyCoefficient, h]

/-- Equal symbols contribute the only damping to a self-pairing. -/
theorem marker_self_tensor_weight {ι : Type*} (sites : Finset ι)
    (t : ℝ) (a b : ι → Fin 3) :
    (∏ i ∈ sites, markerKernel t (a i) (b i) (a i) (b i)) =
      (1 - t) ^ (sites.filter fun i => a i = b i).card := by
  simp_rw [markerKernel_same_entry]
  rw [Finset.prod_ite]
  simp

theorem markerKernel_diagonal_bound (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ 1 / 2)
    (a c : Fin 3) : |markerKernel t a a c c| ≤ 1 - t := by
  by_cases h : a = c
  · simp [oneCopyCoefficient, h, abs_of_nonneg (show 0 ≤ 1 - t by linarith)]
  · simp [oneCopyCoefficient, h, abs_of_nonneg ht]
    linarith

/-- The matrix element between two diagonal flag terms loses one factor
of at most 1 - t at every unused copy. -/
theorem marker_diagonal_tensor_bound {ι : Type*} (sites : Finset ι)
    (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ 1 / 2) (a c : ι → Fin 3) :
    |∏ i ∈ sites, markerKernel t (a i) (a i) (c i) (c i)| ≤
      (1 - t) ^ sites.card := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ sites, (1 - t) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun i _ => markerKernel_diagonal_bound t ht hle (a i) (c i))
    _ = _ := by simp

/-- Summing the permutation translates gives vectors fixed by the group
before forming the projector. -/
theorem marker_orbit_sum_fixed {G V : Type*} [Group G] [Fintype G] [AddCommMonoid V]
    (action : G → V →+ V)
    (hact : ∀ g h x, action (g * h) x = action g (action h x)) (g : G) (x : V) :
    action g (∑ h : G, action h x) = ∑ h : G, action h x := by
  rw [map_sum]
  simp_rw [← hact]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => action h x)

theorem marker_orbit_sum_sign {G V : Type*} [Group G] [Fintype G] [AddCommMonoid V]
    [Module ℝ V] (action : G → V →ₗ[ℝ] V)
    (hact : ∀ g h x, action (g * h) x = action g (action h x))
    (χ : G →* ℝ) (hχ : ∀ h, χ h * χ h = 1) (g : G) (x : V) :
    action g (∑ h : G, χ h • action h x) = χ g • ∑ h : G, χ h • action h x := by
  rw [map_sum]
  simp_rw [LinearMap.map_smul, ← hact]
  have hsign (h : G) : χ g * χ (g * h) = χ h := by
    rw [map_mul, ← mul_assoc, hχ, one_mul]
  calc
    _ = ∑ h : G, χ g • (χ (g * h) • action (g * h) x) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [smul_smul, hsign]
    _ = _ := by
      rw [← Finset.smul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => χ h • action h x)

/-- Relative margin after normalizing the encoded columns. -/
theorem marker_projector_margin (L scale δ q loss total : ℝ) (hL : 0 < L) (hscale : 0 < scale)
    (hq : q ≤ -(δ * scale ^ 2) / 4) (hloss : loss ≤ δ / (4 * L))
    (htotal : total ≤ 2 * L * q + (L * scale) ^ 2 * loss) :
    total / (L * scale) ^ 2 ≤ -(δ / (4 * L)) := by
  have hLscale : 0 < (L * scale) ^ 2 := pow_pos (mul_pos hL hscale) _
  apply (div_le_iff₀ hLscale).2
  calc
    total ≤ 2 * L * q + (L * scale) ^ 2 * loss := htotal
    _ ≤ 2 * L * (-(δ * scale ^ 2) / 4) + (L * scale) ^ 2 * (δ / (4 * L)) :=
      add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
        (mul_le_mul_of_nonneg_left hloss hLscale.le)
    _ = _ := by field_simp; ring

theorem marker_two_equalities_bound (p q : ℝ) (hp : p ≤ 1 / 3) (hq : q ≤ 1 / 3) :
    (1 / 3 : ℝ) ≤ 1 - p - q := by
  linarith

/-- Two balanced-weight code words move many pairs in common. -/
theorem marker_code_common_support {ι : Type*} [DecidableEq ι]
    (m : ℕ) (a b : Finset ι) (ha : 2 * m ≤ 5 * a.card) (hb : 2 * m ≤ 5 * b.card)
    (hdiff : 5 * ((a \ b).card + (b \ a).card) ≤ 3 * m) :
    m ≤ 10 * (a ∩ b).card := by
  have hab := Finset.card_sdiff_add_card_inter a b
  have hba := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm b a] at hba
  omega

private theorem marker_select_by_deletion {ι : Type*} [DecidableEq ι]
    (neighbors : ι → Finset ι) (width : ℕ)
    (hself : ∀ i, i ∈ neighbors i)
    (hsymm : ∀ i j, j ∈ neighbors i → i ∈ neighbors j)
    (hwidth : ∀ i, (neighbors i).card ≤ width) (sites : Finset ι) :
    ∃ chosen ⊆ sites,
      (∀ i ∈ chosen, ∀ j ∈ chosen, i ≠ j → j ∉ neighbors i) ∧
      sites.card ≤ width * chosen.card := by
  refine Finset.strongInductionOn sites ?_
  intro current ih
  by_cases hempty : current = ∅
  · subst current
    exact ⟨∅, by simp, by simp, by simp⟩
  · obtain ⟨first, hfirst⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let rest := current \ neighbors first
    have hrest : rest ⊂ current := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      have hmem : first ∈ rest := heq.symm ▸ hfirst
      exact (Finset.mem_sdiff.mp hmem).2 (hself first)
    obtain ⟨chosen, hchosen, hpair, hsize⟩ := ih rest hrest
    have hfirst_not : first ∉ chosen := fun h =>
      (Finset.mem_sdiff.mp (hchosen h)).2 (hself first)
    refine ⟨insert first chosen, Finset.insert_subset hfirst
      (hchosen.trans Finset.sdiff_subset), ?_, ?_⟩
    · intro i hi j hj hij
      by_cases hif : i = first
      · subst i
        have hj' := (Finset.mem_insert.mp hj).resolve_left hij.symm
        exact (Finset.mem_sdiff.mp (hchosen hj')).2
      · have hi' := (Finset.mem_insert.mp hi).resolve_left hif
        by_cases hjf : j = first
        · subst j
          exact fun hh => (Finset.mem_sdiff.mp (hchosen hi')).2 (hsymm i first hh)
        · exact hpair i hi' j ((Finset.mem_insert.mp hj).resolve_left hjf) hij
    · calc
        current.card = rest.card + (current ∩ neighbors first).card :=
          (Finset.card_sdiff_add_card_inter current (neighbors first)).symm
        _ ≤ width * chosen.card + width := add_le_add hsize
          ((Finset.card_le_card Finset.inter_subset_right).trans (hwidth first))
        _ = width * (insert first chosen).card := by
          rw [Finset.card_insert_of_notMem hfirst_not, Nat.mul_add, Nat.mul_one]

/-- For a fixed list of permutation roles, choosing one site excludes
at most the square of the number of roles from the next choice. -/
theorem marker_select_disjoint_preimages {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq ι] (roles : κ → ι ≃ ι) (sites : Finset ι) :
    ∃ chosen ⊆ sites,
      (∀ i ∈ chosen, ∀ j ∈ chosen, i ≠ j →
        ∀ a b, (roles a).symm i ≠ (roles b).symm j) ∧
      sites.card ≤ (Fintype.card κ * Fintype.card κ) * chosen.card := by
  classical
  let neighbors := fun i => (Finset.univ : Finset (κ × κ)).image
    (fun p => roles p.2 ((roles p.1).symm i))
  have hmem (i j : ι) : j ∈ neighbors i ↔
      ∃ a b, (roles a).symm i = (roles b).symm j := by
    change j ∈ Finset.univ.image (fun p : κ × κ => roles p.2 ((roles p.1).symm i)) ↔ _
    constructor
    · intro hj
      obtain ⟨⟨a, b⟩, _, heq⟩ := Finset.mem_image.mp hj
      exact ⟨a, b, ((Equiv.symm_apply_eq (roles b)).2 heq.symm).symm⟩
    · rintro ⟨a, b, heq⟩
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, ?_⟩
      simp [heq]
  have hself (i : ι) : i ∈ neighbors i := by
    obtain ⟨a⟩ := ‹Nonempty κ›
    exact (hmem i i).mpr ⟨a, a, rfl⟩
  have hsymm (i j : ι) (h : j ∈ neighbors i) : i ∈ neighbors j := by
    obtain ⟨a, b, heq⟩ := (hmem i j).mp h
    exact (hmem j i).mpr ⟨b, a, heq.symm⟩
  have hwidth (i : ι) : (neighbors i).card ≤ Fintype.card κ * Fintype.card κ := by
    simpa [neighbors, Fintype.card_prod] using
      (Finset.card_image_le (s := (Finset.univ : Finset (κ × κ)))
        (f := fun p => roles p.2 ((roles p.1).symm i)))
  obtain ⟨chosen, hchosen, hpair, hsize⟩ :=
    marker_select_by_deletion neighbors _ hself hsymm hwidth sites
  exact ⟨chosen, hchosen,
    fun i hi j hj hij a b he => hpair i hi j hj hij ((hmem i j).2 ⟨a, b, he⟩),
    hsize⟩

theorem marker_probability_constants :
    (2 : ℚ) * (5 / 6) ^ 6 < 7 / 10 ∧
      (4 : ℚ) / 8000 < 1 / 1080 ∧
      (2 : ℚ) / 8000 < 1 / 3200 ∧
      (1 : ℚ) / 8000 < 1 / 2880 ∧
      (22 : ℚ) / 2 ^ 20 < 1 / 4000 := by
  norm_num

theorem pair_swap_sector_eigenvalues (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ 2 / 5) :
    0 ≤ 1 - (5 / 2) * t ∧ 0 ≤ 1 - t / 2 ∧ 0 ≤ 1 - (3 / 2) * t ∧
      (1 / 3 : ℝ) ≤ 1 - 4 * t + 6 * t ^ 2 ∧
      (2 / 3 : ℝ) ≤ 1 - 2 * t + 3 * t ^ 2 := by
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · nlinarith [sq_nonneg (t - 1 / 3)]
  · nlinarith [sq_nonneg (t - 1 / 3)]

theorem pair_swap_sector_crossing :
    (5 / 2 : ℚ) - 2 * (2 / 5) * (25 / 8) = 0 ∧
      (1 / 2 : ℚ) - 2 * (2 / 5) * (1 / 8) = 2 / 5 ∧
      -(2 : ℚ) * (2 / 5) * (5 / 4) * (1 / 4) * 2 = -1 / 2 ∧
      (0 : ℚ) * (2 / 5) - (-1 / 2) ^ 2 = -1 / 4 := by
  norm_num

end WernerNPT
