import WernerNPT.WernerTailTransport
import WernerNPT.WernerFixedQutritFiniteReserve

open Matrix
open scoped BigOperators

namespace WernerNPT

private def wernerCopyIndex {ι κ : Type*} (e : ι ≃ κ) :
    NPT.Idx κ 3 ≃ NPT.Idx ι 3 where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Renaming the copies does not change the unnormalized quadratic. -/
theorem werner_q_copy_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (t : ℝ) (ht : 0 < 9-3*t)
    (C : NPT.Op ι 3) :
    NPT.q t (C.submatrix (wernerCopyIndex e) (wernerCopyIndex e)) = NPT.q t C := by
  let u := Equiv.prodCongr (wernerCopyIndex e) (wernerCopyIndex e)
  let D := C.submatrix (wernerCopyIndex e) (wernerCopyIndex e)
  have hK (a b : QutritBipartiteIndex κ) :
      tensorWernerPartialTranspose (tensorQutritWerner t) a b =
        tensorWernerPartialTranspose (tensorQutritWerner t) (u a) (u b) := by
    rw [tensor_pt_entry, tensor_pt_entry, Fintype.card_congr e]
    congr 1
    apply Fintype.prod_equiv e.symm
    intro j
    simp [u, wernerCopyIndex]
  have hE :
      wernerPhysicalExpectation (tensorWernerPartialTranspose (tensorQutritWerner t))
        (fun p : QutritBipartiteIndex κ => D p.1 p.2) =
      wernerPhysicalExpectation (tensorWernerPartialTranspose (tensorQutritWerner t))
        (fun p : QutritBipartiteIndex ι => C p.1 p.2) := by
    unfold wernerPhysicalExpectation
    simp only [hK, D, Matrix.submatrix_apply]
    let f (a b : QutritBipartiteIndex ι) :=
      tensorWernerPartialTranspose (tensorQutritWerner t) a b *
        (starRingEnd ℂ (C a.1 a.2)*C b.1 b.2).re
    change (∑ a : QutritBipartiteIndex κ, ∑ b : QutritBipartiteIndex κ, f (u a) (u b)) =
      ∑ a : QutritBipartiteIndex ι, ∑ b : QutritBipartiteIndex ι, f a b
    calc
      _ = ∑ a : QutritBipartiteIndex κ, ∑ b : QutritBipartiteIndex ι, f (u a) b :=
        Finset.sum_congr rfl fun a _ => Equiv.sum_comp u (f (u a))
      _ = _ := Equiv.sum_comp u (fun a => ∑ b, f a b)
  rw [tensor_werner_expectation_eq_q, tensor_werner_expectation_eq_q,
    Fintype.card_congr e] at hE
  exact (div_left_inj' (pow_ne_zero _ ht.ne')).mp hE

private theorem werner_rank_two_copy_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {C : NPT.Op ι 3} (hC : NPT.RankLE2 C) :
    NPT.RankLE2 (C.submatrix (wernerCopyIndex e) (wernerCopyIndex e)) := by
  obtain ⟨A,B,rfl⟩ := hC
  exact ⟨A.submatrix (wernerCopyIndex e) id, B.submatrix (wernerCopyIndex e) id, rfl⟩

private theorem werner_q_zero (t : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NPT.q t (0 : NPT.Op ι 3) = 0 := by
  simp [NPT.q, NPT.frobSq, NPT.ptrace]

private theorem werner_q_no_sites (t : ℝ) (C : NPT.Op (Fin 0) 3) :
    NPT.q t C = NPT.frobSq C := by
  unfold NPT.q
  rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
  · simp [NPT.ptrace_empty]
  · intro J _ hJ
    exact (hJ (by ext i; exact Fin.elim0 i)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem relative_descent_step (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x*(1+(2/x^(n+1)-1))-1 = 2/x^n-1 := by
  have hxpow : x^n ≠ 0 := pow_ne_zero _ hx.ne'
  rw [pow_succ]
  field_simp [hx.ne', hxpow]
  ring

/-- Repeated physical product contraction gives an unconditional comparison
of the signed and absolute tensor values on the original rank-two input. -/
theorem werner_rank_two_descent_bound (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (n : ℕ) (C : NPT.Op (Fin n) 3) (hC : NPT.RankLE2 C) :
    (2/(1+2*γ)^n-1)*NPT.q ((1-γ)/3) C ≤ NPT.q ((1+γ)/3) C := by
  induction n with
  | zero => norm_num [werner_q_no_sites]
  | succ n ih =>
      classical
      by_cases h0 : C = 0
      · simp [h0, werner_q_zero]
      let e : Fin (n+1) ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by simp [Nat.add_comm])
      let E := C.submatrix (wernerCopyIndex e) (wernerCopyIndex e)
      have hE : NPT.RankLE2 E := werner_rank_two_copy_reindex e hC
      have hE0 : E ≠ 0 := by
        intro h
        apply h0
        ext i j
        have hij := congrArg (fun M : NPT.Op (Unit ⊕ Fin n) 3 =>
          M ((wernerCopyIndex e).symm i) ((wernerCopyIndex e).symm j)) h
        simpa only [E, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.zero_apply] using hij
      have hqAbs := werner_q_copy_reindex e ((1-γ)/3) (by linarith) C
      have hqSigned := werner_q_copy_reindex e ((1+γ)/3) (by linarith) C
      change NPT.q ((1-γ)/3) E = NPT.q ((1-γ)/3) C at hqAbs
      change NPT.q ((1+γ)/3) E = NPT.q ((1+γ)/3) C at hqSigned
      rw [← hqAbs, ← hqSigned]
      let U := NPT.q ((1-γ)/3) E
      let S := NPT.q ((1+γ)/3) E
      let a := S/U
      have hU : 0 < U := werner_absolute_q_pos γ hγ hγ' E hE0
      have hsign : |S| ≤ U := werner_signed_abs_bound γ hγ.le hγ' E
      have ha : -1 ≤ a := (le_div_iff₀ hU).mpr (by simpa using (abs_le.mp hsign).1)
      have hin : S ≤ a*U := by dsimp only [a]; rw [div_mul_cancel₀ _ hU.ne']
      obtain ⟨k,hD,hD₀,hDstep⟩ :=
        werner_relative_site_erasure γ a hγ.le hγ' ha E hE hU hin
      let D := wernerSiteProductContraction E (wernerQutritFrameLeft k) (wernerQutritFrameRight k)
      have hDlow := ih D hD
      have hcoeff : 2/(1+2*γ)^n-1 ≤ (1+2*γ)*(1+a)-1 :=
        le_of_mul_le_mul_right (hDlow.trans hDstep) hD₀
      have hx : 0 < 1+2*γ := by positivity
      rw [← relative_descent_step (1+2*γ) hx n] at hcoeff
      change (2/(1+2*γ)^(n+1)-1)*U ≤ S
      apply (le_div_iff₀ hU).mp
      change 2/(1+2*γ)^(n+1)-1 ≤ a
      have he : (1+2*γ)*(1+(2/(1+2*γ)^(n+1)-1)) ≤ (1+2*γ)*(1+a) :=
        by linarith only [hcoeff]
      have hs := le_of_mul_le_mul_left he hx
      linarith only [hs]

private theorem finite_descent_scalar (x : ℝ) (hx : 0 ≤ x) (m n : ℕ)
    (hm : (m : ℝ)*x = 1/128) (hn : n ≤ m*88) :
    (1/512 : ℝ) ≤ 2/(1+x)^n-1 := by
  have hgeo := werner_one_add_pow_mul_one_sub x hx m (by linarith only [hm])
  rw [hm] at hgeo
  have hp : (1+x)^m ≤ (128/127 : ℝ) := by linarith only [hgeo]
  have hone : 1 ≤ 1+x := by linarith only [hx]
  have hpows : (1+x)^n ≤ (128/127 : ℝ)^88 := by
    calc
      _ ≤ (1+x)^(m*88) := pow_le_pow_right₀ hone hn
      _ = ((1+x)^m)^88 := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hp 88
  have hrat : (513/512 : ℝ)*(128/127 : ℝ)^88 ≤ 2 := by norm_num
  have hb := (mul_le_mul_of_nonneg_left hpows (by norm_num : (0 : ℝ) ≤ 513/512)).trans hrat
  have hpos : 0 < (1+x)^n := by positivity
  have hq := (le_div_iff₀ hpos).mpr hb
  have hcoeff : (1/512 : ℝ) ≤ 2/(1+x)^n-1 := by linarith only [hq]
  exact hcoeff

private theorem fixed_descent_dyadic_scaling :
    ((↑((2 : ℕ)^248) : ℝ))*(2*(1/2 : ℝ)^256) = 1/128 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  norm_num

private theorem fixed_descent_count_conversion : (2 : ℕ)^248*88 = 11*2^251 := by
  norm_num

/-- A strictly positive relative margin at the fixed state throughout
an explicit finite range of copy counts. -/
theorem fixed_werner_finite_descent_margin
    (n : ℕ) (hn : n ≤ 11*2^251)
    (C : NPT.Op (Fin n) 3) (hC : NPT.RankLE2 C) :
    (1/512 : ℝ)*NPT.q ((1-(1/2 : ℝ)^256)/3) C ≤
      NPT.q fixedWernerParameter C := by
  let γ : ℝ := (1/2)^256
  have hγ : 0 < γ := by positivity
  have hγ' : γ ≤ 1 := by norm_num [γ]
  have hn' : n ≤ (2:ℕ)^248*88 := by rwa [fixed_descent_count_conversion]
  have hcoeff := finite_descent_scalar (2*γ) (by positivity) (2^248) n
    fixed_descent_dyadic_scaling hn'
  have hU : 0 ≤ NPT.q ((1-γ)/3) C :=
    (abs_nonneg _).trans (werner_signed_abs_bound γ hγ.le hγ' C)
  exact (mul_le_mul_of_nonneg_right hcoeff hU).trans
    (werner_rank_two_descent_bound γ hγ hγ' n C hC)

/-- The fully checked finite-copy consequence for the fixed physical
Werner parameter, stated in the project's endpoint formulation. -/
theorem fixed_werner_finite_descent_undistillable (n : ℕ) (hn : n ≤ 11*2^251) :
    NPT.EP (Fin n) 3 fixedWernerParameter := by
  intro C hC
  have hγ : (1/2 : ℝ)^256 ≤ 1 := by norm_num
  have hU := (abs_nonneg _).trans
    (werner_signed_abs_bound ((1/2 : ℝ)^256) (by positivity) hγ C)
  exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/512) hU).trans
    (fixed_werner_finite_descent_margin n hn C hC)

/-- The normalized physical test is strictly positive on every nonzero
vector with at most two product terms in the certified finite window. -/
theorem fixed_werner_finite_descent_physical
    (n : ℕ) (hn : n ≤ 11*2^251) (ψ : QutritBipartiteIndex (Fin n) → ℂ)
    (hψ : HasTwoProductTerms ψ) (hψ0 : ψ ≠ 0) :
    0 < wernerPhysicalExpectation (tensorWernerPartialTranspose
      (tensorQutritWerner fixedWernerParameter)) ψ := by
  let C : NPT.Op (Fin n) 3 := Matrix.of fun a b => ψ (a,b)
  have hC : NPT.RankLE2 C := (vectorized_two_product_terms_iff C).mp hψ
  have hC0 : C ≠ 0 := by
    intro h
    apply hψ0
    funext p
    exact congrArg (fun M : NPT.Op (Fin n) 3 => M p.1 p.2) h
  change 0 < wernerPhysicalExpectation (tensorWernerPartialTranspose
    (tensorQutritWerner fixedWernerParameter)) (fun p => C p.1 p.2)
  rw [tensor_werner_expectation_eq_q]
  have hden : 0 < 9-3*fixedWernerParameter := by
    linarith only [fixed_werner_candidate_parameter_range.2]
  have hU := werner_absolute_q_pos ((1/2 : ℝ)^256) (by positivity) (by norm_num) C hC0
  exact div_pos
    ((mul_pos (by norm_num : (0 : ℝ)<1/512) hU).trans_le
      (fixed_werner_finite_descent_margin n hn C hC))
    (pow_pos hden _)

end WernerNPT
