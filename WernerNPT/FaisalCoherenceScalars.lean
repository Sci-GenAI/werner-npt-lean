import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WernerNPT

/-- Balance the two one-sided weights, including weights that vanish. -/
theorem faisal_balance_coherence (K A B H : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ x : ℝ, 0 < x → K ≤ x*A+B/x+2*H) :
    K ≤ 2*Real.sqrt (A*B)+2*H := by
  by_cases ha : A=0
  · rw [ha, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
    by_contra hn
    have hp : 0 < K-2*H := by linarith
    let l := (B+1)/(K-2*H)
    have hl : 0 < l := div_pos (by linarith) hp
    have hd : (K-2*H)*l = B+1 := by
      dsimp [l]
      field_simp
    have hc : B/l < K-2*H := (div_lt_iff₀ hl).2 (by linarith only [hd])
    have ht := h l hl
    rw [ha, mul_zero, zero_add] at ht
    linarith only [hc,ht]
  · by_cases hb : B=0
    · rw [hb, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
      by_contra hn
      have hp : 0 < K-2*H := by linarith
      let l := (K-2*H)/(A+1)
      have hl : 0 < l := div_pos hp (by linarith)
      have hd : l*(A+1) = K-2*H := by
        dsimp [l]
        field_simp
      have hc : l*A < K-2*H := by nlinarith only [hd,hl]
      have ht := h l hl
      rw [hb, zero_div, add_zero] at ht
      linarith only [hc,ht]
    · have ha' : 0 < A := lt_of_le_of_ne hA (Ne.symm ha)
      have hb' : 0 < B := lt_of_le_of_ne hB (Ne.symm hb)
      let g := Real.sqrt (A*B)
      have hg : 0 < g := Real.sqrt_pos.2 (mul_pos ha' hb')
      have hg2 : g^2 = A*B := Real.sq_sqrt (mul_nonneg hA hB)
      have hl : 0 < g/A := div_pos hg ha'
      have hleft : (g/A)*A = g := div_mul_cancel₀ _ ha
      have hright : B/(g/A) = g := by
        apply (div_eq_iff hl.ne').2
        calc
          B = (g*g)/A := (eq_div_iff ha).2 (by nlinarith only [hg2])
          _ = g*(g/A) := by rw [mul_div_assoc]
      have ht := h (g/A) hl
      rw [hleft,hright] at ht
      change K ≤ 2*g+2*H
      linarith only [ht]

private theorem faisal_powers_remove_factor (x y : ℝ) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x^n ≤ 4*y^n) : x ≤ y := by
  by_contra! hxy
  rcases hy.eq_or_lt with hy₀ | hy₁
  · have ht := h 1
    simp [← hy₀] at ht
    linarith
  · let z := x/y
    have hz : 1 < z := (one_lt_div hy₁).2 hxy
    obtain ⟨n,hn⟩ := exists_nat_gt ((4-1)/(z-1))
    have hbig : 4 < 1+(n : ℝ)*(z-1) := by
      have := (div_lt_iff₀ (sub_pos.mpr hz)).1 hn
      linarith
    have hBern := one_add_mul_le_pow (a := z-1) (by linarith : (-2 : ℝ) ≤ z-1) n
    rw [show 1+(z-1)=z by ring] at hBern
    have hpow : z^n ≤ 4 := by
      dsimp [z]
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos hy₁ n)).2 (h n)
    exact (not_lt_of_ge hpow) (hbig.trans_le hBern)

theorem faisal_sqrt_nat_power (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a^n) = (Real.sqrt a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,Real.sqrt_mul (pow_nonneg ha _),ih,pow_succ]

/-- The four-population geometric mean follows from the rescaled weak
estimate at every tensor-power length and ordinary positivity. -/
theorem faisal_coherence_geometric_bound (K A B D H : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hK : K ≤ D) (hprod : A*B = D*H)
    (h : ∀ (n : ℕ) (x : ℝ), 0 < x →
      K^n ≤ x*(A^n)+(B^n)/x+2*(H^n)) :
    K ≤ Real.sqrt (A*B) := by
  let g := Real.sqrt (A*B)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hgg : g^2 = D*H := (Real.sq_sqrt (mul_nonneg hA hB)).trans hprod
  by_cases hgH : H ≤ g
  · apply faisal_powers_remove_factor K g hg
    intro n
    have ht := faisal_balance_coherence (K^n) (A^n) (B^n) (H^n)
      (pow_nonneg hA _) (pow_nonneg hB _) (h n)
    rw [← mul_pow, faisal_sqrt_nat_power _ (mul_nonneg hA hB)] at ht
    change K^n ≤ 2*g^n+2*H^n at ht
    have hh := pow_le_pow_left₀ hH hgH n
    linarith only [ht,hh]
  · change K ≤ g
    apply hK.trans
    have hHP : 0 < H := hg.trans_lt (lt_of_not_ge hgH)
    have hmul : D*H ≤ g*H := by
      rw [← hgg]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hgH)) hg
    exact le_of_mul_le_mul_right hmul hHP

private theorem faisal_le_of_square_le (x y : ℝ) (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hbad
  have hp : 0 < (x-y)*(x+y) :=
    mul_pos (sub_pos.mpr hbad) (by linarith only [hy,hbad])
  nlinarith only [h,hp]

private theorem faisal_bell_weight_bound (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    s-r+2*Real.sqrt (s*r) ≤ Real.sqrt 2*(s+r) := by
  apply faisal_le_of_square_le _ _ (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hs hr))
  have hroot := Real.sq_sqrt (mul_nonneg hs hr)
  have h2root : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hsum : (s-r)^2+(2*Real.sqrt (s*r))^2=(s+r)^2 := by nlinarith only [hroot]
  rw [mul_pow,h2root]
  nlinarith only [hsum,sq_nonneg (s-r-2*Real.sqrt (s*r))]

/-- The probability and coherence bound gives a dimensionless limit
on the normalized Bell fidelity. -/
theorem faisal_bell_fidelity_cap (s r F : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (htrace : s+r=1)
    (hb : F ≤ (s+Real.sqrt (s*r))/2) :
    F ≤ (1+Real.sqrt 2)/4 := by
  have h := faisal_bell_weight_bound s r hs hr
  rw [htrace,mul_one] at h
  linarith only [hb,h,htrace]

/-- The geometric coherence bound gives a linear Bell overlap bound
in the unnormalized output entries. In particular it survives sums
of product-filter outputs, including those with zero trace. -/
theorem faisal_unnormalized_bell_overlap_cap (p00 p01 p10 p11 z : ℝ)
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hz : z ≤ Real.sqrt (Real.sqrt (p00*p01) * Real.sqrt (p10*p11))) :
    (p00+p11+2*z)/2 ≤ ((1+Real.sqrt 2)/4)*(p00+p11+p01+p10) := by
  let s := p00+p11
  let r := p01+p10
  have hs : 0 ≤ s := add_nonneg h00 h11
  have hr : 0 ≤ r := add_nonneg h01 h10
  have hmean (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
      Real.sqrt (p*q) ≤ (p+q)/2 := by
    apply faisal_le_of_square_le _ _ (by positivity)
    rw [Real.sq_sqrt (mul_nonneg hp hq)]
    nlinarith only [sq_nonneg (p-q)]
  have heq : Real.sqrt (p00*p01)*Real.sqrt (p10*p11) =
      Real.sqrt (p00*p11)*Real.sqrt (p01*p10) := by
    rw [← Real.sqrt_mul (mul_nonneg h00 h01), ← Real.sqrt_mul (mul_nonneg h00 h11)]
    congr 1
    ring
  rw [heq] at hz
  have hprod := mul_le_mul (hmean p00 p11 h00 h11) (hmean p01 p10 h01 h10)
    (Real.sqrt_nonneg _) (by linarith only [hs] : 0 ≤ s/2)
  change _ ≤ (s/2)*(r/2) at hprod
  have hg := Real.sqrt_le_sqrt hprod
  rw [show (s/2)*(r/2)=s*r/4 by ring, Real.sqrt_div (mul_nonneg hs hr),
    show Real.sqrt (4 : ℝ)=2 by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at hg
  have hw := faisal_bell_weight_bound s r hs hr
  calc
    _ ≤ ((1+Real.sqrt 2)/4)*(s+r) := by
      change (s+2*z)/2 ≤ _
      nlinarith only [hz,hg,hw]
    _ = _ := by dsimp [s,r]; ring


def bellInteger (label position : Bool × Bool) : ℤ :=
  if position.2 = Bool.xor position.1 label.1 then
    if label.2 && position.1 then -1 else 1
  else 0

/-- A bilateral CNOT transforms Bell error labels by the two XOR rules. -/
theorem faisal_bilateral_cnot_bell_labels :
    ∀ a b x y : Bool × Bool,
      bellInteger a x * bellInteger b (Bool.xor x.1 y.1, Bool.xor x.2 y.2) =
      bellInteger (a.1,Bool.xor a.2 b.2) x * bellInteger (Bool.xor a.1 b.1,b.2) y := by
  decide +kernel

private def bellDen (f : ℝ) : ℝ := 9*f^2+6*f*(1-f)+5*(1-f)^2

/-- One round of the Bell-diagonal purification recurrence after twirling. -/
noncomputable def faisalBellStep (f : ℝ) : ℝ := (9*f^2+(1-f)^2)/bellDen f

theorem faisal_bell_step_margin (f : ℝ) (hf : 1/2 < f) (hcap : f ≤ 5/8) :
    f+(f-1/2)/12 ≤ faisalBellStep f := by
  have h₀ : 0 ≤ f := by linarith
  have h₁ : 0 ≤ 1-f := by linarith
  have hp : 0 < bellDen f := by
    dsimp [bellDen]
    nlinarith only [sq_pos_of_pos (show 0 < f by linarith),
      mul_nonneg h₀ h₁, sq_nonneg (1-f)]
  have hden : bellDen f ≤ 9 := by
    dsimp [bellDen]
    nlinarith only [mul_nonneg h₁ (show 0 ≤ 1+2*f by linarith)]
  have hd : faisalBellStep f-f = (1-f)*(2*f-1)*(4*f-1)/bellDen f := by
    unfold faisalBellStep
    have hne : bellDen f ≠ 0 := hp.ne'
    field_simp [hne]
    unfold bellDen
    ring
  have hmid : 0 ≤ 2*f-1 := by linarith
  have ha : (3/8)*(2*f-1) ≤ (1-f)*(2*f-1) :=
    mul_le_mul_of_nonneg_right (by linarith) hmid
  have hb : (1-f)*(2*f-1) ≤ (1-f)*(2*f-1)*(4*f-1) := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 4*f-1 by linarith) (mul_nonneg h₁ hmid)
    simpa using this
  have hc : (f-1/2)/12 * bellDen f ≤ (f-1/2)/12*9 :=
    mul_le_mul_of_nonneg_left hden (by linarith)
  have hbnd : (f-1/2)/12 ≤ (1-f)*(2*f-1)*(4*f-1)/bellDen f :=
    (le_div_iff₀ hp).2 (by linarith only [ha,hb,hc])
  linarith only [hbnd,hd]

noncomputable def faisalBellIterate (f : ℝ) : ℕ → ℝ
  | 0 => f
  | n+1 => faisalBellStep (faisalBellIterate f n)

/-- Any starting fidelity above one half exceeds five eighths after a
finite number of conditional Bell purification rounds. -/
theorem faisal_bell_iteration_crosses (f : ℝ) (hf : 1/2 < f) :
    ∃ n : ℕ, 5/8 < faisalBellIterate f n := by
  by_contra! h
  let g := (f-1/2)/12
  have hg : 0 < g := by dsimp [g]; linarith
  have hl (n : ℕ) : f+(n : ℝ)*g ≤ faisalBellIterate f n := by
    induction n with
    | zero => simp [faisalBellIterate]
    | succ n ih =>
        have hpos := mul_nonneg (show (0 : ℝ) ≤ n by positivity) hg.le
        have hu : 1/2 < faisalBellIterate f n := by linarith only [hf,ih,hpos]
        rw [faisalBellIterate, Nat.cast_succ]
        have ht := faisal_bell_step_margin _ hu (h n)
        dsimp only [g] at ht ih ⊢ hpos
        linarith only [ht,ih,hpos]
  obtain ⟨n,hn⟩ := exists_nat_gt ((5/8-f)/g)
  have ht := (div_lt_iff₀ hg).1 hn
  linarith only [ht,hl n,h n]

theorem faisal_bell_cap_below_purified : (1+Real.sqrt 2)/4 < (5/8 : ℝ) := by
  have hn : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 < 3/2 := by
    by_contra! h
    have hq : 0 ≤ (Real.sqrt 2 - 3/2)*(Real.sqrt 2 + 3/2) :=
      mul_nonneg (by linarith only [h]) (by linarith only [hp])
    nlinarith only [hn,hq]
  linarith only [hs]

end WernerNPT
