import WernerNPT.FaisalCoherenceScalars

open scoped BigOperators

namespace WernerNPT

def realPauli (l : Bool × Bool) (i j : Bool) : ℤ :=
  if i=Bool.xor l.1 j then if l.2 && j then -1 else 1 else 0

/-- Bilateral Pauli actions introduce exactly the Bell-label phases
that cancel off-diagonal entries in the four-element average. -/
theorem faisal_bell_pauli_action :
    ∀ p l r : Bool × Bool,
      (∑ s : Bool × Bool, realPauli p r.1 s.1 * realPauli p r.2 s.2 * bellInteger l s) =
        (if Bool.xor (p.1 && l.2) (p.2 && l.1) then -1 else 1) * bellInteger l r := by
  decide +kernel

/-- The Bell basis phases of two distinct labels are orthogonal
over the four bilateral Pauli matrices. -/
theorem faisal_bell_pauli_dephases :
    ∀ a b : Bool × Bool,
      (∑ p : Bool × Bool, ((if Bool.xor (p.1 && a.2) (p.2 && a.1) then -1 else 1) : ℤ) *
        (if Bool.xor (p.1 && b.2) (p.2 && b.1) then -1 else 1)) =
      if a=b then 4 else 0 := by
  decide +kernel

def cliffordRe (i j : Bool) : ℤ := if i=false ∧ j=true then -1 else 1

def cliffordIm (i j : Bool) : ℤ := if i=true ∧ j=true then 1 else -1

/-- The Clifford cycles the three undesired Bell labels. -/
def faisalCliffordBellLabel (a : Bool × Bool) : Bool × Bool :=
  if a.1 then (!a.2,true) else (a.2,false)

/-- The Clifford with matrix entries (cliffordRe + i*cliffordIm)/2,
applied on Alice with its complex conjugate on Bob, fixes the first
Bell vector and cycles the other three. The equations below are
the real and imaginary parts before dividing by the scale four. -/
theorem faisal_bell_clifford_cycles :
    ∀ a r : Bool × Bool,
      (∑ p : Bool × Bool,
        (cliffordRe r.1 p.1*cliffordRe r.2 p.2+cliffordIm r.1 p.1*cliffordIm r.2 p.2) *
          bellInteger a p) =
        (if a.1 then 0 else 4) * bellInteger (faisalCliffordBellLabel a) r ∧
      (∑ p : Bool × Bool,
        (cliffordIm r.1 p.1*cliffordRe r.2 p.2-cliffordRe r.1 p.1*cliffordIm r.2 p.2) *
          bellInteger a p) =
        (if a.1 then if a.2 then 4 else -4 else 0) *
          bellInteger (faisalCliffordBellLabel a) r := by
  decide +kernel

/-- Each accepted bilateral CNOT outcome is a product Kraus branch.
This is its exact action on the integer Bell amplitudes. -/
theorem faisal_bell_matching_outcome :
    ∀ a b r : Bool × Bool, ∀ m : Bool,
      bellInteger a r * bellInteger b (Bool.xor r.1 m,Bool.xor r.2 m) =
        (if a.1=b.1 then if b.2 && m then -1 else 1 else 0) *
          bellInteger (a.1,Bool.xor a.2 b.2) r := by
  decide +kernel

noncomputable def diagWeight (f : ℝ) (a : Bool × Bool) : ℝ :=
  if a=(false,false) then f else (1-f)/3

/-- The accepted weight and Bell numerator after the two local
matching outcomes give exactly the purification recurrence. -/
theorem faisal_bell_matching_recurrence (f : ℝ) :
    (∑ a : Bool × Bool, ∑ b : Bool × Bool,
      if a.1=b.1 ∧ (a.1,Bool.xor a.2 b.2)=(false,false) then
        diagWeight f a*diagWeight f b else 0) /
      (∑ a : Bool × Bool, ∑ b : Bool × Bool,
        if a.1=b.1 then diagWeight f a*diagWeight f b else 0) = faisalBellStep f := by
  have hn :
      (∑ a : Bool × Bool, ∑ b : Bool × Bool,
        if a.1=b.1 ∧ (a.1,Bool.xor a.2 b.2)=(false,false) then
          diagWeight f a*diagWeight f b else 0) = (9*f^2+(1-f)^2)/9 := by
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,diagWeight]
    ring
  have hd :
      (∑ a : Bool × Bool, ∑ b : Bool × Bool,
        if a.1=b.1 then diagWeight f a*diagWeight f b else 0) =
        (9*f^2+6*f*(1-f)+5*(1-f)^2)/9 := by
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,diagWeight]
    ring
  rw [hn,hd,div_div_div_cancel_right₀ (by norm_num : (9 : ℝ) ≠ 0)]
  rfl

end WernerNPT
