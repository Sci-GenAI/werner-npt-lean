import WernerNPT.Endpoint

open BigOperators

namespace WernerNPT

variable {ι α : Type*}

/-- Three distinct support words must use three different letters at a copy. -/
def HasRainbowTriples (W : Set (ι → α)) : Prop :=
  ∀ ⦃a b c⦄, a ∈ W → b ∈ W → c ∈ W → a ≠ b → a ≠ c → b ≠ c →
    ∃ i, a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i

/-- A third support word cannot agree with b at every mismatch of a and b. -/
theorem singleton_after_mismatch {W : Set (ι → α)} (hW : HasRainbowTriples W)
    {a b c : ι → α} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hab : a ≠ b) (hagrees : ∀ i, a i ≠ b i → c i = b i) : c = b := by
  classical
  by_contra hcb
  have hac : a ≠ c := by
    intro he
    apply hab
    funext i
    by_contra hi
    exact hi ((congrFun he i).trans (hagrees i hi))
  obtain ⟨i, hi, _, hbc⟩ := hW ha hb hc hab hac (fun he => hcb he.symm)
  exact hbc (hagrees i hi).symm

/-- For a fixed entry (x,b), at most one support word other than b can
supply a compensated block by choosing from the two letters at each copy. -/
theorem reimbursement_word_unique {W : Set (ι → α)} (hW : HasRainbowTriples W)
    {x a b c : ι → α} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hab : a ≠ b) (hcb : c ≠ b)
    (hax : ∀ i, a i = b i ∨ a i = x i)
    (hcx : ∀ i, c i = b i ∨ c i = x i) : a = c := by
  classical
  by_contra hac
  obtain ⟨i, hiab, hiac, hibc⟩ := hW ha hb hc hab hac (fun he => hcb he.symm)
  have he₁ := (hax i).resolve_left hiab
  have he₂ := (hcx i).resolve_left hibc.symm
  exact hiac (he₁.trans he₂.symm)

def rainbowCopies [Fintype ι] [DecidableEq α] (a b c : ι → α) : Finset ι :=
  Finset.univ.filter fun i => a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i

def codeDistance [Fintype ι] [DecidableEq α] (a b : ι → α) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ b i).card

/-- A coordinate contributes odd triangle distance exactly when all three
letters there are distinct. -/
theorem triangle_distance_parity [Fintype ι] [DecidableEq α] (a b c : ι → α) :
    (codeDistance a b + codeDistance a c + codeDistance b c) % 2 =
      (rainbowCopies a b c).card % 2 := by
  have hcount :
      codeDistance a b + codeDistance a c + codeDistance b c =
        2 * (Finset.univ.filter fun i => ¬ (a i = b i ∧ a i = c i)).card +
          (rainbowCopies a b c).card := by
    simp only [codeDistance, rainbowCopies, Finset.card_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hab : a i = b i <;> by_cases hac : a i = c i <;>
      by_cases hbc : b i = c i <;> simp_all
  omega

/-- A four-qutrit support with pair distances two, three and four. -/
def mixedRainbowWord : Fin 8 → QutritIndex :=
  ![![0, 0, 0, 0], ![0, 1, 1, 1], ![0, 2, 1, 0], ![1, 0, 2, 0],
    ![1, 1, 1, 2], ![2, 0, 2, 1], ![2, 1, 0, 2], ![2, 2, 2, 2]]

theorem mixedRainbow_odd :
    ∀ p q r : Fin 8, p ≠ q → p ≠ r → q ≠ r →
      (rainbowCopies (mixedRainbowWord p) (mixedRainbowWord q) (mixedRainbowWord r)).card % 2 = 1 := by
  decide +kernel

theorem mixedRainbow_hasRainbowTriples : HasRainbowTriples (Set.range mixedRainbowWord) := by
  intro a b c ha hb hc hab hac hbc
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  obtain ⟨r, rfl⟩ := hc
  have h := mixedRainbow_odd p q r
    (fun he => hab (congrArg mixedRainbowWord he))
    (fun he => hac (congrArg mixedRainbowWord he))
    (fun he => hbc (congrArg mixedRainbowWord he))
  have hpos : 0 < (rainbowCopies (mixedRainbowWord p) (mixedRainbowWord q)
    (mixedRainbowWord r)).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

end WernerNPT
