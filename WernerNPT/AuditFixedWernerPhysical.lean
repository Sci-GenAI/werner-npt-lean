import WernerNPT.TabiaPackedCertifiedFixedCandidate

open scoped BigOperators

namespace FixedWernerRecheck

abbrev Side (n : ℕ) := Fin n → Fin 3
abbrev Pair (n : ℕ) := Side n × Side n

noncomputable def parameter : ℝ := (1 + (1 / 2 : ℝ)^256) / 3

noncomputable def stateEntry (a b : Fin 3 × Fin 3) : ℝ :=
  ((if a = b then 1 else 0) -
    parameter * (if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0)) / (9 - 3 * parameter)

noncomputable def expectation (n : ℕ) (ψ : Pair n → ℂ) : ℝ :=
  ∑ a, ∑ b,
    (∏ i, stateEntry (a.1 i, b.2 i) (b.1 i, a.2 i)) *
      (starRingEnd ℂ (ψ a) * ψ b).re

theorem all_finite_copy_counts (n : ℕ) (ψ : Pair n → ℂ)
    (h : ∃ u v : Side n → Fin 2 → ℂ, ∀ a b, ψ (a,b) = ∑ i, u a i * v b i) :
    0 ≤ expectation n ψ :=
  WernerNPT.Tabia.fixedWernerPhysicalNPTPackedCertified.1 n ψ h

theorem strictly_negative_partial_transpose :
    ∃ eigenvalue : ℝ, eigenvalue < 0 ∧
      ∀ a : Fin 3 × Fin 3, (∑ b : Fin 3 × Fin 3, stateEntry (a.1,b.2) (b.1,a.2) *
        (if b.1 = b.2 then (1 : ℝ) else 0)) = eigenvalue * (if a.1 = a.2 then 1 else 0) := by
  obtain ⟨eigenvalue, heigenvalue, _, hvec⟩ := WernerNPT.Tabia.fixedWernerPhysicalNPTPackedCertified.2
  exact ⟨eigenvalue, heigenvalue, hvec⟩

#print axioms all_finite_copy_counts
#print axioms WernerNPT.Tabia.fixedWernerAllCopyPackedCertified
#print axioms WernerNPT.Tabia.fixedWernerPhysicalNPTPackedCertified

end FixedWernerRecheck
