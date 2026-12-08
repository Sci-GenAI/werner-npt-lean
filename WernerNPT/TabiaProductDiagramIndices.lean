import WernerNPT.TabiaQutritDiagrams

namespace WernerNPT.Tabia

/-- The five certificate indices used to assemble the product Choi
operator and the positive anchor completion. -/
theorem tabia_identity_diagram :
    tabiaDiagramPermutation 397=Equiv.refl TabiaSite := by
  apply Equiv.ext
  suffices h : ∀ i : TabiaSite, tabiaDiagramPermutation 397 i=i from h
  decide +kernel

theorem tabia_alice_swap_diagram :
    tabiaDiagramPermutation 374=Equiv.swap (11 : TabiaSite) 24 := by
  apply Equiv.ext
  suffices h : ∀ i : TabiaSite,
      tabiaDiagramPermutation 374 i=Equiv.swap (11 : TabiaSite) 24 i from h
  decide +kernel

theorem tabia_bob_swap_diagram :
    tabiaDiagramPermutation 392=Equiv.swap (23 : TabiaSite) 25 := by
  apply Equiv.ext
  suffices h : ∀ i : TabiaSite,
      tabiaDiagramPermutation 392 i=Equiv.swap (23 : TabiaSite) 25 i from h
  decide +kernel

theorem tabia_product_swap_diagram :
    tabiaDiagramPermutation 372=
      (Equiv.swap (11 : TabiaSite) 24).trans (Equiv.swap (23 : TabiaSite) 25) := by
  apply Equiv.ext
  suffices h : ∀ i : TabiaSite,
      tabiaDiagramPermutation 372 i=
        (Equiv.swap (11 : TabiaSite) 24).trans (Equiv.swap (23 : TabiaSite) 25) i from h
  decide +kernel

def tabiaExchangeInputs (i : TabiaSite) : TabiaSite :=
  if h : i.val<12 then ⟨i.val+12,by omega⟩
  else if i.val<24 then ⟨i.val-12,by omega⟩
  else i

theorem tabia_anchor_diagram :
    ∀ i : TabiaSite, tabiaDiagramPermutation 24 i=tabiaExchangeInputs i := by
  decide +kernel

end WernerNPT.Tabia
