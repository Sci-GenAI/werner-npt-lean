import WernerNPT.TabiaClosedAnchorTable

namespace WernerNPT.Tabia

/-- A bounded consecutive range of physical anchor rows. -/
def TabiaClosedAnchorRange (start count : ℕ) (bound : start+count≤716) : Prop :=
  ∀ (completion : Bool) (c : Fin 2) (offset : Fin count),
    let i : Fin 716 := ⟨start+offset.val,by have := offset.isLt; omega⟩
    tabiaClosedAnchorEntry completion c (tabiaBalancedCore i) =
      tabiaAnchorTableEntry c i (tabiaIdentityOrCompletion completion)

theorem tabia_closed_anchor_range_apply {start count : ℕ} {bound : start+count≤716}
    (h : TabiaClosedAnchorRange start count bound)
    (completion : Bool) (c : Fin 2) (i : Fin 716)
    (lo : start ≤ i.val) (hi : i.val < start+count) :
    tabiaClosedAnchorEntry completion c (tabiaBalancedCore i) =
      tabiaAnchorTableEntry c i (tabiaIdentityOrCompletion completion) := by
  let offset : Fin count := ⟨i.val-start,by omega⟩
  have he : (⟨start+offset.val,by have := offset.isLt; omega⟩ : Fin 716)=i :=
    Fin.ext (Nat.add_sub_of_le lo)
  exact he ▸ h completion c offset

end WernerNPT.Tabia
