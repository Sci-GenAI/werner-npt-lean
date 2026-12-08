import WernerNPT.TabiaBalancedNumbering
import Mathlib.Data.List.NodupEquivFin

namespace WernerNPT.Tabia

set_option maxRecDepth 16000 in
theorem tabia_balanced_rows_nodup : tabiaBalancedRows.Nodup := by
  apply List.Nodup.of_map tabiaCoreOrder
  rw [tabia_balanced_row_numbering]
  have h : tabiaBalancedCertificateCodes.IsChain (· < ·) := by decide +kernel
  have hp : tabiaBalancedCertificateCodes.Pairwise (· < ·) := List.isChain_iff_pairwise.mp h
  exact hp.imp fun hlt => ne_of_lt hlt

abbrev TabiaBalancedBasis :=
  {row : TabiaCoreBasis // ∀ a, tabiaOccupationCharge (tabiaCoreOccupation row) a=tabiaBalancedCharge a}

/-- The certificate row numbers cover every physical occupation in
the balanced sector exactly once. -/
def tabiaBalancedIndexEquiv : Fin 716 ≃ TabiaBalancedBasis :=
  (finCongr tabia_balanced_rows_count.symm).trans
    ((List.Nodup.getEquiv tabiaBalancedRows tabia_balanced_rows_nodup).trans
      (Equiv.subtypeEquivRight (fun ⟨⟨a,b⟩,x,y⟩ => tabia_mem_balanced_rows a b x y)))

set_option maxRecDepth 8192 in
theorem tabia_balanced_index_equiv_apply (i : Fin 716) :
    (tabiaBalancedIndexEquiv i).val=tabiaBalancedCore i := by
  change tabiaBalancedRows.get (Fin.cast tabia_balanced_rows_count.symm i)=tabiaBalancedCore i
  rfl

end WernerNPT.Tabia
