import WernerNPT.TabiaCongruenceReplay
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

/-- Forty-five batches cover the 1432 numbered physical coordinates.
The padded final batch continues at the beginning of the same matrix. -/
def tabiaBalancedBatchRow (b : Fin 45) (a : Fin 32) : Fin 1432 :=
  ⟨(32*b.val+a.val)%1432, Nat.mod_lt _ (by decide)⟩

theorem tabia_balanced_batch_row_cover (i : Fin 1432) :
    ∃ b a, tabiaBalancedBatchRow b a=i := by
  let b : Fin 45 := ⟨i.val/32, by have h := i.isLt; omega⟩
  let a : Fin 32 := ⟨i.val%32, Nat.mod_lt _ (by decide)⟩
  refine ⟨b,a,Fin.ext ?_⟩
  change (32*(i.val/32)+i.val%32)%1432=i.val
  have h := i.isLt
  omega

end WernerNPT.Tabia
