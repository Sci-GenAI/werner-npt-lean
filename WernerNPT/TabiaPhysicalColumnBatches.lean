import WernerNPT.TabiaStoredPhysicalColumns
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

/-- A block covers eight core coordinates, with cyclic padding in
the final block. A core coordinate carries all six physical columns. -/
def tabiaPhysicalColumnBatchIndex (b : Fin 90) (a : Fin 8) : Fin 716 :=
  ⟨(8*b.val+a.val)%716, Nat.mod_lt _ (by decide)⟩

theorem tabia_physical_column_batch_cover (i : Fin 716) :
    ∃ b a, tabiaPhysicalColumnBatchIndex b a=i := by
  let b : Fin 90 := ⟨i.val/8, by have h := i.isLt; omega⟩
  let a : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  refine ⟨b,a,Fin.ext ?_⟩
  have h := i.isLt
  change (8*(i.val/8)+i.val%8)%716=i.val
  omega

def tabiaStoredPhysicalColumnBatchCheck
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) : Bool :=
  (List.finRange 8).all fun a => tabiaCheckStoredPhysicalColumns T (tabiaPhysicalColumnBatchIndex b a)

/-- The accepting batches imply a verified physical rounding check
for every column of all three integer certificate matrices. -/
theorem tabia_physical_column_checks_of_batches
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ)
    (h : ∀ b, tabiaStoredPhysicalColumnBatchCheck T b = true) (test : Fin 3) (j : Fin 1432) :
    tabiaCheckRoundedPhysicalColumn test (T test) j = true := by
  apply tabia_rounded_columns_of_shared_checks
  intro k
  obtain ⟨b,a,hIndex⟩ := tabia_physical_column_batch_cover k
  have hc := (List.all_eq_true.mp (h b)) a (List.mem_finRange a)
  rwa [hIndex,tabia_stored_physical_columns_eq] at hc

end WernerNPT.Tabia
