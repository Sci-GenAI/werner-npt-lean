import WernerNPT.TabiaPhysicalColumnBatches

namespace WernerNPT.Tabia

/-- Reuse a stored count array for the six physical integer columns
at the given occupation, with fixed weight vectors for each test. -/
@[noinline] def tabiaCheckFastStoredPhysicalColumns
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (k : Fin 716) : Bool :=
  let stored := tabiaStorePhysicalColumn k
  let column := tabiaReadStoredPhysicalColumn k stored
  (List.finRange 3).all fun test =>
    tabiaCheckFastPhysicalColumn test (T test) false k column &&
      tabiaCheckFastPhysicalColumn test (T test) true k column

theorem tabia_check_fast_stored_physical_columns_eq
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (k : Fin 716) :
    tabiaCheckFastStoredPhysicalColumns T k = tabiaCheckStoredPhysicalColumns T k := by
  simp only [tabiaCheckFastStoredPhysicalColumns,tabiaCheckStoredPhysicalColumns,
    tabia_check_fast_physical_column_eq]

def tabiaFastPhysicalColumnBatchCheck
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) : Bool :=
  (List.finRange 8).all fun a => tabiaCheckFastStoredPhysicalColumns T (tabiaPhysicalColumnBatchIndex b a)

theorem tabia_fast_physical_column_batch_eq
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) :
    tabiaFastPhysicalColumnBatchCheck T b = tabiaStoredPhysicalColumnBatchCheck T b := by
  simp only [tabiaFastPhysicalColumnBatchCheck,tabiaStoredPhysicalColumnBatchCheck,
    tabia_check_fast_stored_physical_columns_eq]

end WernerNPT.Tabia
