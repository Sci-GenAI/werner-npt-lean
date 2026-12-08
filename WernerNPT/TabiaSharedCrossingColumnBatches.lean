import WernerNPT.TabiaFastPhysicalColumnBatches

namespace WernerNPT.Tabia

def tabiaSharedCrossingColumnBatchCheck
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) : Bool :=
  let sources := tabiaPhysicalColumnBatchIndex b
  let data := tabiaCachePhysicalColumnsAcross sources
  (List.finRange 8).all fun i =>
    let k := sources i
    let count := tabiaLookupPhysicalColumnAcross sources data i
    (List.finRange 3).all fun test =>
      tabiaCheckFastPhysicalColumn test (T test) false k count &&
        tabiaCheckFastPhysicalColumn test (T test) true k count

theorem tabia_shared_crossing_column_batch_eq
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) :
    tabiaSharedCrossingColumnBatchCheck T b = tabiaStoredPhysicalColumnBatchCheck T b := by
  simp only [tabiaSharedCrossingColumnBatchCheck,tabiaStoredPhysicalColumnBatchCheck,
    tabiaCheckStoredPhysicalColumns,tabia_lookup_physical_across_eq,tabia_read_stored_physical_column_eq,
    tabia_check_fast_physical_column_eq]

end WernerNPT.Tabia
