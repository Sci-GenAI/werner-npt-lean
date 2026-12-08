import WernerNPT.TabiaSharedPhysicalColumns

namespace WernerNPT.Tabia

def tabiaCheckStoredPhysicalColumns (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ)
    (k : Fin 716) : Bool :=
  let stored := tabiaStorePhysicalColumn k
  let column := tabiaReadStoredPhysicalColumn k stored
  (List.finRange 3).all fun test =>
    tabiaCheckSharedPhysicalColumn test (T test) false k column &&
      tabiaCheckSharedPhysicalColumn test (T test) true k column

theorem tabia_stored_physical_columns_eq
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (k : Fin 716) :
    tabiaCheckStoredPhysicalColumns T k = tabiaCheckSharedPhysicalColumns T k := by
  simp only [tabiaCheckStoredPhysicalColumns,tabiaCheckSharedPhysicalColumns,
    tabia_read_stored_physical_column_eq]

end WernerNPT.Tabia
