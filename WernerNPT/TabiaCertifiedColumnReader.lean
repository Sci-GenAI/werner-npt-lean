import WernerNPT.TabiaSharedCrossingColumnBatches

namespace WernerNPT.Tabia

def tabiaPhysicalColumnBatchCheckWith
    (reader : TabiaDiagram → TabiaCoreBasis → Std.HashMap (Array ℕ) ℤ)
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) : Bool :=
  let sources := tabiaPhysicalColumnBatchIndex b
  let data := tabiaCachePhysicalColumnsWith reader sources
  (List.finRange 8).all fun i =>
    let k := sources i
    let count := tabiaLookupPhysicalColumnAcross sources data i
    (List.finRange 3).all fun test =>
      tabiaCheckFastPhysicalColumn test (T test) false k count &&
        tabiaCheckFastPhysicalColumn test (T test) true k count

theorem tabia_physical_column_batch_with_eq
    (reader : TabiaDiagram → TabiaCoreBasis → Std.HashMap (Array ℕ) ℤ)
    (h : ∀ d r, reader d r=tabiaReadSingletonColumn (tabiaPrepareSingletonDiagram d) r)
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) :
    tabiaPhysicalColumnBatchCheckWith reader T b = tabiaStoredPhysicalColumnBatchCheck T b := by
  dsimp only [tabiaPhysicalColumnBatchCheckWith]
  rw [tabia_cache_physical_columns_with_eq reader h]
  exact tabia_shared_crossing_column_batch_eq T b

end WernerNPT.Tabia
