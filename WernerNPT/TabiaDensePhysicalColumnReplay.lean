import WernerNPT.TabiaCertifiedColumnReader

namespace WernerNPT.Tabia

def tabiaDensePhysicalColumnBatchCheckWith
    (reader : TabiaDiagram → TabiaCoreBasis → Std.HashMap (Array ℕ) ℤ)
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) : Bool :=
  let sources := tabiaPhysicalColumnBatchIndex b
  let diagrams := tabiaCachePhysicalColumnsWith reader sources
  (List.finRange 8).all fun i =>
    let k := sources i
    let data := Vector.ofFn fun d => (diagrams.get d).get i
    let counts := tabiaDensePhysicalCounts k data
    (List.finRange 3).all fun test =>
      tabiaCheckDensePhysicalColumn test (T test) false k counts &&
        tabiaCheckDensePhysicalColumn test (T test) true k counts

theorem tabia_dense_physical_column_batch_with_eq
    (reader : TabiaDiagram → TabiaCoreBasis → Std.HashMap (Array ℕ) ℤ)
    (T : Fin 3 → Matrix (Fin 1432) (Fin 1432) ℤ) (b : Fin 90) :
    tabiaDensePhysicalColumnBatchCheckWith reader T b =
      tabiaPhysicalColumnBatchCheckWith reader T b := by
  simp only [tabiaDensePhysicalColumnBatchCheckWith,tabiaPhysicalColumnBatchCheckWith,
    tabiaLookupPhysicalColumnAcross,tabia_check_dense_physical_column_eq]

end WernerNPT.Tabia
