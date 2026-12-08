import WernerNPT.TabiaDensePhysicalColumnReplay
import WernerNPT.TabiaPackedCountsComplete
import WernerNPT.TabiaPhysicalReplayTables

namespace WernerNPT.Tabia

@[noinline] private def verifiedPackedReader (d : TabiaDiagram) (r : TabiaCoreBasis) :
    Std.HashMap (Array ℕ) ℤ :=
  tabiaReadPackedSingletonColumn (tabiaPackedCountsCertified d) r

private theorem verified_packed_reader_eq (d : TabiaDiagram) (r : TabiaCoreBasis) :
    verifiedPackedReader d r =
      tabiaReadSingletonColumn (tabiaPrepareSingletonDiagram d) r := by
  unfold verifiedPackedReader
  rw [tabia_read_packed_singleton_eq,tabia_packed_counts_certified_eq,
    tabia_unpack_packed_singleton_eq]

def tabiaPackedPhysicalColumnBatchCheck (b : Fin 90) : Bool :=
  tabiaDensePhysicalColumnBatchCheckWith verifiedPackedReader tabiaReplayRoundedTables b

theorem tabia_packed_physical_column_batch_eq (b : Fin 90) :
    tabiaPackedPhysicalColumnBatchCheck b =
      tabiaStoredPhysicalColumnBatchCheck tabiaReplayRoundedTables b :=
  (tabia_dense_physical_column_batch_with_eq _ tabiaReplayRoundedTables b).trans
    (tabia_physical_column_batch_with_eq _ verified_packed_reader_eq tabiaReplayRoundedTables b)

end WernerNPT.Tabia
