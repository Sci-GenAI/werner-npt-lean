import WernerNPT.TabiaProductOccupationCompression

namespace WernerNPT.Tabia

theorem tabia_product_count00 (r t : TabiaPartyOccupation × TabiaPartyOccupation) :
    tabiaCoreDiagram 397 (tabiaCoreFromParty r) (tabiaCoreFromParty t) =
      tabiaPartyDiagram tabiaAlicePartyTransposeSites false r.1 t.1 *
      tabiaPartyDiagram ∅ false r.2 t.2 := by
  have h := tabia_core_product_diagram false false r t
  rwa [show tabiaProductDiagramIndex false false = 397 from rfl] at h

theorem tabia_product_count10 (r t : TabiaPartyOccupation × TabiaPartyOccupation) :
    tabiaCoreDiagram 374 (tabiaCoreFromParty r) (tabiaCoreFromParty t) =
      tabiaPartyDiagram tabiaAlicePartyTransposeSites true r.1 t.1 *
      tabiaPartyDiagram ∅ false r.2 t.2 := by
  have h := tabia_core_product_diagram true false r t
  rwa [show tabiaProductDiagramIndex true false = 374 from rfl] at h

theorem tabia_product_count01 (r t : TabiaPartyOccupation × TabiaPartyOccupation) :
    tabiaCoreDiagram 392 (tabiaCoreFromParty r) (tabiaCoreFromParty t) =
      tabiaPartyDiagram tabiaAlicePartyTransposeSites false r.1 t.1 *
      tabiaPartyDiagram ∅ true r.2 t.2 := by
  have h := tabia_core_product_diagram false true r t
  rwa [show tabiaProductDiagramIndex false true = 392 from rfl] at h

theorem tabia_product_count11 (r t : TabiaPartyOccupation × TabiaPartyOccupation) :
    tabiaCoreDiagram 372 (tabiaCoreFromParty r) (tabiaCoreFromParty t) =
      tabiaPartyDiagram tabiaAlicePartyTransposeSites true r.1 t.1 *
      tabiaPartyDiagram ∅ true r.2 t.2 := by
  have h := tabia_core_product_diagram true true r t
  rwa [show tabiaProductDiagramIndex true true = 372 from rfl] at h


end WernerNPT.Tabia
