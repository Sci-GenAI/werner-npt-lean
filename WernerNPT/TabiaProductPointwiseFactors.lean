import WernerNPT.TabiaPartyCompression
import WernerNPT.FaisalRankOneEffects

open Matrix

namespace WernerNPT.Tabia

theorem tabia_local_choi_product_apply (b c : ℝ) (r t : TabiaPartyOccupation × TabiaPartyOccupation) :
    faisalProductChoi (tabiaAliceOccupationChoi c) (tabiaBobOccupationChoi b)
      (tabiaCoreFromParty r) (tabiaCoreFromParty t) =
      ((tabiaPartyDiagram tabiaAlicePartyTransposeSites false r.1 t.1 : ℂ) +
        c • (tabiaPartyDiagram tabiaAlicePartyTransposeSites true r.1 t.1 : ℂ)) *
      ((tabiaPartyDiagram ∅ false r.2 t.2 : ℂ) + b • (tabiaPartyDiagram ∅ true r.2 t.2 : ℂ)) := by
  simp only [faisalProductChoi, tabiaCoreFromParty, tabiaAliceOccupationChoi, tabiaBobOccupationChoi,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Prod.fst, Prod.snd]


end WernerNPT.Tabia
