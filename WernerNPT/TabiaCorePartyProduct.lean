import WernerNPT.TabiaProductNumerator
import WernerNPT.TabiaProductDiagramCounts
import WernerNPT.TabiaProductPointwiseFactors
import WernerNPT.TabiaProductScaleArithmetic

namespace WernerNPT.Tabia

set_option maxRecDepth 4000 in
set_option maxHeartbeats 250000 in
/-- Sum the four physical pairing counts and identify the result
with the scaled product entry in the original party occupations. -/
theorem tabia_core_party_product (u v : TabiaPartyOccupation × TabiaPartyOccupation) :
    (tabiaCoreProductNumerator (tabiaCoreFromParty u) (tabiaCoreFromParty v) : ℂ) =
      (tabiaProductScale : ℂ) *
        faisalProductChoi (tabiaAliceOccupationChoi (11235000/754973))
          (tabiaBobOccupationChoi (-1080/1109)) (tabiaCoreFromParty u) (tabiaCoreFromParty v) := by
  let r := tabiaCoreFromParty u
  let t := tabiaCoreFromParty v
  let a₀ := tabiaPartyDiagram tabiaAlicePartyTransposeSites false u.1 v.1
  let a₁ := tabiaPartyDiagram tabiaAlicePartyTransposeSites true u.1 v.1
  let b₀ := tabiaPartyDiagram ∅ false u.2 v.2
  let b₁ := tabiaPartyDiagram ∅ true u.2 v.2
  change (tabiaCoreProductNumerator r t : ℂ) = _
  rw [tabiaCoreProductNumerator,Matrix.of_apply]
  have hCounts := tabia_product_count_identity
    (tabiaCoreDiagram 397 r t) (tabiaCoreDiagram 374 r t) (tabiaCoreDiagram 392 r t)
    (tabiaCoreDiagram 372 r t) a₀ a₁ b₀ b₁
    (tabia_product_count00 u v) (tabia_product_count10 u v)
    (tabia_product_count01 u v) (tabia_product_count11 u v)
  have hChoi := tabia_local_choi_product_apply (-1080/1109) (11235000/754973) u v
  exact hCounts.trans (congrArg (fun z : ℂ => (tabiaProductScale : ℂ)*z) hChoi.symm)

end WernerNPT.Tabia
