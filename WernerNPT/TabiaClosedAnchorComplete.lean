import WernerNPT.TabiaClosedAnchorRange00
import WernerNPT.TabiaClosedAnchorRange01
import WernerNPT.TabiaClosedAnchorRange02
import WernerNPT.TabiaClosedAnchorRange03
import WernerNPT.TabiaClosedAnchorRange04
import WernerNPT.TabiaClosedAnchorRange05
import WernerNPT.TabiaClosedAnchorRange06
import WernerNPT.TabiaClosedAnchorRange07
import WernerNPT.TabiaClosedAnchorRange08
import WernerNPT.TabiaClosedAnchorRange09
import WernerNPT.TabiaClosedAnchorRange10
import WernerNPT.TabiaClosedAnchorRange11
import WernerNPT.TabiaClosedAnchorRange12
import WernerNPT.TabiaClosedAnchorRange13
import WernerNPT.TabiaClosedAnchorRange14
import WernerNPT.TabiaClosedAnchorRange15
import WernerNPT.TabiaClosedAnchorRange16
import WernerNPT.TabiaClosedAnchorRange17
import WernerNPT.TabiaClosedAnchorRange18
import WernerNPT.TabiaClosedAnchorRange19
import WernerNPT.TabiaClosedAnchorRange20
import WernerNPT.TabiaClosedAnchorRange21
import WernerNPT.TabiaClosedAnchorRange22

namespace WernerNPT.Tabia

set_option maxRecDepth 12000 in
set_option maxHeartbeats 300000 in
/-- Both closed-form diagrams agree with the anchor table on every balanced row. -/
theorem tabia_closed_anchor_complete (completion : Bool) (c : Fin 2) (i : Fin 716) :
    diagramOccupationBilinear tabiaInputTransposeSites
      (tabiaDiagramPermutation (tabiaIdentityOrCompletion completion))
      tabiaSiteGroup tabiaCoreOccupation
      (occupationSparseColumn [(tabiaBalancedCore i,1)])
      (occupationSparseColumn (tabiaProbeAnchorColumn c)) =
      tabiaAnchorTableEntry c i (tabiaIdentityOrCompletion completion) := by
  apply tabia_closed_anchor_entry_eq_table
  have hib := i.isLt
  by_cases h00 : i.val < 32
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_00
      completion c i (by omega) (by omega)
  by_cases h01 : i.val < 64
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_01
      completion c i (by omega) (by omega)
  by_cases h02 : i.val < 96
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_02
      completion c i (by omega) (by omega)
  by_cases h03 : i.val < 128
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_03
      completion c i (by omega) (by omega)
  by_cases h04 : i.val < 160
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_04
      completion c i (by omega) (by omega)
  by_cases h05 : i.val < 192
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_05
      completion c i (by omega) (by omega)
  by_cases h06 : i.val < 224
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_06
      completion c i (by omega) (by omega)
  by_cases h07 : i.val < 256
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_07
      completion c i (by omega) (by omega)
  by_cases h08 : i.val < 288
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_08
      completion c i (by omega) (by omega)
  by_cases h09 : i.val < 320
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_09
      completion c i (by omega) (by omega)
  by_cases h10 : i.val < 352
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_10
      completion c i (by omega) (by omega)
  by_cases h11 : i.val < 384
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_11
      completion c i (by omega) (by omega)
  by_cases h12 : i.val < 416
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_12
      completion c i (by omega) (by omega)
  by_cases h13 : i.val < 448
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_13
      completion c i (by omega) (by omega)
  by_cases h14 : i.val < 480
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_14
      completion c i (by omega) (by omega)
  by_cases h15 : i.val < 512
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_15
      completion c i (by omega) (by omega)
  by_cases h16 : i.val < 544
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_16
      completion c i (by omega) (by omega)
  by_cases h17 : i.val < 576
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_17
      completion c i (by omega) (by omega)
  by_cases h18 : i.val < 608
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_18
      completion c i (by omega) (by omega)
  by_cases h19 : i.val < 640
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_19
      completion c i (by omega) (by omega)
  by_cases h20 : i.val < 672
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_20
      completion c i (by omega) (by omega)
  by_cases h21 : i.val < 704
  · exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_21
      completion c i (by omega) (by omega)
  exact tabia_closed_anchor_range_apply tabia_closed_anchor_range_22
    completion c i (by omega) (by omega)

end WernerNPT.Tabia
