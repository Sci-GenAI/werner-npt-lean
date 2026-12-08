import WernerNPT.TabiaAnchorNativeRange00
import WernerNPT.TabiaAnchorNativeRange01
import WernerNPT.TabiaAnchorNativeRange02
import WernerNPT.TabiaAnchorNativeRange03
import WernerNPT.TabiaAnchorNativeRange04
import WernerNPT.TabiaAnchorNativeRange05
import WernerNPT.TabiaAnchorNativeRange06
import WernerNPT.TabiaAnchorNativeRange07
import WernerNPT.TabiaAnchorNativeRange08
import WernerNPT.TabiaAnchorNativeRange09
import WernerNPT.TabiaAnchorNativeRange10
import WernerNPT.TabiaAnchorNativeRange11
import WernerNPT.TabiaAnchorNativeRange12
import WernerNPT.TabiaAnchorNativeRange13
import WernerNPT.TabiaAnchorNativeRange14
import WernerNPT.TabiaAnchorNativeRange15
import WernerNPT.TabiaAnchorNativeRange16
import WernerNPT.TabiaAnchorNativeRange17
import WernerNPT.TabiaAnchorNativeRange18
import WernerNPT.TabiaAnchorNativeRange19
import WernerNPT.TabiaAnchorNativeRange20
import WernerNPT.TabiaAnchorNativeRange21
import WernerNPT.TabiaAnchorNativeRange22
import WernerNPT.TabiaAnchorNativeRange23
import WernerNPT.TabiaAnchorNativeRange24
import WernerNPT.TabiaAnchorNativeRange25
import WernerNPT.TabiaAnchorNativeRange26
import WernerNPT.TabiaAnchorNativeRange27
import WernerNPT.TabiaAnchorNativeRange28
import WernerNPT.TabiaAnchorNativeRange29
import WernerNPT.TabiaAnchorNativeRange30
import WernerNPT.TabiaAnchorNativeRange31
import WernerNPT.TabiaAnchorNativeRange32
import WernerNPT.TabiaAnchorNativeRange33
import WernerNPT.TabiaAnchorNativeRange34
import WernerNPT.TabiaAnchorNativeRange35
import WernerNPT.TabiaAnchorNativeRange36
import WernerNPT.TabiaAnchorNativeRange37
import WernerNPT.TabiaAnchorNativeRange38
import WernerNPT.TabiaAnchorNativeRange39
import WernerNPT.TabiaCoreAnchorClosedReduction

open Matrix

namespace WernerNPT.Tabia

private theorem checked_range (start count : ℕ) (hn : start+count≤398)
    (rangeCheck : ∀ i : Fin count, i.val+start ≠ 24 → i.val+start ≠ 397 →
      tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) ⟨i.val+start, by omega⟩ = true)
    (d : TabiaDiagram) (hk : d ≠ 24) (hi : d ≠ 397) (h0 : start ≤ d.val)
    (h1 : d.val < start+count) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) d = true := by
  let i : Fin count := ⟨d.val-start, by omega⟩
  have he : i.val+start = d.val := by dsimp [i]; omega
  have he' : (⟨i.val+start, by omega⟩ : TabiaDiagram) = d := Fin.ext he
  have hc := rangeCheck i
    (fun h => hk (Fin.ext (he.symm.trans h)))
    (fun h => hi (Fin.ext (he.symm.trans h)))
  rwa [he'] at hc

private theorem checked_open_diagrams (d : TabiaDiagram) (hk : d ≠ 24) (hi : d ≠ 397) :
    tabiaAnchorDiagramCheck (Vector.ofFn tabiaBalancedCore) d = true := by
  by_cases h10 : d.val < 10
  · exact checked_range 0 10 (by decide) tabia_native_anchor_range_00 d hk hi (by omega) (by omega)
  by_cases h20 : d.val < 20
  · exact checked_range 10 10 (by decide) tabia_native_anchor_range_01 d hk hi (by omega) (by omega)
  by_cases h30 : d.val < 30
  · exact checked_range 20 10 (by decide) tabia_native_anchor_range_02 d hk hi (by omega) (by omega)
  by_cases h40 : d.val < 40
  · exact checked_range 30 10 (by decide) tabia_native_anchor_range_03 d hk hi (by omega) (by omega)
  by_cases h50 : d.val < 50
  · exact checked_range 40 10 (by decide) tabia_native_anchor_range_04 d hk hi (by omega) (by omega)
  by_cases h60 : d.val < 60
  · exact checked_range 50 10 (by decide) tabia_native_anchor_range_05 d hk hi (by omega) (by omega)
  by_cases h70 : d.val < 70
  · exact checked_range 60 10 (by decide) tabia_native_anchor_range_06 d hk hi (by omega) (by omega)
  by_cases h80 : d.val < 80
  · exact checked_range 70 10 (by decide) tabia_native_anchor_range_07 d hk hi (by omega) (by omega)
  by_cases h90 : d.val < 90
  · exact checked_range 80 10 (by decide) tabia_native_anchor_range_08 d hk hi (by omega) (by omega)
  by_cases h100 : d.val < 100
  · exact checked_range 90 10 (by decide) tabia_native_anchor_range_09 d hk hi (by omega) (by omega)
  by_cases h110 : d.val < 110
  · exact checked_range 100 10 (by decide) tabia_native_anchor_range_10 d hk hi (by omega) (by omega)
  by_cases h120 : d.val < 120
  · exact checked_range 110 10 (by decide) tabia_native_anchor_range_11 d hk hi (by omega) (by omega)
  by_cases h130 : d.val < 130
  · exact checked_range 120 10 (by decide) tabia_native_anchor_range_12 d hk hi (by omega) (by omega)
  by_cases h140 : d.val < 140
  · exact checked_range 130 10 (by decide) tabia_native_anchor_range_13 d hk hi (by omega) (by omega)
  by_cases h150 : d.val < 150
  · exact checked_range 140 10 (by decide) tabia_native_anchor_range_14 d hk hi (by omega) (by omega)
  by_cases h160 : d.val < 160
  · exact checked_range 150 10 (by decide) tabia_native_anchor_range_15 d hk hi (by omega) (by omega)
  by_cases h170 : d.val < 170
  · exact checked_range 160 10 (by decide) tabia_native_anchor_range_16 d hk hi (by omega) (by omega)
  by_cases h180 : d.val < 180
  · exact checked_range 170 10 (by decide) tabia_native_anchor_range_17 d hk hi (by omega) (by omega)
  by_cases h190 : d.val < 190
  · exact checked_range 180 10 (by decide) tabia_native_anchor_range_18 d hk hi (by omega) (by omega)
  by_cases h200 : d.val < 200
  · exact checked_range 190 10 (by decide) tabia_native_anchor_range_19 d hk hi (by omega) (by omega)
  by_cases h210 : d.val < 210
  · exact checked_range 200 10 (by decide) tabia_native_anchor_range_20 d hk hi (by omega) (by omega)
  by_cases h220 : d.val < 220
  · exact checked_range 210 10 (by decide) tabia_native_anchor_range_21 d hk hi (by omega) (by omega)
  by_cases h230 : d.val < 230
  · exact checked_range 220 10 (by decide) tabia_native_anchor_range_22 d hk hi (by omega) (by omega)
  by_cases h240 : d.val < 240
  · exact checked_range 230 10 (by decide) tabia_native_anchor_range_23 d hk hi (by omega) (by omega)
  by_cases h250 : d.val < 250
  · exact checked_range 240 10 (by decide) tabia_native_anchor_range_24 d hk hi (by omega) (by omega)
  by_cases h260 : d.val < 260
  · exact checked_range 250 10 (by decide) tabia_native_anchor_range_25 d hk hi (by omega) (by omega)
  by_cases h270 : d.val < 270
  · exact checked_range 260 10 (by decide) tabia_native_anchor_range_26 d hk hi (by omega) (by omega)
  by_cases h280 : d.val < 280
  · exact checked_range 270 10 (by decide) tabia_native_anchor_range_27 d hk hi (by omega) (by omega)
  by_cases h290 : d.val < 290
  · exact checked_range 280 10 (by decide) tabia_native_anchor_range_28 d hk hi (by omega) (by omega)
  by_cases h300 : d.val < 300
  · exact checked_range 290 10 (by decide) tabia_native_anchor_range_29 d hk hi (by omega) (by omega)
  by_cases h310 : d.val < 310
  · exact checked_range 300 10 (by decide) tabia_native_anchor_range_30 d hk hi (by omega) (by omega)
  by_cases h320 : d.val < 320
  · exact checked_range 310 10 (by decide) tabia_native_anchor_range_31 d hk hi (by omega) (by omega)
  by_cases h330 : d.val < 330
  · exact checked_range 320 10 (by decide) tabia_native_anchor_range_32 d hk hi (by omega) (by omega)
  by_cases h340 : d.val < 340
  · exact checked_range 330 10 (by decide) tabia_native_anchor_range_33 d hk hi (by omega) (by omega)
  by_cases h350 : d.val < 350
  · exact checked_range 340 10 (by decide) tabia_native_anchor_range_34 d hk hi (by omega) (by omega)
  by_cases h360 : d.val < 360
  · exact checked_range 350 10 (by decide) tabia_native_anchor_range_35 d hk hi (by omega) (by omega)
  by_cases h370 : d.val < 370
  · exact checked_range 360 10 (by decide) tabia_native_anchor_range_36 d hk hi (by omega) (by omega)
  by_cases h380 : d.val < 380
  · exact checked_range 370 10 (by decide) tabia_native_anchor_range_37 d hk hi (by omega) (by omega)
  by_cases h390 : d.val < 390
  · exact checked_range 380 10 (by decide) tabia_native_anchor_range_38 d hk hi (by omega) (by omega)
  exact checked_range 390 8 (by decide) tabia_native_anchor_range_39 d hk hi (by omega) (by omega)

/-- Full core anchor equation using compiled exact arithmetic for
the open diagrams and kernel proofs for the two closed diagrams. -/
theorem tabia_core_anchor_equation_native (c : Fin 2) :
    (tabiaCoreDefectNumerator+tabiaCoreCrossNumerator) *ᵥ tabiaScaledKernelAnchorEntry c=0 :=
  tabia_core_anchor_equation_of_open_diagrams
    (fun d hk hi => tabia_physical_anchor_entries_of_check d (checked_open_diagrams d hk hi)) c

end WernerNPT.Tabia
