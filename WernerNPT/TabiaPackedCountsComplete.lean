import WernerNPT.TabiaPackedCountRange00
import WernerNPT.TabiaPackedCountRange01
import WernerNPT.TabiaPackedCountRange02
import WernerNPT.TabiaPackedCountRange03
import WernerNPT.TabiaPackedCountRange04
import WernerNPT.TabiaPackedCountRange05
import WernerNPT.TabiaPackedCountRange06
import WernerNPT.TabiaPackedCountRange07
import WernerNPT.TabiaPackedCountRange08
import WernerNPT.TabiaPackedCountRange09
import WernerNPT.TabiaPackedCountRange10
import WernerNPT.TabiaPackedCountRange11
import WernerNPT.TabiaPackedCountRange12
import WernerNPT.TabiaPackedCountRange13
import WernerNPT.TabiaPackedCountRange14
import WernerNPT.TabiaPackedCountRange15
import WernerNPT.TabiaPackedCountRange16
import WernerNPT.TabiaPackedCountRange17
import WernerNPT.TabiaPackedCountRange18
import WernerNPT.TabiaPackedCountRange19
import WernerNPT.TabiaPackedCountRange20
import WernerNPT.TabiaPackedCountRange21
import WernerNPT.TabiaPackedCountRange22
import WernerNPT.TabiaPackedCountRange23
import WernerNPT.TabiaPackedCountRange24
import WernerNPT.TabiaPackedCountRange25
import WernerNPT.TabiaPackedCountRange26
import WernerNPT.TabiaPackedCountRange27
import WernerNPT.TabiaPackedCountRange28
import WernerNPT.TabiaPackedCountRange29
import WernerNPT.TabiaPackedCountRange30
import WernerNPT.TabiaPackedCountRange31
import WernerNPT.TabiaPackedCountRange32
import WernerNPT.TabiaPackedCountRange33
import WernerNPT.TabiaPackedCountRange34
import WernerNPT.TabiaPackedCountRange35
import WernerNPT.TabiaPackedCountRange36
import WernerNPT.TabiaPackedCountRange37
import WernerNPT.TabiaPackedCountRange38
import WernerNPT.TabiaPackedCountRange39
import Lean.Elab.Tactic.Omega

namespace WernerNPT.Tabia

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def tabiaPackedCountsCertified (d : TabiaDiagram) : TabiaPackedSingletonDiagram := by
  have hlim := d.isLt
  exact
    if h : d.val < 10 then
      tabiaPackedCountRange00 ⟨d.val-0,by omega⟩
    else if h : d.val < 20 then
      tabiaPackedCountRange01 ⟨d.val-10,by omega⟩
    else if h : d.val < 30 then
      tabiaPackedCountRange02 ⟨d.val-20,by omega⟩
    else if h : d.val < 40 then
      tabiaPackedCountRange03 ⟨d.val-30,by omega⟩
    else if h : d.val < 50 then
      tabiaPackedCountRange04 ⟨d.val-40,by omega⟩
    else if h : d.val < 60 then
      tabiaPackedCountRange05 ⟨d.val-50,by omega⟩
    else if h : d.val < 70 then
      tabiaPackedCountRange06 ⟨d.val-60,by omega⟩
    else if h : d.val < 80 then
      tabiaPackedCountRange07 ⟨d.val-70,by omega⟩
    else if h : d.val < 90 then
      tabiaPackedCountRange08 ⟨d.val-80,by omega⟩
    else if h : d.val < 100 then
      tabiaPackedCountRange09 ⟨d.val-90,by omega⟩
    else if h : d.val < 110 then
      tabiaPackedCountRange10 ⟨d.val-100,by omega⟩
    else if h : d.val < 120 then
      tabiaPackedCountRange11 ⟨d.val-110,by omega⟩
    else if h : d.val < 130 then
      tabiaPackedCountRange12 ⟨d.val-120,by omega⟩
    else if h : d.val < 140 then
      tabiaPackedCountRange13 ⟨d.val-130,by omega⟩
    else if h : d.val < 150 then
      tabiaPackedCountRange14 ⟨d.val-140,by omega⟩
    else if h : d.val < 160 then
      tabiaPackedCountRange15 ⟨d.val-150,by omega⟩
    else if h : d.val < 170 then
      tabiaPackedCountRange16 ⟨d.val-160,by omega⟩
    else if h : d.val < 180 then
      tabiaPackedCountRange17 ⟨d.val-170,by omega⟩
    else if h : d.val < 190 then
      tabiaPackedCountRange18 ⟨d.val-180,by omega⟩
    else if h : d.val < 200 then
      tabiaPackedCountRange19 ⟨d.val-190,by omega⟩
    else if h : d.val < 210 then
      tabiaPackedCountRange20 ⟨d.val-200,by omega⟩
    else if h : d.val < 220 then
      tabiaPackedCountRange21 ⟨d.val-210,by omega⟩
    else if h : d.val < 230 then
      tabiaPackedCountRange22 ⟨d.val-220,by omega⟩
    else if h : d.val < 240 then
      tabiaPackedCountRange23 ⟨d.val-230,by omega⟩
    else if h : d.val < 250 then
      tabiaPackedCountRange24 ⟨d.val-240,by omega⟩
    else if h : d.val < 260 then
      tabiaPackedCountRange25 ⟨d.val-250,by omega⟩
    else if h : d.val < 270 then
      tabiaPackedCountRange26 ⟨d.val-260,by omega⟩
    else if h : d.val < 280 then
      tabiaPackedCountRange27 ⟨d.val-270,by omega⟩
    else if h : d.val < 290 then
      tabiaPackedCountRange28 ⟨d.val-280,by omega⟩
    else if h : d.val < 300 then
      tabiaPackedCountRange29 ⟨d.val-290,by omega⟩
    else if h : d.val < 310 then
      tabiaPackedCountRange30 ⟨d.val-300,by omega⟩
    else if h : d.val < 320 then
      tabiaPackedCountRange31 ⟨d.val-310,by omega⟩
    else if h : d.val < 330 then
      tabiaPackedCountRange32 ⟨d.val-320,by omega⟩
    else if h : d.val < 340 then
      tabiaPackedCountRange33 ⟨d.val-330,by omega⟩
    else if h : d.val < 350 then
      tabiaPackedCountRange34 ⟨d.val-340,by omega⟩
    else if h : d.val < 360 then
      tabiaPackedCountRange35 ⟨d.val-350,by omega⟩
    else if h : d.val < 370 then
      tabiaPackedCountRange36 ⟨d.val-360,by omega⟩
    else if h : d.val < 380 then
      tabiaPackedCountRange37 ⟨d.val-370,by omega⟩
    else if h : d.val < 390 then
      tabiaPackedCountRange38 ⟨d.val-380,by omega⟩
    else tabiaPackedCountRange39 ⟨d.val-390,by omega⟩

theorem tabia_packed_counts_certified_eq (d : TabiaDiagram) :
    tabiaPackedCountsCertified d=tabiaPackSingletonDiagram d := by
  have hlim := d.isLt
  unfold tabiaPackedCountsCertified
  by_cases h00 : d.val < 10
  · rw [dif_pos h00]
    refine (tabiaPackedCountRange00_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 0 + 0 = d.val
    omega
  rw [dif_neg h00]
  by_cases h01 : d.val < 20
  · rw [dif_pos h01]
    refine (tabiaPackedCountRange01_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 10 + 10 = d.val
    omega
  rw [dif_neg h01]
  by_cases h02 : d.val < 30
  · rw [dif_pos h02]
    refine (tabiaPackedCountRange02_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 20 + 20 = d.val
    omega
  rw [dif_neg h02]
  by_cases h03 : d.val < 40
  · rw [dif_pos h03]
    refine (tabiaPackedCountRange03_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 30 + 30 = d.val
    omega
  rw [dif_neg h03]
  by_cases h04 : d.val < 50
  · rw [dif_pos h04]
    refine (tabiaPackedCountRange04_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 40 + 40 = d.val
    omega
  rw [dif_neg h04]
  by_cases h05 : d.val < 60
  · rw [dif_pos h05]
    refine (tabiaPackedCountRange05_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 50 + 50 = d.val
    omega
  rw [dif_neg h05]
  by_cases h06 : d.val < 70
  · rw [dif_pos h06]
    refine (tabiaPackedCountRange06_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 60 + 60 = d.val
    omega
  rw [dif_neg h06]
  by_cases h07 : d.val < 80
  · rw [dif_pos h07]
    refine (tabiaPackedCountRange07_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 70 + 70 = d.val
    omega
  rw [dif_neg h07]
  by_cases h08 : d.val < 90
  · rw [dif_pos h08]
    refine (tabiaPackedCountRange08_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 80 + 80 = d.val
    omega
  rw [dif_neg h08]
  by_cases h09 : d.val < 100
  · rw [dif_pos h09]
    refine (tabiaPackedCountRange09_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 90 + 90 = d.val
    omega
  rw [dif_neg h09]
  by_cases h10 : d.val < 110
  · rw [dif_pos h10]
    refine (tabiaPackedCountRange10_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 100 + 100 = d.val
    omega
  rw [dif_neg h10]
  by_cases h11 : d.val < 120
  · rw [dif_pos h11]
    refine (tabiaPackedCountRange11_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 110 + 110 = d.val
    omega
  rw [dif_neg h11]
  by_cases h12 : d.val < 130
  · rw [dif_pos h12]
    refine (tabiaPackedCountRange12_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 120 + 120 = d.val
    omega
  rw [dif_neg h12]
  by_cases h13 : d.val < 140
  · rw [dif_pos h13]
    refine (tabiaPackedCountRange13_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 130 + 130 = d.val
    omega
  rw [dif_neg h13]
  by_cases h14 : d.val < 150
  · rw [dif_pos h14]
    refine (tabiaPackedCountRange14_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 140 + 140 = d.val
    omega
  rw [dif_neg h14]
  by_cases h15 : d.val < 160
  · rw [dif_pos h15]
    refine (tabiaPackedCountRange15_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 150 + 150 = d.val
    omega
  rw [dif_neg h15]
  by_cases h16 : d.val < 170
  · rw [dif_pos h16]
    refine (tabiaPackedCountRange16_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 160 + 160 = d.val
    omega
  rw [dif_neg h16]
  by_cases h17 : d.val < 180
  · rw [dif_pos h17]
    refine (tabiaPackedCountRange17_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 170 + 170 = d.val
    omega
  rw [dif_neg h17]
  by_cases h18 : d.val < 190
  · rw [dif_pos h18]
    refine (tabiaPackedCountRange18_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 180 + 180 = d.val
    omega
  rw [dif_neg h18]
  by_cases h19 : d.val < 200
  · rw [dif_pos h19]
    refine (tabiaPackedCountRange19_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 190 + 190 = d.val
    omega
  rw [dif_neg h19]
  by_cases h20 : d.val < 210
  · rw [dif_pos h20]
    refine (tabiaPackedCountRange20_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 200 + 200 = d.val
    omega
  rw [dif_neg h20]
  by_cases h21 : d.val < 220
  · rw [dif_pos h21]
    refine (tabiaPackedCountRange21_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 210 + 210 = d.val
    omega
  rw [dif_neg h21]
  by_cases h22 : d.val < 230
  · rw [dif_pos h22]
    refine (tabiaPackedCountRange22_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 220 + 220 = d.val
    omega
  rw [dif_neg h22]
  by_cases h23 : d.val < 240
  · rw [dif_pos h23]
    refine (tabiaPackedCountRange23_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 230 + 230 = d.val
    omega
  rw [dif_neg h23]
  by_cases h24 : d.val < 250
  · rw [dif_pos h24]
    refine (tabiaPackedCountRange24_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 240 + 240 = d.val
    omega
  rw [dif_neg h24]
  by_cases h25 : d.val < 260
  · rw [dif_pos h25]
    refine (tabiaPackedCountRange25_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 250 + 250 = d.val
    omega
  rw [dif_neg h25]
  by_cases h26 : d.val < 270
  · rw [dif_pos h26]
    refine (tabiaPackedCountRange26_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 260 + 260 = d.val
    omega
  rw [dif_neg h26]
  by_cases h27 : d.val < 280
  · rw [dif_pos h27]
    refine (tabiaPackedCountRange27_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 270 + 270 = d.val
    omega
  rw [dif_neg h27]
  by_cases h28 : d.val < 290
  · rw [dif_pos h28]
    refine (tabiaPackedCountRange28_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 280 + 280 = d.val
    omega
  rw [dif_neg h28]
  by_cases h29 : d.val < 300
  · rw [dif_pos h29]
    refine (tabiaPackedCountRange29_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 290 + 290 = d.val
    omega
  rw [dif_neg h29]
  by_cases h30 : d.val < 310
  · rw [dif_pos h30]
    refine (tabiaPackedCountRange30_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 300 + 300 = d.val
    omega
  rw [dif_neg h30]
  by_cases h31 : d.val < 320
  · rw [dif_pos h31]
    refine (tabiaPackedCountRange31_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 310 + 310 = d.val
    omega
  rw [dif_neg h31]
  by_cases h32 : d.val < 330
  · rw [dif_pos h32]
    refine (tabiaPackedCountRange32_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 320 + 320 = d.val
    omega
  rw [dif_neg h32]
  by_cases h33 : d.val < 340
  · rw [dif_pos h33]
    refine (tabiaPackedCountRange33_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 330 + 330 = d.val
    omega
  rw [dif_neg h33]
  by_cases h34 : d.val < 350
  · rw [dif_pos h34]
    refine (tabiaPackedCountRange34_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 340 + 340 = d.val
    omega
  rw [dif_neg h34]
  by_cases h35 : d.val < 360
  · rw [dif_pos h35]
    refine (tabiaPackedCountRange35_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 350 + 350 = d.val
    omega
  rw [dif_neg h35]
  by_cases h36 : d.val < 370
  · rw [dif_pos h36]
    refine (tabiaPackedCountRange36_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 360 + 360 = d.val
    omega
  rw [dif_neg h36]
  by_cases h37 : d.val < 380
  · rw [dif_pos h37]
    refine (tabiaPackedCountRange37_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 370 + 370 = d.val
    omega
  rw [dif_neg h37]
  by_cases h38 : d.val < 390
  · rw [dif_pos h38]
    refine (tabiaPackedCountRange38_spec _).trans
      (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
    change d.val - 380 + 380 = d.val
    omega
  rw [dif_neg h38]
  refine (tabiaPackedCountRange39_spec _).trans
    (congrArg tabiaPackSingletonDiagram (Fin.ext ?_))
  change d.val - 390 + 390 = d.val
  omega

end WernerNPT.Tabia
