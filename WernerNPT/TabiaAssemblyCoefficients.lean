import WernerNPT.TabiaQutritDiagrams

namespace WernerNPT.Tabia

-- Common-denominator coefficients for the three positivity tests.
-- Per-diagram arithmetic replay SHA-256 d32efa748da9a49cf2fbd9cf97e0791e2302d3587364cda5a4cea32c7d4e3db9
set_option maxRecDepth 15000
set_option maxHeartbeats 0

private def tabiaOutputSwapIndex : Array Nat := #[
  0, 2, 1, 3, 11, 13, 12, 15, 14, 17, 16, 4, 6, 5, 8, 7,
  10, 9, 18, 22, 21, 20, 19, 23, 24, 25, 27, 26, 28, 37, 39, 38,
  41, 40, 42, 44, 43, 29, 31, 30, 33, 32, 34, 36, 35, 45, 47, 46,
  51, 50, 49, 48, 55, 54, 53, 52, 56, 57, 58, 60, 59, 61, 70, 72,
  71, 74, 73, 75, 77, 76, 62, 64, 63, 66, 65, 67, 69, 68, 78, 80,
  79, 84, 83, 82, 81, 85, 89, 88, 87, 86, 90, 91, 92, 94, 93, 95,
  104, 106, 105, 108, 107, 109, 111, 110, 96, 98, 97, 100, 99, 101, 103, 102,
  112, 114, 113, 118, 117, 116, 115, 119, 123, 122, 121, 120, 124, 125, 126, 128,
  127, 129, 138, 140, 139, 142, 141, 143, 145, 144, 130, 132, 131, 134, 133, 135,
  137, 136, 146, 148, 147, 152, 151, 150, 149, 153, 157, 156, 155, 154, 158, 159,
  160, 162, 161, 163, 172, 174, 173, 176, 175, 177, 179, 178, 164, 166, 165, 168,
  167, 169, 171, 170, 180, 182, 181, 186, 185, 184, 183, 187, 191, 190, 189, 188,
  192, 193, 194, 196, 195, 197, 206, 208, 207, 210, 209, 211, 213, 212, 198, 200,
  199, 202, 201, 203, 205, 204, 214, 216, 215, 220, 219, 218, 217, 221, 225, 224,
  223, 222, 226, 227, 228, 230, 229, 231, 240, 242, 241, 244, 243, 245, 247, 246,
  232, 234, 233, 236, 235, 237, 239, 238, 248, 250, 249, 254, 253, 252, 251, 255,
  259, 258, 257, 256, 260, 261, 262, 264, 263, 265, 274, 276, 275, 278, 277, 279,
  281, 280, 266, 268, 267, 270, 269, 271, 273, 272, 282, 284, 283, 288, 287, 286,
  285, 289, 293, 292, 291, 290, 294, 295, 296, 298, 297, 299, 308, 310, 309, 312,
  311, 313, 315, 314, 300, 302, 301, 304, 303, 305, 307, 306, 316, 318, 317, 322,
  321, 320, 319, 323, 327, 326, 325, 324, 328, 329, 330, 332, 331, 333, 342, 344,
  343, 346, 345, 347, 349, 348, 334, 336, 335, 338, 337, 339, 341, 340, 350, 352,
  351, 356, 355, 354, 353, 357, 361, 360, 359, 358, 362, 363, 372, 371, 374, 373,
  375, 377, 376, 365, 364, 367, 366, 368, 370, 369, 379, 378, 383, 382, 381, 380,
  384, 388, 387, 386, 385, 389, 390, 391, 395, 394, 393, 392, 396, 397
]

private def tabiaAdjointIndex : Array Nat := #[
  0, 4, 11, 18, 1, 5, 12, 7, 14, 19, 21, 2, 6, 13, 8, 15,
  20, 22, 3, 9, 16, 10, 17, 23, 24, 25, 29, 37, 45, 26, 30, 38,
  32, 40, 46, 48, 50, 27, 31, 39, 33, 41, 47, 49, 51, 28, 34, 42,
  35, 43, 36, 44, 52, 54, 53, 55, 56, 57, 58, 62, 70, 78, 59, 63,
  71, 65, 73, 79, 81, 83, 60, 64, 72, 66, 74, 80, 82, 84, 61, 67,
  75, 68, 76, 69, 77, 85, 86, 88, 87, 89, 90, 91, 92, 96, 104, 112,
  93, 97, 105, 99, 107, 113, 115, 117, 94, 98, 106, 100, 108, 114, 116, 118,
  95, 101, 109, 102, 110, 103, 111, 119, 120, 122, 121, 123, 124, 125, 126, 130,
  138, 146, 127, 131, 139, 133, 141, 147, 149, 151, 128, 132, 140, 134, 142, 148,
  150, 152, 129, 135, 143, 136, 144, 137, 145, 153, 154, 156, 155, 157, 158, 159,
  160, 164, 172, 180, 161, 165, 173, 167, 175, 181, 183, 185, 162, 166, 174, 168,
  176, 182, 184, 186, 163, 169, 177, 170, 178, 171, 179, 187, 188, 190, 189, 191,
  192, 193, 194, 198, 206, 214, 195, 199, 207, 201, 209, 215, 217, 219, 196, 200,
  208, 202, 210, 216, 218, 220, 197, 203, 211, 204, 212, 205, 213, 221, 222, 224,
  223, 225, 226, 227, 228, 232, 240, 248, 229, 233, 241, 235, 243, 249, 251, 253,
  230, 234, 242, 236, 244, 250, 252, 254, 231, 237, 245, 238, 246, 239, 247, 255,
  256, 258, 257, 259, 260, 261, 262, 266, 274, 282, 263, 267, 275, 269, 277, 283,
  285, 287, 264, 268, 276, 270, 278, 284, 286, 288, 265, 271, 279, 272, 280, 273,
  281, 289, 290, 292, 291, 293, 294, 295, 296, 300, 308, 316, 297, 301, 309, 303,
  311, 317, 319, 321, 298, 302, 310, 304, 312, 318, 320, 322, 299, 305, 313, 306,
  314, 307, 315, 323, 324, 326, 325, 327, 328, 329, 330, 334, 342, 350, 331, 335,
  343, 337, 345, 351, 353, 355, 332, 336, 344, 338, 346, 352, 354, 356, 333, 339,
  347, 340, 348, 341, 349, 357, 358, 360, 359, 361, 362, 363, 364, 371, 366, 373,
  378, 380, 382, 365, 372, 367, 374, 379, 381, 383, 368, 375, 369, 376, 370, 377,
  384, 385, 387, 386, 388, 389, 390, 391, 392, 394, 393, 395, 396, 397
]

private def tabiaInputTransposeIndex : Array Nat := #[
  85, 47, 46, 18, 42, 13, 12, 52, 53, 19, 20, 34, 6, 5, 54, 55,
  21, 22, 3, 9, 10, 16, 17, 23, 24, 119, 80, 79, 45, 75, 39, 38,
  86, 87, 11, 48, 49, 67, 31, 30, 88, 89, 4, 50, 51, 28, 2, 1,
  35, 36, 43, 44, 7, 8, 14, 15, 56, 57, 153, 114, 113, 78, 109, 72,
  71, 120, 121, 37, 81, 82, 101, 64, 63, 122, 123, 29, 83, 84, 61, 27,
  26, 68, 69, 76, 77, 0, 32, 33, 40, 41, 90, 91, 187, 148, 147, 112,
  143, 106, 105, 154, 155, 70, 115, 116, 135, 98, 97, 156, 157, 62, 117, 118,
  95, 60, 59, 102, 103, 110, 111, 25, 65, 66, 73, 74, 124, 125, 221, 182,
  181, 146, 177, 140, 139, 188, 189, 104, 149, 150, 169, 132, 131, 190, 191, 96,
  151, 152, 129, 94, 93, 136, 137, 144, 145, 58, 99, 100, 107, 108, 158, 159,
  255, 216, 215, 180, 211, 174, 173, 222, 223, 138, 183, 184, 203, 166, 165, 224,
  225, 130, 185, 186, 163, 128, 127, 170, 171, 178, 179, 92, 133, 134, 141, 142,
  192, 193, 289, 250, 249, 214, 245, 208, 207, 256, 257, 172, 217, 218, 237, 200,
  199, 258, 259, 164, 219, 220, 197, 162, 161, 204, 205, 212, 213, 126, 167, 168,
  175, 176, 226, 227, 323, 284, 283, 248, 279, 242, 241, 290, 291, 206, 251, 252,
  271, 234, 233, 292, 293, 198, 253, 254, 231, 196, 195, 238, 239, 246, 247, 160,
  201, 202, 209, 210, 260, 261, 357, 318, 317, 282, 313, 276, 275, 324, 325, 240,
  285, 286, 305, 268, 267, 326, 327, 232, 287, 288, 265, 230, 229, 272, 273, 280,
  281, 194, 235, 236, 243, 244, 294, 295, 384, 352, 351, 316, 347, 310, 309, 358,
  359, 274, 319, 320, 339, 302, 301, 360, 361, 266, 321, 322, 299, 264, 263, 306,
  307, 314, 315, 228, 269, 270, 277, 278, 328, 329, 391, 379, 378, 350, 375, 344,
  343, 385, 386, 308, 353, 354, 368, 336, 335, 387, 388, 300, 355, 356, 333, 298,
  297, 340, 341, 348, 349, 262, 303, 304, 311, 312, 362, 363, 372, 371, 392, 393,
  342, 380, 381, 365, 364, 394, 395, 334, 382, 383, 332, 331, 369, 370, 376, 377,
  296, 337, 338, 345, 346, 389, 390, 330, 366, 367, 373, 374, 396, 397
]

private def tableIndex (table : Array Nat) (i : TabiaDiagram) : TabiaDiagram :=
  ⟨table[i.val]! % 398, Nat.mod_lt _ (by decide)⟩

def tabiaAssemblyOutputSwap := tableIndex tabiaOutputSwapIndex

/-- Permutation of diagram indices for the conjugated input partial transpose. -/
def tabiaAssemblyInputTranspose := tableIndex tabiaInputTransposeIndex

/-- Permutation of diagram indices for full adjoint. -/
def tabiaAssemblyAdjoint := tableIndex tabiaAdjointIndex

private def tabiaProductChoiCommonNumerator (i : TabiaDiagram) : Int :=
  if i.val=397 then 3017168359405200000000000
  else if i.val=374 then 44899468614000000000000000
  else if i.val=392 then -2938270359024000000000000
  else if i.val=372 then -43725361680000000000000000
  else 0

def tabiaAssemblyScaledDiagonal (test : Fin 3) (i : TabiaDiagram) : Int :=
  match test.val with
  | 0 => tabiaDefectNumerator i + (if i.val=24 then (tabiaDiagramDenominator : Int) else 0)
  | 1 => 2*tabiaProductChoiCommonNumerator i - 837265057*tabiaDefectNumerator i
  | _ => let j := tableIndex tabiaInputTransposeIndex i
         tabiaProductChoiCommonNumerator j - 837265057*tabiaDefectNumerator j

def tabiaAssemblyScaledCross (test : Fin 3) (i : TabiaDiagram) : Int :=
  match test.val with
  | 0 => tabiaCrossNumerator i + (if i.val=24 then (tabiaDiagramDenominator : Int) else 0)
  | 1 => -837265057*tabiaCrossNumerator i
  | _ => 0 - 837265057*tabiaCrossNumerator
      (tableIndex tabiaAdjointIndex (tableIndex tabiaInputTransposeIndex i))

def tabiaAssemblyFastDiag0 (i : Nat) : Int :=
  if i<398 then
    if i<199 then
      if i<99 then
        if i<49 then
          if i<24 then
            if i<12 then
              if i<6 then
                if i<3 then
                  if i<1 then
                    -116991324604768
                  else
                    if i<2 then
                      189551073829676
                    else
                      62556794932832
                else
                  if i<4 then
                    -136180381168400
                  else
                    if i<5 then
                      189551073829676
                    else
                      -2603878081170
              else
                if i<9 then
                  if i<7 then
                    -119178722810421
                  else
                    if i<8 then
                      2608726760640
                    else
                      -59282286663600
                else
                  if i<10 then
                    -6005167571442
                  else
                    if i<11 then
                      2388999773160
                    else
                      62556794932832
            else
              if i<18 then
                if i<15 then
                  if i<13 then
                    -119178722810421
                  else
                    if i<14 then
                      -9031025203200
                    else
                      -59282286663600
                else
                  if i<16 then
                    -308676087720
                  else
                    if i<17 then
                      5698459887120
                    else
                      116401523958720
              else
                if i<21 then
                  if i<19 then
                    -136180381168400
                  else
                    if i<20 then
                      -6005167571442
                    else
                      5698459887120
                else
                  if i<22 then
                    2388999773160
                  else
                    if i<23 then
                      116401523958720
                    else
                      -2801629630800
          else
            if i<36 then
              if i<30 then
                if i<27 then
                  if i<25 then
                    3612526634316600
                  else
                    if i<26 then
                      286104595696920
                    else
                      -367972278513840
                else
                  if i<28 then
                    -211316712647040
                  else
                    if i<29 then
                      434604125755800
                    else
                      -367972278513840
              else
                if i<33 then
                  if i<31 then
                    608440160568240
                  else
                    if i<32 then
                      209888586147240
                    else
                      -45158630877360
                else
                  if i<34 then
                    140609505156120
                  else
                    if i<35 then
                      -330920862231960
                    else
                      85291508942640
            else
              if i<42 then
                if i<39 then
                  if i<37 then
                    -226601033218560
                  else
                    if i<38 then
                      -211316712647040
                    else
                      209888586147240
                else
                  if i<40 then
                    2668274448840
                  else
                    if i<41 then
                      140609505156120
                    else
                      245426859077400
              else
                if i<45 then
                  if i<43 then
                    70014432327840
                  else
                    if i<44 then
                      -62058835598760
                    else
                      -443827185361560
                else
                  if i<47 then
                    if i<46 then
                      434604125755800
                    else
                      -330920862231960
                  else
                    if i<48 then
                      70014432327840
                    else
                      85291508942640
        else
          if i<74 then
            if i<61 then
              if i<55 then
                if i<52 then
                  if i<50 then
                    -62058835598760
                  else
                    if i<51 then
                      -226601033218560
                    else
                      -443827185361560
                else
                  if i<53 then
                    361202521680
                  else
                    if i<54 then
                      78361180377480
                    else
                      78361180377480
              else
                if i<58 then
                  if i<56 then
                    228883225170600
                  else
                    if i<57 then
                      128132393669280
                    else
                      -98093055060000
                else
                  if i<59 then
                    -962868841454520
                  else
                    if i<60 then
                      -1865102593634280
                    else
                      547553652806160
            else
              if i<67 then
                if i<64 then
                  if i<62 then
                    1262586236871960
                  else
                    if i<63 then
                      -1865102593634280
                    else
                      2199604776969600
                else
                  if i<65 then
                    1161361369448280
                  else
                    if i<66 then
                      92428196220360
                    else
                      469021567374360
              else
                if i<70 then
                  if i<68 then
                    -1621352712699720
                  else
                    if i<69 then
                      -254375524362960
                    else
                      -49534480915920
                else
                  if i<72 then
                    if i<71 then
                      547553652806160
                    else
                      1161361369448280
                  else
                    if i<73 then
                      -109667715557400
                    else
                      469021567374360
          else
            if i<86 then
              if i<80 then
                if i<77 then
                  if i<75 then
                    -429124581685800
                  else
                    if i<76 then
                      -199893022088760
                    else
                      145723034457000
                else
                  if i<78 then
                    -818456763524400
                  else
                    if i<79 then
                      1262586236871960
                    else
                      -1621352712699720
              else
                if i<83 then
                  if i<81 then
                    -199893022088760
                  else
                    if i<82 then
                      -254375524362960
                    else
                      145723034457000
                else
                  if i<84 then
                    -49534480915920
                  else
                    if i<85 then
                      -818456763524400
                    else
                      406567041360480
            else
              if i<92 then
                if i<89 then
                  if i<87 then
                    -67774166820360
                  else
                    if i<88 then
                      -1909106199000
                    else
                      -1909106199000
                else
                  if i<90 then
                    1158449368035960
                  else
                    if i<91 then
                      -372152419198560
                    else
                      363585545242920
              else
                if i<95 then
                  if i<93 then
                    1735654120200
                  else
                    if i<94 then
                      1760859483823440
                    else
                      896562884697480
                else
                  if i<97 then
                    if i<96 then
                      -1187306232152040
                    else
                      1760859483823440
                  else
                    if i<98 then
                      -8078897961093960
                    else
                      2333527692055560
      else
        if i<149 then
          if i<124 then
            if i<111 then
              if i<105 then
                if i<102 then
                  if i<100 then
                    -1495237692508560
                  else
                    if i<101 then
                      -2657294220180600
                    else
                      4391956890921600
                else
                  if i<103 then
                    1852896004039080
                  else
                    if i<104 then
                      919601138776320
                    else
                      896562884697480
              else
                if i<108 then
                  if i<106 then
                    2333527692055560
                  else
                    if i<107 then
                      -169646066029440
                    else
                      -2657294220180600
                else
                  if i<109 then
                    -850666263927480
                  else
                    if i<110 then
                      -1706431093206840
                    else
                      -1225828344981240
            else
              if i<117 then
                if i<114 then
                  if i<112 then
                    2134216670826240
                  else
                    if i<113 then
                      -1187306232152040
                    else
                      4391956890921600
                else
                  if i<115 then
                    -1706431093206840
                  else
                    if i<116 then
                      1852896004039080
                    else
                      -1225828344981240
              else
                if i<120 then
                  if i<118 then
                    919601138776320
                  else
                    if i<119 then
                      2134216670826240
                    else
                      1472170204945440
                else
                  if i<122 then
                    if i<121 then
                      192231234435240
                    else
                      34054555134600
                  else
                    if i<123 then
                      34054555134600
                    else
                      -6378844397365440
          else
            if i<136 then
              if i<130 then
                if i<127 then
                  if i<125 then
                    2163334309816680
                  else
                    if i<126 then
                      -2059562597011920
                    else
                      -3272733300596760
                else
                  if i<128 then
                    -8669708008841880
                  else
                    if i<129 then
                      12643743392280
                    else
                      9835702966449360
              else
                if i<133 then
                  if i<131 then
                    -8669708008841880
                  else
                    if i<132 then
                      14983522626192120
                    else
                      -1755132461082000
                else
                  if i<134 then
                    1906301609011800
                  else
                    if i<135 then
                      6744981327084000
                    else
                      -3894287643366120
            else
              if i<142 then
                if i<139 then
                  if i<137 then
                    -2237421097711800
                  else
                    if i<138 then
                      -4894673036853600
                    else
                      12643743392280
                else
                  if i<140 then
                    -1755132461082000
                  else
                    if i<141 then
                      -457384786218360
                    else
                      6744981327084000
              else
                if i<145 then
                  if i<143 then
                    3053757571104240
                  else
                    if i<144 then
                      -364347154571400
                    else
                      2549902870635120
                else
                  if i<147 then
                    if i<146 then
                      -7441605767756160
                    else
                      9835702966449360
                  else
                    if i<148 then
                      -3894287643366120
                    else
                      -364347154571400
        else
          if i<174 then
            if i<161 then
              if i<155 then
                if i<152 then
                  if i<150 then
                    -2237421097711800
                  else
                    if i<151 then
                      2549902870635120
                    else
                      -4894673036853600
                else
                  if i<153 then
                    -7441605767756160
                  else
                    if i<154 then
                      -4789511636429520
                    else
                      -1894678288743240
              else
                if i<158 then
                  if i<156 then
                    1274237329004640
                  else
                    if i<157 then
                      1274237329004640
                    else
                      10686692413837440
                else
                  if i<159 then
                    -5532967439639640
                  else
                    if i<160 then
                      3785279275978200
                    else
                      -5357802949939440
            else
              if i<167 then
                if i<164 then
                  if i<162 then
                    6183291188594520
                  else
                    if i<163 then
                      8205505328540520
                    else
                      -10391621504223960
                else
                  if i<165 then
                    6183291188594520
                  else
                    if i<166 then
                      -27099900177189840
                    else
                      10093062968548560
              else
                if i<170 then
                  if i<168 then
                    -5214754047583080
                  else
                    if i<169 then
                      -11490182276653080
                    else
                      11509038028608120
                else
                  if i<172 then
                    if i<171 then
                      4940928500147640
                    else
                      7602762415608360
                  else
                    if i<173 then
                      8205505328540520
                    else
                      10093062968548560
          else
            if i<186 then
              if i<180 then
                if i<177 then
                  if i<175 then
                    -8020774263181680
                  else
                    if i<176 then
                      -11490182276653080
                    else
                      -4754622532219560
                else
                  if i<178 then
                    -5079717401718960
                  else
                    if i<179 then
                      -1736812413095760
                    else
                      12166377953609880
              else
                if i<183 then
                  if i<181 then
                    -10391621504223960
                  else
                    if i<182 then
                      11509038028608120
                    else
                      -5079717401718960
                else
                  if i<184 then
                    4940928500147640
                  else
                    if i<185 then
                      -1736812413095760
                    else
                      7602762415608360
            else
              if i<192 then
                if i<189 then
                  if i<187 then
                    12166377953609880
                  else
                    if i<188 then
                      5887067830764120
                    else
                      2878899773349600
                else
                  if i<190 then
                    -2630998545935760
                  else
                    if i<191 then
                      -2630998545935760
                    else
                      -22674654311268960
              else
                if i<195 then
                  if i<193 then
                    10389941530768800
                  else
                    if i<194 then
                      -6723362212126560
                    else
                      2475303883972920
                else
                  if i<197 then
                    if i<196 then
                      -12118302924567840
                    else
                      767854798630920
                  else
                    if i<198 then
                      15516086880294000
                    else
                      -12118302924567840
    else
      if i<298 then
        if i<248 then
          if i<223 then
            if i<211 then
              if i<205 then
                if i<202 then
                  if i<200 then
                    17930679219933480
                  else
                    if i<201 then
                      -6898233517975800
                    else
                      3728891661735240
                else
                  if i<203 then
                    12279649567185000
                  else
                    if i<204 then
                      -1005164029429560
                    else
                      -2684650691923200
              else
                if i<208 then
                  if i<206 then
                    -11868116221601640
                  else
                    if i<207 then
                      767854798630920
                    else
                      -6898233517975800
                else
                  if i<209 then
                    6552599271538320
                  else
                    if i<210 then
                      12279649567185000
                    else
                      -4273627901863320
            else
              if i<217 then
                if i<214 then
                  if i<212 then
                    -1932502368036240
                  else
                    if i<213 then
                      -828392029625160
                    else
                      -8192378002929120
                else
                  if i<215 then
                    15516086880294000
                  else
                    if i<216 then
                      -1005164029429560
                    else
                      -1932502368036240
              else
                if i<220 then
                  if i<218 then
                    -2684650691923200
                  else
                    if i<219 then
                      -828392029625160
                    else
                      -11868116221601640
                else
                  if i<221 then
                    -8192378002929120
                  else
                    if i<222 then
                      -16895516030232840
                    else
                      -7442144871721560
          else
            if i<235 then
              if i<229 then
                if i<226 then
                  if i<224 then
                    9522326786852880
                  else
                    if i<225 then
                      9522326786852880
                    else
                      20069818195747320
                else
                  if i<227 then
                    -13772354880964680
                  else
                    if i<228 then
                      8532436692059280
                    else
                      -4862691401087520
              else
                if i<232 then
                  if i<230 then
                    4779467685392400
                  else
                    if i<231 then
                      -1465618070236320
                    else
                      -2507632849481760
                else
                  if i<233 then
                    4779467685392400
                  else
                    if i<234 then
                      -11923012488507120
                    else
                      9659319368418720
            else
              if i<241 then
                if i<238 then
                  if i<236 then
                    -4215302543251800
                  else
                    if i<237 then
                      -6084212494159800
                    else
                      301195446912360
                else
                  if i<239 then
                    3571589930388480
                  else
                    if i<240 then
                      8244536668608240
                    else
                      -1465618070236320
              else
                if i<244 then
                  if i<242 then
                    9659319368418720
                  else
                    if i<243 then
                      -7288855441948080
                    else
                      -6084212494159800
                else
                  if i<246 then
                    if i<245 then
                      6608083820738400
                    else
                      -306775105116480
                  else
                    if i<247 then
                      310798911182760
                    else
                      -1698037858717200
        else
          if i<273 then
            if i<260 then
              if i<254 then
                if i<251 then
                  if i<249 then
                    -2507632849481760
                  else
                    if i<250 then
                      301195446912360
                    else
                      -306775105116480
                else
                  if i<252 then
                    3571589930388480
                  else
                    if i<253 then
                      310798911182760
                    else
                      8244536668608240
              else
                if i<257 then
                  if i<255 then
                    -1698037858717200
                  else
                    if i<256 then
                      9174678730897680
                    else
                      6657479947918800
                else
                  if i<258 then
                    -10996403535837720
                  else
                    if i<259 then
                      -10996403535837720
                    else
                      -6414201959485320
            else
              if i<266 then
                if i<263 then
                  if i<261 then
                    13094364278955960
                  else
                    if i<262 then
                      -9387499305464280
                    else
                      -5465059885565280
                else
                  if i<264 then
                    -6500639360255040
                  else
                    if i<265 then
                      11773462347606960
                    else
                      2555549739582840
              else
                if i<269 then
                  if i<267 then
                    -6500639360255040
                  else
                    if i<268 then
                      2795435073030600
                    else
                      -588975161294520
                else
                  if i<271 then
                    if i<270 then
                      583970479812720
                    else
                      111635119716120
                  else
                    if i<272 then
                      5577723150559560
                    else
                      -391880002714200
          else
            if i<285 then
              if i<279 then
                if i<276 then
                  if i<274 then
                    -4885289066778120
                  else
                    if i<275 then
                      11773462347606960
                    else
                      -588975161294520
                else
                  if i<277 then
                    -2683656255079800
                  else
                    if i<278 then
                      111635119716120
                    else
                      -8309546098013160
              else
                if i<282 then
                  if i<280 then
                    -6628642616756160
                  else
                    if i<281 then
                      2090392789244760
                    else
                      5156458796689200
                else
                  if i<283 then
                    2555549739582840
                  else
                    if i<284 then
                      5577723150559560
                    else
                      -6628642616756160
            else
              if i<291 then
                if i<288 then
                  if i<286 then
                    -391880002714200
                  else
                    if i<287 then
                      2090392789244760
                    else
                      -4885289066778120
                else
                  if i<289 then
                    5156458796689200
                  else
                    if i<290 then
                      -6112000393939440
                    else
                      -6153227622982440
              else
                if i<294 then
                  if i<292 then
                    8605359336253680
                  else
                    if i<293 then
                      8605359336253680
                    else
                      -6476095971465120
                else
                  if i<296 then
                    if i<295 then
                      -7806448547777880
                    else
                      6326925557032080
                  else
                    if i<297 then
                      2969513945438040
                    else
                      286550961016320
      else
        if i<348 then
          if i<323 then
            if i<310 then
              if i<304 then
                if i<301 then
                  if i<299 then
                    -2968978961108160
                  else
                    if i<300 then
                      1574027031737160
                    else
                      286550961016320
                else
                  if i<302 then
                    -2951767818319320
                  else
                    if i<303 then
                      2843327508381360
                    else
                      -1494659764798200
              else
                if i<307 then
                  if i<305 then
                    1657836352972800
                  else
                    if i<306 then
                      989480679347160
                    else
                      1723511962252080
                else
                  if i<308 then
                    -568602249415200
                  else
                    if i<309 then
                      -2968978961108160
                    else
                      2843327508381360
            else
              if i<316 then
                if i<313 then
                  if i<311 then
                    -5558606967873960
                  else
                    if i<312 then
                      1657836352972800
                    else
                      5413357906636680
                else
                  if i<314 then
                    773176985020440
                  else
                    if i<315 then
                      -2731842272839680
                    else
                      -2343490674885360
              else
                if i<319 then
                  if i<317 then
                    1574027031737160
                  else
                    if i<318 then
                      989480679347160
                    else
                      773176985020440
                else
                  if i<321 then
                    if i<320 then
                      1723511962252080
                    else
                      -2731842272839680
                  else
                    if i<322 then
                      -568602249415200
                    else
                      -2343490674885360
          else
            if i<335 then
              if i<329 then
                if i<326 then
                  if i<324 then
                    -3260082979553400
                  else
                    if i<325 then
                      833349518721720
                    else
                      -475120308302640
                else
                  if i<327 then
                    -475120308302640
                  else
                    if i<328 then
                      3325668239013120
                    else
                      2359083471184440
              else
                if i<332 then
                  if i<330 then
                    -2755808958782880
                  else
                    if i<331 then
                      -528866055277560
                    else
                      91560761772480
                else
                  if i<333 then
                    809842418264880
                  else
                    if i<334 then
                      74689620445440
                    else
                      91560761772480
            else
              if i<341 then
                if i<338 then
                  if i<336 then
                    1047556791721440
                  else
                    if i<337 then
                      -889516916968680
                    else
                      -388383807651840
                else
                  if i<339 then
                    389954152748160
                  else
                    if i<340 then
                      374730926890320
                    else
                      498235808430360
              else
                if i<344 then
                  if i<342 then
                    -403504931629800
                  else
                    if i<343 then
                      809842418264880
                    else
                      -889516916968680
                else
                  if i<346 then
                    if i<345 then
                      -2790477296727120
                    else
                      389954152748160
                  else
                    if i<347 then
                      2300311581127560
                    else
                      -2096105395063680
        else
          if i<373 then
            if i<360 then
              if i<354 then
                if i<351 then
                  if i<349 then
                    238799491290360
                  else
                    if i<350 then
                      1699916025848040
                    else
                      74689620445440
                else
                  if i<352 then
                    374730926890320
                  else
                    if i<353 then
                      -2096105395063680
                    else
                      498235808430360
              else
                if i<357 then
                  if i<355 then
                    238799491290360
                  else
                    if i<356 then
                      -403504931629800
                    else
                      1699916025848040
                else
                  if i<358 then
                    516117266584920
                  else
                    if i<359 then
                      -1374347865650760
                    else
                      221271659448840
            else
              if i<366 then
                if i<363 then
                  if i<361 then
                    221271659448840
                  else
                    if i<362 then
                      -1561502755252440
                    else
                      -188716849120800
                else
                  if i<364 then
                    757120443959880
                  else
                    if i<365 then
                      3720283231424760
                    else
                      -3640551917282280
              else
                if i<369 then
                  if i<367 then
                    -3772074758732280
                  else
                    if i<368 then
                      3682334711895840
                    else
                      65378959485840
                else
                  if i<371 then
                    if i<370 then
                      3800669931578520
                    else
                      -3787981923005280
                  else
                    if i<372 then
                      -3640551917282280
                    else
                      -43375957541116200
          else
            if i<385 then
              if i<379 then
                if i<376 then
                  if i<374 then
                    3682334711895840
                  else
                    if i<375 then
                      43763655691075320
                    else
                      -289884324169440
                else
                  if i<377 then
                    -3706212595044960
                  else
                    if i<378 then
                      3933788791252320
                    else
                      65378959485840
              else
                if i<382 then
                  if i<380 then
                    -289884324169440
                  else
                    if i<381 then
                      3800669931578520
                    else
                      -3706212595044960
                else
                  if i<383 then
                    -3787981923005280
                  else
                    if i<384 then
                      3933788791252320
                    else
                      -466549085522520
            else
              if i<391 then
                if i<388 then
                  if i<386 then
                    -1029334349403360
                  else
                    if i<387 then
                      816760777112280
                    else
                      816760777112280
                else
                  if i<389 then
                    -564585689828160
                  else
                    if i<390 then
                      3117879116712360
                    else
                      -2793533727544560
              else
                if i<394 then
                  if i<392 then
                    -40921085565360
                  else
                    if i<393 then
                      -6815461458765960
                    else
                      3760520938574400
                else
                  if i<396 then
                    if i<395 then
                      3760520938574400
                    else
                      -3726171868779360
                  else
                    if i<397 then
                      -3754105364089080
                    else
                      6815982124551600
  else 0

def tabiaAssemblyFastCross0 (i : Nat) : Int :=
  if i<398 then
    if i<199 then
      if i<99 then
        if i<49 then
          if i<24 then
            if i<12 then
              if i<6 then
                if i<3 then
                  if i<1 then
                    -486760160086200
                  else
                    if i<2 then
                      -147681503129160
                    else
                      1244748683178000
                else
                  if i<4 then
                    -39095342165880
                  else
                    if i<5 then
                      1244748683178000
                    else
                      52331070912120
              else
                if i<9 then
                  if i<7 then
                    -1945515837545280
                  else
                    if i<8 then
                      106238746734120
                    else
                      217219652690040
                else
                  if i<10 then
                    -31111086726720
                  else
                    if i<11 then
                      51240059030160
                    else
                      -147681503129160
            else
              if i<18 then
                if i<15 then
                  if i<13 then
                    44551858871520
                  else
                    if i<14 then
                      52331070912120
                    else
                      -37667836926720
                else
                  if i<16 then
                    106238746734120
                  else
                    if i<17 then
                      52846191117720
                    else
                      -50151694352760
              else
                if i<21 then
                  if i<19 then
                    -39095342165880
                  else
                    if i<20 then
                      -50151694352760
                    else
                      51240059030160
                else
                  if i<22 then
                    52846191117720
                  else
                    if i<23 then
                      -31111086726720
                    else
                      -61872788937960
          else
            if i<36 then
              if i<30 then
                if i<27 then
                  if i<25 then
                    3657163137067440
                  else
                    if i<26 then
                      -1042147229203080
                    else
                      2002893606473760
                else
                  if i<28 then
                    -2781269317106280
                  else
                    if i<29 then
                      -1845264468247200
                    else
                      -2781269317106280
              else
                if i<33 then
                  if i<31 then
                    -1955143352602440
                  else
                    if i<32 then
                      6525858575756520
                    else
                      -171205292217960
                else
                  if i<34 then
                    -834706911958920
                  else
                    if i<35 then
                      2062794438825120
                    else
                      408020304772080
            else
              if i<42 then
                if i<39 then
                  if i<37 then
                    -643526603319600
                  else
                    if i<38 then
                      2002893606473760
                    else
                      151654814110800
                else
                  if i<40 then
                    -1955143352602440
                  else
                    if i<41 then
                      -411343346133720
                    else
                      -171205292217960
              else
                if i<45 then
                  if i<43 then
                    -60752816003880
                  else
                    if i<44 then
                      194568215521680
                    else
                      34039651365720
                else
                  if i<47 then
                    if i<46 then
                      -1845264468247200
                    else
                      -60752816003880
                  else
                    if i<48 then
                      2062794438825120
                    else
                      34039651365720
        else
          if i<74 then
            if i<61 then
              if i<55 then
                if i<52 then
                  if i<50 then
                    -643526603319600
                  else
                    if i<51 then
                      194568215521680
                    else
                      408020304772080
                else
                  if i<53 then
                    90029796816960
                  else
                    if i<54 then
                      -53452802042640
                    else
                      -530119064475000
              else
                if i<58 then
                  if i<56 then
                    90029796816960
                  else
                    if i<57 then
                      519967393905960
                    else
                      -202967482077360
                else
                  if i<59 then
                    11748613213176840
                  else
                    if i<60 then
                      -5915841042351240
                    else
                      -5679718938653760
            else
              if i<67 then
                if i<64 then
                  if i<62 then
                    8091070769822040
                  else
                    if i<63 then
                      -5679718938653760
                    else
                      9396104705147160
                else
                  if i<65 then
                    -1133026975080
                  else
                    if i<66 then
                      -2221794609554520
                    else
                      -168485271874920
              else
                if i<70 then
                  if i<68 then
                    -11260530664503120
                  else
                    if i<69 then
                      206316768457800
                    else
                      2848657779087120
                else
                  if i<72 then
                    if i<71 then
                      -5915841042351240
                    else
                      -2401109592041160
                  else
                    if i<73 then
                      9396104705147160
                    else
                      3051920983391280
          else
            if i<86 then
              if i<80 then
                if i<77 then
                  if i<75 then
                    -2221794609554520
                  else
                    if i<76 then
                      2083017302566200
                    else
                      -2127606207887160
                else
                  if i<78 then
                    -287897087237760
                  else
                    if i<79 then
                      8091070769822040
                    else
                      2083017302566200
              else
                if i<83 then
                  if i<81 then
                    -11260530664503120
                  else
                    if i<82 then
                      -287897087237760
                    else
                      2848657779087120
                else
                  if i<84 then
                    -2127606207887160
                  else
                    if i<85 then
                      206316768457800
                    else
                      -1401073392078360
            else
              if i<92 then
                if i<89 then
                  if i<87 then
                    -891210816175680
                  else
                    if i<88 then
                      573787749815280
                    else
                      3295234773590760
                else
                  if i<90 then
                    -891210816175680
                  else
                    if i<91 then
                      -2004700561423560
                    else
                      1330324083368280
              else
                if i<95 then
                  if i<93 then
                    -22908944909410560
                  else
                    if i<94 then
                      2770685962284240
                    else
                      24673153674209040
                else
                  if i<97 then
                    if i<96 then
                      -9426639954251520
                    else
                      24673153674209040
                  else
                    if i<98 then
                      -17745920536584240
                    else
                      -25603167322212480
      else
        if i<149 then
          if i<124 then
            if i<111 then
              if i<105 then
                if i<102 then
                  if i<100 then
                    10725109984428840
                  else
                    if i<101 then
                      4466954376284400
                    else
                      22149765429311520
                else
                  if i<103 then
                    -5981982880353480
                  else
                    if i<104 then
                      -5657844832599960
                    else
                      2770685962284240
              else
                if i<108 then
                  if i<106 then
                    8450996670436320
                  else
                    if i<107 then
                      -17745920536584240
                    else
                      -5164329794223600
                else
                  if i<109 then
                    10725109984428840
                  else
                    if i<110 then
                      -9890402391749880
                    else
                      2928189312168120
            else
              if i<117 then
                if i<114 then
                  if i<112 then
                    2304824766524280
                  else
                    if i<113 then
                      -9426639954251520
                    else
                      -9890402391749880
                else
                  if i<115 then
                    22149765429311520
                  else
                    if i<116 then
                      2304824766524280
                    else
                      -5657844832599960
              else
                if i<120 then
                  if i<118 then
                    2928189312168120
                  else
                    if i<119 then
                      -5981982880353480
                    else
                      8779722542070480
                else
                  if i<122 then
                    if i<121 then
                      2837128110977160
                    else
                      -2763124834349880
                  else
                    if i<123 then
                      -5570314764454440
                    else
                      2837128110977160
          else
            if i<136 then
              if i<130 then
                if i<127 then
                  if i<125 then
                    4699787620568040
                  else
                    if i<126 then
                      -4873704607731960
                    else
                      11856425302842120
                else
                  if i<128 then
                    9894467842819560
                  else
                    if i<129 then
                      -26282037251990520
                    else
                      -4411822757181840
              else
                if i<133 then
                  if i<131 then
                    -26282037251990520
                  else
                    if i<132 then
                      17385335287079760
                    else
                      33189932838862800
                else
                  if i<134 then
                    -22311865738202040
                  else
                    if i<135 then
                      -7060920522135480
                    else
                      -19197100539817200
            else
              if i<142 then
                if i<139 then
                  if i<137 then
                    16664895549502200
                  else
                    if i<138 then
                      6287323137535440
                    else
                      9894467842819560
                else
                  if i<140 then
                    -10177338798867240
                  else
                    if i<141 then
                      17385335287079760
                    else
                      1062770452183440
              else
                if i<145 then
                  if i<143 then
                    -22311865738202040
                  else
                    if i<144 then
                      18728630987746680
                    else
                      3718637833430520
                else
                  if i<147 then
                    if i<146 then
                      -8185669096124520
                    else
                      -4411822757181840
                  else
                    if i<148 then
                      18728630987746680
                    else
                      -19197100539817200
        else
          if i<174 then
            if i<161 then
              if i<155 then
                if i<152 then
                  if i<150 then
                    -8185669096124520
                  else
                    if i<151 then
                      6287323137535440
                    else
                      3718637833430520
                else
                  if i<153 then
                    16664895549502200
                  else
                    if i<154 then
                      -19623485827665720
                    else
                      -4150536296666760
              else
                if i<158 then
                  if i<156 then
                    6231877280909280
                  else
                    if i<157 then
                      -383346517554000
                    else
                      -4150536296666760
                else
                  if i<159 then
                    -7708902364603440
                  else
                    if i<160 then
                      10950273162869040
                    else
                      8677773685821240
            else
              if i<167 then
                if i<164 then
                  if i<162 then
                    -13952767250101680
                  else
                    if i<163 then
                      8818687081844640
                    else
                      15179374300970880
                else
                  if i<165 then
                    8818687081844640
                  else
                    if i<166 then
                      -15119051782194360
                    else
                      -10690893411438240
              else
                if i<170 then
                  if i<168 then
                    27647470707456600
                  else
                    if i<169 then
                      4480323901293240
                    else
                      13522774414149000
                else
                  if i<172 then
                    if i<171 then
                      -25155350091111240
                    else
                      -5248220677179480
                  else
                    if i<173 then
                      -13952767250101680
                    else
                      -189622648215000
          else
            if i<186 then
              if i<180 then
                if i<177 then
                  if i<175 then
                    -15119051782194360
                  else
                    if i<176 then
                      7409215464651000
                    else
                      27647470707456600
                else
                  if i<178 then
                    -16864402370896080
                  else
                    if i<179 then
                      -15282797375565720
                    else
                      15966030706746120
              else
                if i<183 then
                  if i<181 then
                    15179374300970880
                  else
                    if i<182 then
                      -16864402370896080
                    else
                      13522774414149000
                else
                  if i<184 then
                    15966030706746120
                  else
                    if i<185 then
                      -5248220677179480
                    else
                      -15282797375565720
            else
              if i<192 then
                if i<189 then
                  if i<187 then
                    -25155350091111240
                  else
                    if i<188 then
                      19764242334476640
                    else
                      3605641058859840
                else
                  if i<190 then
                    -8292691953786240
                  else
                    if i<191 then
                      13222830177877320
                    else
                      3605641058859840
              else
                if i<195 then
                  if i<193 then
                    9250437372256080
                  else
                    if i<194 then
                      -17139431686497120
                    else
                      -13356754775123760
                else
                  if i<197 then
                    if i<196 then
                      7323198786703800
                    else
                      -1545077316542760
                  else
                    if i<198 then
                      -8734355718968880
                    else
                      -1545077316542760
    else
      if i<298 then
        if i<248 then
          if i<223 then
            if i<211 then
              if i<205 then
                if i<202 then
                  if i<200 then
                    14963671231989480
                  else
                    if i<201 then
                      -52108444468080
                    else
                      -22918093483685400
                else
                  if i<203 then
                    206242255739520
                  else
                    if i<204 then
                      -18672252091693200
                    else
                      25469941516339320
              else
                if i<208 then
                  if i<206 then
                    3301884078653160
                  else
                    if i<207 then
                      7323198786703800
                    else
                      9969095327831640
                else
                  if i<209 then
                    14963671231989480
                  else
                    if i<210 then
                      -13427476993770840
                    else
                      -22918093483685400
            else
              if i<217 then
                if i<214 then
                  if i<212 then
                    8107447432724640
                  else
                    if i<213 then
                      21388150397053440
                    else
                      -18520564369867560
                else
                  if i<215 then
                    -8734355718968880
                  else
                    if i<216 then
                      8107447432724640
                    else
                      -18672252091693200
              else
                if i<220 then
                  if i<218 then
                    -18520564369867560
                  else
                    if i<219 then
                      3301884078653160
                    else
                      21388150397053440
                else
                  if i<221 then
                    25469941516339320
                  else
                    if i<222 then
                      -11337838787915640
                    else
                      -1285558741467000
          else
            if i<235 then
              if i<229 then
                if i<226 then
                  if i<224 then
                    7600003948817280
                  else
                    if i<225 then
                      -21476473860441600
                    else
                      -1285558741467000
                else
                  if i<227 then
                    -7202823748160040
                  else
                    if i<228 then
                      17792251687730520
                    else
                      8993614866916680
              else
                if i<232 then
                  if i<230 then
                    -4465583381259000
                  else
                    if i<231 then
                      3647886305263200
                    else
                      1085745254794200
                else
                  if i<233 then
                    3647886305263200
                  else
                    if i<234 then
                      -9378246684807000
                    else
                      -7254614995467840
            else
              if i<241 then
                if i<238 then
                  if i<236 then
                    13981703912696520
                  else
                    if i<237 then
                      -2434294131469200
                    else
                      18815484254767200
                else
                  if i<239 then
                    -18112993254195840
                  else
                    if i<240 then
                      -893225405512440
                    else
                      -4465583381259000
              else
                if i<244 then
                  if i<242 then
                    -8549677710133560
                  else
                    if i<243 then
                      -9378246684807000
                    else
                      13348191484227600
                else
                  if i<246 then
                    if i<245 then
                      13981703912696520
                    else
                      -2798870044010040
                  else
                    if i<247 then
                      -18037563377553720
                    else
                      12656890989943200
        else
          if i<273 then
            if i<260 then
              if i<254 then
                if i<251 then
                  if i<249 then
                    1085745254794200
                  else
                    if i<250 then
                      -2798870044010040
                    else
                      18815484254767200
                else
                  if i<252 then
                    12656890989943200
                  else
                    if i<253 then
                      -893225405512440
                    else
                      -18037563377553720
              else
                if i<257 then
                  if i<255 then
                    -18112993254195840
                  else
                    if i<256 then
                      7480274981339160
                    else
                      -2157229509435000
                else
                  if i<258 then
                    -4040890979645520
                  else
                    if i<259 then
                      20499315557600880
                    else
                      -2157229509435000
            else
              if i<266 then
                if i<263 then
                  if i<261 then
                    1835556660297360
                  else
                    if i<262 then
                      -11086244507978640
                    else
                      -4124797460784000
                else
                  if i<264 then
                    3297106188295920
                  else
                    if i<265 then
                      -2406847157114400
                    else
                      -552334576313520
              else
                if i<269 then
                  if i<267 then
                    -2406847157114400
                  else
                    if i<268 then
                      2483273989155960
                    else
                      7436997228220560
                else
                  if i<271 then
                    if i<270 then
                      -6602215502282400
                    else
                      1913080347458280
                  else
                    if i<272 then
                      -8082318747943440
                    else
                      8732728587262680
          else
            if i<285 then
              if i<279 then
                if i<276 then
                  if i<274 then
                    -568252707422400
                  else
                    if i<275 then
                      3297106188295920
                    else
                      3933560742831720
                else
                  if i<277 then
                    2483273989155960
                  else
                    if i<278 then
                      -8209027959252120
                    else
                      -6602215502282400
              else
                if i<282 then
                  if i<280 then
                    305762010634080
                  else
                    if i<281 then
                      10388273365229760
                    else
                      -4641173390173320
                else
                  if i<283 then
                    -552334576313520
                  else
                    if i<284 then
                      305762010634080
                    else
                      -8082318747943440
            else
              if i<291 then
                if i<288 then
                  if i<286 then
                    -4641173390173320
                  else
                    if i<287 then
                      -568252707422400
                    else
                      10388273365229760
                else
                  if i<289 then
                    8732728587262680
                  else
                    if i<290 then
                      -5959015131069000
                    else
                      3649160994078600
              else
                if i<294 then
                  if i<292 then
                    277164697970160
                  else
                    if i<293 then
                      -14522744408772600
                    else
                      3649160994078600
                else
                  if i<296 then
                    if i<295 then
                      2123500181002200
                    else
                      3797938757733120
                  else
                    if i<297 then
                      787594703575680
                    else
                      -1100610153082440
      else
        if i<348 then
          if i<323 then
            if i<310 then
              if i<304 then
                if i<301 then
                  if i<299 then
                    513252935755560
                  else
                    if i<300 then
                      683477632197360
                    else
                      513252935755560
                else
                  if i<302 then
                    -183528601336080
                  else
                    if i<303 then
                      -2629916830621080
                    else
                      2176045190799480
              else
                if i<307 then
                  if i<305 then
                    -668507391311760
                  else
                    if i<306 then
                      1233331159100040
                    else
                      -2722315858221960
                else
                  if i<308 then
                    459578825465760
                  else
                    if i<309 then
                      -1100610153082440
                    else
                      -1172059804155240
            else
              if i<316 then
                if i<313 then
                  if i<311 then
                    -183528601336080
                  else
                    if i<312 then
                      2700145425978000
                    else
                      2176045190799480
                else
                  if i<314 then
                    898236216717840
                  else
                    if i<315 then
                      -3897690157441080
                    else
                      503500472715240
              else
                if i<319 then
                  if i<317 then
                    683477632197360
                  else
                    if i<318 then
                      898236216717840
                    else
                      1233331159100040
                else
                  if i<321 then
                    if i<320 then
                      503500472715240
                    else
                      459578825465760
                  else
                    if i<322 then
                      -3897690157441080
                    else
                      -2722315858221960
          else
            if i<335 then
              if i<329 then
                if i<326 then
                  if i<324 then
                    1819950963110280
                  else
                    if i<325 then
                      -1837301609903760
                    else
                      934560578952000
                else
                  if i<327 then
                    7019286016382640
                  else
                    if i<328 then
                      -1837301609903760
                    else
                      -1985582206848240
              else
                if i<332 then
                  if i<330 then
                    -987136139709720
                  else
                    if i<331 then
                      -52236302718600
                    else
                      151098041334240
                else
                  if i<333 then
                    -10546444228320
                  else
                    if i<334 then
                      -146177255264040
                    else
                      -10546444228320
            else
              if i<341 then
                if i<338 then
                  if i<336 then
                    -44630071766280
                  else
                    if i<337 then
                      394043463613800
                    else
                      -407553362175960
                else
                  if i<339 then
                    104397742809360
                  else
                    if i<340 then
                      25758060728400
                    else
                      499717877939280
              else
                if i<344 then
                  if i<342 then
                    -116242918351560
                  else
                    if i<343 then
                      151098041334240
                    else
                      210273440897520
                else
                  if i<346 then
                    if i<345 then
                      -44630071766280
                    else
                      -378457590190680
                  else
                    if i<347 then
                      -407553362175960
                    else
                      -591864747594120
        else
          if i<373 then
            if i<360 then
              if i<354 then
                if i<351 then
                  if i<349 then
                    805522909070880
                  else
                    if i<350 then
                      233920233466920
                    else
                      -146177255264040
                else
                  if i<352 then
                    -591864747594120
                  else
                    if i<353 then
                      25758060728400
                    else
                      233920233466920
              else
                if i<357 then
                  if i<355 then
                    -116242918351560
                  else
                    if i<356 then
                      805522909070880
                    else
                      499717877939280
                else
                  if i<358 then
                    241283011329360
                  else
                    if i<359 then
                      109695412827000
                    else
                      -382841288870040
            else
              if i<366 then
                if i<363 then
                  if i<361 then
                    -1819232497882800
                  else
                    if i<362 then
                      109695412827000
                    else
                      596332538441640
                else
                  if i<364 then
                    463184277355800
                  else
                    if i<365 then
                      -6347779598160
                    else
                      -11910765026160
              else
                if i<369 then
                  if i<367 then
                    33378961936320
                  else
                    if i<368 then
                      -13710997099800
                    else
                      -16655367488760
                else
                  if i<371 then
                    if i<370 then
                      -36140903318520
                    else
                      13850675879040
                  else
                    if i<372 then
                      -22453501510440
                    else
                      -6347779598160
          else
            if i<385 then
              if i<379 then
                if i<376 then
                  if i<374 then
                    11419941012480
                  else
                    if i<375 then
                      33378961936320
                    else
                      104263871591880
                else
                  if i<377 then
                    -71186700344760
                  else
                    if i<378 then
                      -49015658732040
                    else
                      104263871591880
              else
                if i<382 then
                  if i<380 then
                    -16655367488760
                  else
                    if i<381 then
                      -49015658732040
                    else
                      13850675879040
                else
                  if i<383 then
                    -71186700344760
                  else
                    if i<384 then
                      -36140903318520
                    else
                      -230183464951440
            else
              if i<391 then
                if i<388 then
                  if i<386 then
                    121366170525600
                  else
                    if i<387 then
                      51536559634560
                    else
                      203145819556680
                else
                  if i<389 then
                    121366170525600
                  else
                    if i<390 then
                      -70938611583840
                    else
                      -152222789398680
              else
                if i<394 then
                  if i<392 then
                    26722370034360
                  else
                    if i<393 then
                      -16487339909040
                    else
                      -6681963768480
                else
                  if i<396 then
                    if i<395 then
                      -8891877234240
                    else
                      -16487339909040
                  else
                    if i<397 then
                      8743161346920
                    else
                      13079485659240
  else 0

def tabiaAssemblyFastDiag1 (i : Nat) : Int :=
  if i<398 then
    if i<199 then
      if i<99 then
        if i<49 then
          if i<24 then
            if i<12 then
              if i<6 then
                if i<3 then
                  if i<1 then
                    97952748063716581991776
                  else
                    if i<2 then
                      -158704490634414884431532
                    else
                      -52376618475174895651424
                else
                  if i<4 then
                    114019074601242152598800
                  else
                    if i<5 then
                      -158704490634414884431532
                    else
                      2180136130051850676690
              else
                if i<9 then
                  if i<7 then
                    99784180147054338758997
                  else
                    if i<8 then
                      -2184195759944674956480
                    else
                      49634987122489393825200
                else
                  if i<10 then
                    5027916968997937702194
                  else
                    if i<11 then
                      -2000226031247794470120
                    else
                      -52376618475174895651424
            else
              if i<18 then
                if i<15 then
                  if i<13 then
                    99784180147054338758997
                  else
                    if i<14 then
                      7561361831525684582400
                    else
                      49634987122489393825200
                else
                  if i<16 then
                    258443702179422800040
                  else
                    if i<17 then
                      -4771121342201740365840
                    else
                      -97458928592184566447040
              else
                if i<21 then
                  if i<19 then
                    114019074601242152598800
                  else
                    if i<20 then
                      5027916968997937702194
                    else
                      -4771121342201740365840
                else
                  if i<22 then
                    -2000226031247794470120
                  else
                    if i<23 then
                      -97458928592184566447040
                    else
                      2345706592524650955600
          else
            if i<36 then
              if i<30 then
                if i<27 then
                  if i<25 then
                    -7473958989906255046200
                  else
                    if i<26 then
                      -239545380624143678524440
                    else
                      308090330744310122888880
                else
                  if i<28 then
                    176928099459476566481280
                  else
                    if i<29 then
                      -363878848123365055080600
                    else
                      308090330744310122888880
              else
                if i<33 then
                  if i<31 then
                    -509425685719256615989680
                  else
                    if i<32 then
                      -175732379044218308992680
                    else
                      37809743655574780409520
                else
                  if i<34 then
                    -117727425349280605698840
                  else
                    if i<35 then
                      277068474579131136621720
                    else
                      -71411600096475489330480
            else
              if i<42 then
                if i<39 then
                  if i<37 then
                    189725126993996531857920
                  else
                    if i<38 then
                      176928099459476566481280
                    else
                      -175732379044218308992680
                else
                  if i<40 then
                    -2234052958499666183880
                  else
                    if i<41 then
                      -117727425349280605698840
                    else
                      -205487333154770278411800
              else
                if i<45 then
                  if i<43 then
                    -58620637673791600286880
                  else
                    if i<44 then
                      51959694524949420529320
                    else
                      371600993649896099008920
                else
                  if i<47 then
                    if i<46 then
                      -363878848123365055080600
                    else
                      277068474579131136621720
                  else
                    if i<48 then
                      -58620637673791600286880
                    else
                      -71411600096475489330480
        else
          if i<74 then
            if i<61 then
              if i<55 then
                if i<52 then
                  if i<50 then
                    51959694524949420529320
                  else
                    if i<51 then
                      189725126993996531857920
                    else
                      371600993649896099008920
                else
                  if i<53 then
                    -302422249902948935760
                  else
                    if i<54 then
                      -65609078155338073716360
                    else
                      -65609078155338073716360
              else
                if i<58 then
                  if i<56 then
                    -191635926568806243724200
                  else
                    if i<57 then
                      -107280775889056158348960
                    else
                      82129887336115038420000
                else
                  if i<59 then
                    806176435423942650707640
                  else
                    if i<60 then
                      1561585229370053281353960
                    else
                      -458447540327307762351120
            else
              if i<67 then
                if i<64 then
                  if i<62 then
                    -1057119337582017091101720
                  else
                    if i<63 then
                      1561585229370053281353960
                    else
                      -1841652218966924431267200
                else
                  if i<65 then
                    -972367293188712212751960
                  else
                    if i<66 then
                      -77386898976846899960520
                    else
                      -392695369341922865738520
              else
                if i<70 then
                  if i<68 then
                    1357501971415635689684040
                  else
                    if i<69 then
                      212979737905158593088720
                    else
                      41473489987533171007440
                else
                  if i<72 then
                    if i<71 then
                      -458447540327307762351120
                    else
                      -972367293188712212751960
                  else
                    if i<73 then
                      91820946117226297771800
                    else
                      -392695369341922865738520
          else
            if i<86 then
              if i<80 then
                if i<77 then
                  if i<75 then
                    359291017345262493090600
                  else
                    if i<76 then
                      167363442533047900459320
                    else
                      -122008804750853069049000
                else
                  if i<78 then
                    685265248764292286890800
                  else
                    if i<79 then
                      -1057119337582017091101720
                    else
                      1357501971415635689684040
              else
                if i<83 then
                  if i<81 then
                    167363442533047900459320
                  else
                    if i<82 then
                      212979737905158593088720
                    else
                      -122008804750853069049000
                else
                  if i<84 then
                    41473489987533171007440
                  else
                    if i<85 then
                      685265248764292286890800
                    else
                      -340404377059003644747360
            else
              if i<92 then
                if i<89 then
                  if i<87 then
                    56744941645976224160520
                  else
                    if i<88 then
                      1598427910524788343000
                    else
                      1598427910524788343000
                else
                  if i<90 then
                    -969929176160242027449720
                  else
                    if i<91 then
                      311590216472970232717920
                    else
                      -304417472262189492646440
              else
                if i<95 then
                  if i<93 then
                    -1453202545881537851400
                  else
                    if i<94 then
                      -1474306116092423069536080
                    else
                      -750660774760320019956360
                else
                  if i<97 then
                    if i<96 then
                      994090020139233003266280
                    else
                      -1474306116092423069536080
                  else
                    if i<98 then
                      6764178961892518201755720
                    else
                      -1953781196099976890566920
      else
        if i<149 then
          if i<124 then
            if i<111 then
              if i<105 then
                if i<102 then
                  if i<100 then
                    1251910271846727961387920
                  else
                    if i<101 then
                      2224859596725280609294200
                    else
                      -3677232036619016206531200
                else
                  if i<103 then
                    -1551365078436852546427560
                  else
                    if i<104 then
                      -769949899874820475050240
                    else
                      -750660774760320019956360
              else
                if i<108 then
                  if i<106 then
                    -1953781196099976890566920
                  else
                    if i<107 then
                      142038723143964845278080
                    else
                      2224859596725280609294200
                else
                  if i<109 then
                    712233137955218586066360
                  else
                    if i<110 then
                      1428735126520397205389880
                    else
                      1026343239132933572530680
            else
              if i<117 then
                if i<114 then
                  if i<112 then
                    -1786905042549682070695680
                  else
                    if i<113 then
                      994090020139233003266280
                    else
                      -3677232036619016206531200
                else
                  if i<115 then
                    1428735126520397205389880
                  else
                    if i<116 then
                      -1551365078436852546427560
                    else
                      1026343239132933572530680
              else
                if i<120 then
                  if i<118 then
                    -769949899874820475050240
                  else
                    if i<119 then
                      -1786905042549682070695680
                    else
                      -1232596670557345503490080
                else
                  if i<122 then
                    if i<121 then
                      -160948495456601581408680
                    else
                      -28512689045880511672200
                  else
                    if i<123 then
                      -28512689045880511672200
                    else
                      5340783517954305771430080
          else
            if i<136 then
              if i<130 then
                if i<127 then
                  if i<125 then
                    -1811284224218718239750760
                  else
                    if i<126 then
                      1724399795182253228479440
                    else
                      2740145233469944395415320
                else
                  if i<128 then
                    7258843570196353162187160
                  else
                    if i<129 then
                      -10586164532030687559960
                    else
                      -8235090404839292488013520
              else
                if i<133 then
                  if i<131 then
                    7258843570196353162187160
                  else
                    if i<132 then
                      -12545179925679535044750840
                    else
                      1469511080070371011674000
                else
                  if i<134 then
                    -1596079725328456440672600
                  else
                    if i<135 then
                      -5647337175284920903788000
                    else
                      3260550965697330133668840
            else
              if i<142 then
                if i<139 then
                  if i<137 then
                    1873314502908672796572600
                  else
                    if i<138 then
                      4098138699197592504655200
                    else
                      -10586164532030687559960
                else
                  if i<140 then
                    1469511080070371011674000
                  else
                    if i<141 then
                      382952299104047999846520
                    else
                      -5647337175284920903788000
              else
                if i<145 then
                  if i<143 then
                    -2556804506834773056541680
                  else
                    if i<144 then
                      305055141140011031569800
                    else
                      -2134944572326777373001840
                else
                  if i<147 then
                    if i<146 then
                      6230596477311890064501120
                    else
                      -8235090404839292488013520
                  else
                    if i<148 then
                      3260550965697330133668840
                    else
                      305055141140011031569800
        else
          if i<174 then
            if i<161 then
              if i<155 then
                if i<152 then
                  if i<150 then
                    1873314502908672796572600
                  else
                    if i<151 then
                      -2134944572326777373001840
                    else
                      4098138699197592504655200
                else
                  if i<153 then
                    6230596477311890064501120
                  else
                    if i<154 then
                      4010090733277325339282640
                    else
                      1586347925421271296964680
              else
                if i<158 then
                  if i<156 then
                    -1066874389900597662864480
                  else
                    if i<157 then
                      -1066874389900597662864480
                    else
                      -8947594133013071790334080
                else
                  if i<159 then
                    4632560298729027244059480
                  else
                    if i<160 then
                      -3169282068762806353757400
                    else
                      4485901192275813378148080
            else
              if i<167 then
                if i<164 then
                  if i<162 then
                    -5177053649466188537687640
                  else
                    if i<163 then
                      -6870182886614282204609640
                    else
                      8700541571056499610165720
                else
                  if i<165 then
                    -5177053649466188537687640
                  else
                    if i<166 then
                      22689799466549161487420880
                    else
                      -8450568941666399295667920
              else
                if i<170 then
                  if i<168 then
                    4366131344890628188435560
                  else
                    if i<169 then
                      9620328118802330795425560
                    else
                      -9636115381037745222462840
                else
                  if i<172 then
                    if i<171 then
                      -4136866782309038313015480
                    else
                      -6365527307261791225076520
                  else
                    if i<173 then
                      -6870182886614282204609640
                    else
                      -8450568941666399295667920
          else
            if i<186 then
              if i<180 then
                if i<177 then
                  if i<175 then
                    6715514020646942306555760
                  else
                    if i<176 then
                      9620328118802330795425560
                    else
                      3980879305452294239914920
                else
                  if i<178 then
                    4253069879894116942380720
                  else
                    if i<179 then
                      1454172344048929042858320
                    else
                      -10186483130812719533963160
              else
                if i<183 then
                  if i<181 then
                    8700541571056499610165720
                  else
                    if i<182 then
                      -9636115381037745222462840
                    else
                      4253069879894116942380720
                else
                  if i<184 then
                    -4136866782309038313015480
                  else
                    if i<185 then
                      1454172344048929042858320
                    else
                      -6365527307261791225076520
            else
              if i<192 then
                if i<189 then
                  if i<187 then
                    -10186483130812719533963160
                  else
                    if i<188 then
                      -4929036182887587285354840
                    else
                      -2410402182830839924927200
                else
                  if i<190 then
                    2202843147529821214738320
                  else
                    if i<191 then
                      2202843147529821214738320
                    else
                      18984695734379901536730720
              else
                if i<195 then
                  if i<193 then
                    -8699134987985806585821600
                  else
                    if i<194 then
                      5629236245767790349613920
                    else
                      -2072485447506908250256440
                else
                  if i<197 then
                    if i<196 then
                      10146231588881559257966880
                    else
                      -642897991743440755762440
                  else
                    if i<198 then
                      -12991077366246308086758000
                    else
                      10146231588881559257966880
    else
      if i<298 then
        if i<248 then
          if i<223 then
            if i<211 then
              if i<205 then
                if i<202 then
                  if i<200 then
                    -15012731159126320668408360
                  else
                    if i<201 then
                      5775649879627318711620600
                    else
                      -3122070689709580437508680
                else
                  if i<203 then
                    -10281321494809174354545000
                  else
                    if i<204 then
                      841588718394690230884920
                    else
                      2247764214598167487622400
              else
                if i<208 then
                  if i<206 then
                    9936759004761921745893480
                  else
                    if i<207 then
                      -642897991743440755762440
                    else
                      5775649879627318711620600
                else
                  if i<209 then
                    -5486262402582689972484240
                  else
                    if i<210 then
                      -10281321494809174354545000
                    else
                      3578159308850383026009240
            else
              if i<217 then
                if i<214 then
                  if i<212 then
                    1618016705326497461665680
                  else
                    if i<213 then
                      693583699902455276034120
                    else
                      6859191835587995823759840
                else
                  if i<215 then
                    -12991077366246308086758000
                  else
                    if i<216 then
                      841588718394690230884920
                    else
                      1618016705326497461665680
              else
                if i<220 then
                  if i<218 then
                    2247764214598167487622400
                  else
                    if i<219 then
                      693583699902455276034120
                    else
                      9936759004761921745893480
                else
                  if i<221 then
                    6859191835587995823759840
                  else
                    if i<222 then
                      14146025192097312505871880
                    else
                      6231047850224209621528920
          else
            if i<235 then
              if i<229 then
                if i<226 then
                  if i<224 then
                    -7972711479967003423814160
                  else
                    if i<225 then
                      -7972711479967003423814160
                    else
                      -16803757475642017037397240
                else
                  if i<227 then
                    11531111494435121015186760
                  else
                    if i<228 then
                      -7143911093325904516578960
                    else
                      4071361593104952294788640
              else
                if i<232 then
                  if i<230 then
                    -4001681284039725853366800
                  else
                    if i<231 then
                      1227110797116642468270240
                    else
                      2099553360656418206860320
                else
                  if i<233 then
                    -4001681284039725853366800
                  else
                    if i<234 then
                      9982721730801625671705840
                    else
                      -8087410581580303600667040
            else
              if i<241 then
                if i<238 then
                  if i<236 then
                    3529325524147963292352600
                  else
                    if i<237 then
                      5094098520722817114108600
                    else
                      -252180423027217569404520
                else
                  if i<239 then
                    -2990367446647336739343360
                  else
                    if i<240 then
                      -6902862463780868174269680
                    else
                      1227110797116642468270240
              else
                if i<244 then
                  if i<242 then
                    -8087410581580303600667040
                  else
                    if i<243 then
                      6102703967067419392240560
                    else
                      5094098520722817114108600
                else
                  if i<246 then
                    if i<245 then
                      -5532717676831314258088800
                    else
                      256852075871530618839360
                  else
                    if i<247 then
                      -260221068086971488817320
                    else
                      1421707764567014404880400
        else
          if i<273 then
            if i<260 then
              if i<254 then
                if i<251 then
                  if i<249 then
                    2099553360656418206860320
                  else
                    if i<250 then
                      -252180423027217569404520
                    else
                      256852075871530618839360
                else
                  if i<252 then
                    -2990367446647336739343360
                  else
                    if i<253 then
                      -260221068086971488817320
                    else
                      -6902862463780868174269680
              else
                if i<257 then
                  if i<255 then
                    1421707764567014404880400
                  else
                    if i<256 then
                      -7681637910581733706367760
                    else
                      -5574075328070591113371600
                else
                  if i<258 then
                    9206904433228170178550040
                  else
                    if i<259 then
                      9206904433228170178550040
                    else
                      5370387169217988140463240
            else
              if i<266 then
                if i<263 then
                  if i<261 then
                    -10963453654398825749889720
                  else
                    if i<262 then
                      7859825141077010805663960
                    else
                      4575703676596227636420960
                else
                  if i<264 then
                    5442758184500379600137280
                  else
                    if i<265 then
                      -9857508623556495177996720
                    else
                      -2139672498378161688821880
              else
                if i<269 then
                  if i<267 then
                    5442758184500379600137280
                  else
                    if i<268 then
                      -2340520105760764471744200
                    else
                      493128321992840481587640
                else
                  if i<271 then
                    if i<270 then
                      -488938077066714360125040
                    else
                      -93468184872319035618840
                  else
                    if i<272 then
                      -4670032691583469585294920
                    else
                      328107432809664817709400
          else
            if i<285 then
              if i<279 then
                if i<276 then
                  if i<274 then
                    4090281828957459448152840
                  else
                    if i<275 then
                      -9857508623556495177996720
                    else
                      493128321992840481587640
                else
                  if i<277 then
                    2246931607377795286548600
                  else
                    if i<278 then
                      -93468184872319035618840
                    else
                      6957292587397115994150120
              else
                if i<282 then
                  if i<280 then
                    5549930838350975457501120
                  else
                    if i<281 then
                      -1750212837839402968351320
                    else
                      -4317322768328134449284400
                else
                  if i<283 then
                    -2139672498378161688821880
                  else
                    if i<284 then
                      -4670032691583469585294920
                    else
                      5549930838350975457501120
            else
              if i<291 then
                if i<288 then
                  if i<286 then
                    328107432809664817709400
                  else
                    if i<287 then
                      -1750212837839402968351320
                    else
                      4090281828957459448152840
                else
                  if i<289 then
                    -4317322768328134449284400
                  else
                    if i<290 then
                      5117364358215727686148080
                    else
                      5151882476490367136599080
              else
                if i<294 then
                  if i<292 then
                    -7204966675173919551659760
                  else
                    if i<293 then
                      -7204966675173919551659760
                    else
                      5422208862686214070311840
                else
                  if i<296 then
                    if i<295 then
                      6536066588322813921539160
                    else
                      -5297313687143221212028560
                  else
                    if i<297 then
                      -2486270262789475450568280
                    else
                      -239919106708733942730240
      else
        if i<348 then
          if i<323 then
            if i<310 then
              if i<304 then
                if i<301 then
                  if i<299 then
                    2485822339104024365565120
                  else
                    if i<300 then
                      -1317877832446954076418120
                    else
                      -239919106708733942730240
                else
                  if i<302 then
                    2471412050655891104001240
                  else
                    if i<303 then
                      -2380618768374587358137520
                    else
                      1251426393169371516497400
              else
                if i<307 then
                  if i<305 then
                    -1388048448568443511449600
                  else
                    if i<306 then
                      -828457597393998640188120
                    else
                      -1443036341315169609568560
                else
                  if i<308 then
                    476070794766945644666400
                  else
                    if i<309 then
                      2485822339104024365565120
                    else
                      -2380618768374587358137520
            else
              if i<316 then
                if i<313 then
                  if i<311 then
                    4654027379797588288215720
                  else
                    if i<312 then
                      -1388048448568443511449600
                    else
                      -4532415416261560558490760
                else
                  if i<314 then
                    -647354072434226842765080
                  else
                    if i<315 then
                      2287276076284124227061760
                    else
                      1962122853486859408865520
              else
                if i<319 then
                  if i<317 then
                    -1317877832446954076418120
                  else
                    if i<318 then
                      -828457597393998640188120
                    else
                      -647354072434226842765080
                else
                  if i<321 then
                    if i<320 then
                      -1443036341315169609568560
                    else
                      2287276076284124227061760
                  else
                    if i<322 then
                      476070794766945644666400
                    else
                      1962122853486859408865520
          else
            if i<335 then
              if i<329 then
                if i<326 then
                  if i<324 then
                    2729553561700507285543800
                  else
                    if i<325 then
                      -697734432293463462938040
                    else
                      397801632012867452850480
                else
                  if i<327 then
                    397801632012867452850480
                  else
                    if i<328 then
                      -2784465807700409540547840
                    else
                      -1975178156968998014113080
              else
                if i<332 then
                  if i<330 then
                    2307342544956458673824160
                  else
                    if i<331 then
                      442801067917331424220920
                    else
                      -76660626424398888231360
                else
                  if i<333 then
                    -678052758489562594298160
                  else
                    if i<334 then
                      -62535009319559686990080
                    else
                      -76660626424398888231360
            else
              if i<341 then
                if i<338 then
                  if i<336 then
                    -877082696931388589722080
                  else
                    if i<337 then
                      744761432188246127414760
                    else
                      325180190851494853754880
                else
                  if i<339 then
                    -326494985928074889045120
                  else
                    if i<340 then
                      -313749110862486607548240
                    else
                      -417155432544886445930520
              else
                if i<344 then
                  if i<342 then
                    337840579580805599898600
                  else
                    if i<343 then
                      -678052758489562594298160
                    else
                      744761432188246127414760
                else
                  if i<346 then
                    if i<345 then
                      2336369132901438040245840
                    else
                      -326494985928074889045120
                  else
                    if i<347 then
                      -1925970507090526647670920
                    else
                      1754995803075999553829760
        else
          if i<373 then
            if i<360 then
              if i<354 then
                if i<351 then
                  if i<349 then
                    -199938469686794268950520
                  else
                    if i<350 then
                      -1423280288276872683938280
                    else
                      -62535009319559686990080
                else
                  if i<352 then
                    -313749110862486607548240
                  else
                    if i<353 then
                      1754995803075999553829760
                    else
                      -417155432544886445930520
              else
                if i<357 then
                  if i<355 then
                    -199938469686794268950520
                  else
                    if i<356 then
                      337840579580805599898600
                    else
                      -1423280288276872683938280
                else
                  if i<358 then
                    -432126952625907239140440
                  else
                    if i<359 then
                      1150693444071911913493320
                    else
                      -185263028560917611183880
            else
              if i<366 then
                if i<363 then
                  if i<361 then
                    -185263028560917611183880
                  else
                    if i<362 then
                      1307391693382091225989080
                    else
                      158006023435987011885600
                else
                  if i<364 then
                    -633910491667934233913160
                  else
                    if i<365 then
                      -3114863151814995872611320
                    else
                      3048106908534807449289960
              else
                if i<369 then
                  if i<367 then
                    3158226387878243661939960
                  else
                    if i<368 then
                      -3083090182448549055662880
                    else
                      -54739518240512518292880
                else
                  if i<371 then
                    if i<370 then
                      -3182168126901275647775640
                    else
                      3171544900679985370500960
                  else
                    if i<372 then
                      3048106908534807449289960
                    else
                      -51133549796907764963376600
          else
            if i<385 then
              if i<379 then
                if i<376 then
                  if i<374 then
                    -3083090182448549055662880
                  else
                    if i<375 then
                      53157157551283447808906760
                    else
                      242710015199132659258080
                else
                  if i<377 then
                    3103082299644436351962720
                  else
                    if i<378 then
                      -3293623896533834806182240
                    else
                      -54739518240512518292880
              else
                if i<382 then
                  if i<380 then
                    242710015199132659258080
                  else
                    if i<381 then
                      -3182168126901275647775640
                    else
                      3103082299644436351962720
                else
                  if i<383 then
                    3171544900679985370500960
                  else
                    if i<384 then
                      -3293623896533834806182240
                    else
                      390625246683310582583640
            else
              if i<391 then
                if i<388 then
                  if i<386 then
                    861825682725262126391520
                  else
                    if i<387 then
                      -683845258604277409599960
                    else
                      -683845258604277409599960
                else
                  if i<389 then
                    472707869775358702605120
                  else
                    if i<390 then
                      -2610491236373283748004520
                    else
                      2338928175624018498439920
              else
                if i<394 then
                  if i<392 then
                    34261795038383017625520
                  else
                    if i<393 then
                      -170192991293015350940280
                    else
                      -3148552777985188514740800
                else
                  if i<396 then
                    if i<395 then
                      -3148552777985188514740800
                    else
                      3119793502105347370823520
                  else
                    if i<397 then
                      3143181241648049319277560
                    else
                      327553056786723526558800
  else 0

def tabiaAssemblyFastCross1 (i : Nat) : Int :=
  if i<398 then
    if i<199 then
      if i<99 then
        if i<49 then
          if i<24 then
            if i<12 then
              if i<6 then
                if i<3 then
                  if i<1 then
                    407547273179901367913400
                  else
                    if i<2 then
                      123648562135281825762120
                    else
                      -1042184577171703111146000
                else
                  if i<4 then
                    32733163886950021655160
                  else
                    if i<5 then
                      -1042184577171703111146000
                    else
                      -43814977070107193790840
              else
                if i<9 then
                  if i<7 then
                    1628912428616751599280960
                  else
                    if i<8 then
                      -88949990339951545644840
                    else
                      -181870424891046543932280
                else
                  if i<10 then
                    26048225801579164223040
                  else
                    if i<11 then
                      -42901510944570277119120
                    else
                      123648562135281825762120
            else
              if i<18 then
                if i<15 then
                  if i<13 then
                    -37301714657519148476640
                  else
                    if i<14 then
                      -43814977070107193790840
                    else
                      31537963631516925623040
                else
                  if i<16 then
                    -88949990339951545644840
                  else
                    if i<17 then
                      -44246269218410729510040
                    else
                      41990261230910179507320
              else
                if i<21 then
                  if i<19 then
                    32733163886950021655160
                  else
                    if i<20 then
                      41990261230910179507320
                    else
                      -42901510944570277119120
                else
                  if i<22 then
                    -44246269218410729510040
                  else
                    if i<23 then
                      26048225801579164223040
                    else
                      51803924156890048863720
          else
            if i<36 then
              if i<30 then
                if i<27 then
                  if i<25 then
                    -44846543009868964444080
                  else
                    if i<26 then
                      872553459261108840775560
                    else
                      -1676952829589188235404320
                else
                  if i<28 then
                    2328659613319340599257960
                  else
                    if i<29 then
                      1544975460187066598090400
                    else
                      2328659613319340599257960
              else
                if i<33 then
                  if i<31 then
                    1636973210559853024939080
                  else
                    if i<32 then
                      -5463873352404721535921640
                    else
                      143344208747571935823720
                else
                  if i<34 then
                    698870930219579135458440
                  else
                    if i<35 then
                      -1727105703402197109831840
                    else
                      -341621143732152933208560
            else
              if i<42 then
                if i<39 then
                  if i<37 then
                    538802338209401283217200
                  else
                    if i<38 then
                      -1676952829589188235404320
                    else
                      -126975276580803366315600
                else
                  if i<40 then
                    1636973210559853024939080
                  else
                    if i<41 then
                      344403410147219805422040
                    else
                      143344208747571935823720
              else
                if i<45 then
                  if i<43 then
                    50866209954399100421160
                  else
                    if i<44 then
                      -162905168059147689935760
                    else
                      -28500210640979683646040
                else
                  if i<47 then
                    if i<46 then
                      1544975460187066598090400
                    else
                      50866209954399100421160
                  else
                    if i<48 then
                      -1727105703402197109831840
                    else
                      -28500210640979683646040
        else
          if i<74 then
            if i<61 then
              if i<55 then
                if i<52 then
                  if i<50 then
                    538802338209401283217200
                  else
                    if i<51 then
                      -162905168059147689935760
                    else
                      -341621143732152933208560
                else
                  if i<53 then
                    -75378802963650432966720
                  else
                    if i<54 then
                      44754163349040696030480
                    else
                      443850168734447550075000
              else
                if i<58 then
                  if i<56 then
                    -75378802963650432966720
                  else
                    if i<57 then
                      -435350529696815052039720
                    else
                      169937580450647298809520
                else
                  if i<59 then
                    -9836703311601460093679880
                  else
                    if i<60 then
                      4953126987527150372620680
                    else
                      4755430200915919869664320
            else
              if i<67 then
                if i<64 then
                  if i<62 then
                    -6774370829286084200456280
                  else
                    if i<63 then
                      4755430200915919869664320
                    else
                      -7867030141533005110788120
                else
                  if i<65 then
                    948643894872893779560
                  else
                    if i<66 then
                      1860230990410957932407640
                    else
                      141066830760015390670440
              else
                if i<70 then
                  if i<68 then
                    9428048848665452643477840
                  else
                    if i<69 then
                      -172741820902875719094600
                    else
                      -2385081617780870934765840
                else
                  if i<72 then
                    if i<71 then
                      4953126987527150372620680
                    else
                      2010365159443588573746120
                  else
                    if i<73 then
                      -7867030141533005110788120
                    else
                      -2555266796118596102502960
          else
            if i<86 then
              if i<80 then
                if i<77 then
                  if i<75 then
                    1860230990410957932407640
                  else
                    if i<76 then
                      -1744037600565075689273400
                    else
                      1781370332920196866968120
                else
                  if i<78 then
                    241046171156257098952320
                  else
                    if i<79 then
                      -6774370829286084200456280
                    else
                      -1744037600565075689273400
              else
                if i<83 then
                  if i<81 then
                    9428048848665452643477840
                  else
                    if i<82 then
                      241046171156257098952320
                    else
                      -2385081617780870934765840
                else
                  if i<84 then
                    1781370332920196866968120
                  else
                    if i<85 then
                      -172741820902875719094600
                    else
                      1173069793479671433866520
            else
              if i<92 then
                if i<89 then
                  if i<87 then
                    746179674804347237213760
                  else
                    if i<88 then
                      -480412433054992148670960
                    else
                      -2758984930538849766073320
                else
                  if i<90 then
                    746179674804347237213760
                  else
                    if i<91 then
                      1678465729828228964542920
                    else
                      -1113833869489815706191960
              else
                if i<95 then
                  if i<93 then
                    19180859065387492354801920
                  else
                    if i<94 then
                      -2319798540141014053801680
                    else
                      -20657969417406391305515280
                else
                  if i<97 then
                    if i<96 then
                      7892596238614876285136640
                    else
                      -20657969417406391305515280
                  else
                    if i<98 then
                      14858039169580674288901680
                    else
                      21436637347412769433311360
      else
        if i<149 then
          if i<124 then
            if i<111 then
              if i<105 then
                if i<102 then
                  if i<100 then
                    -8979759822444081835043880
                  else
                    if i<101 then
                      -3740024810476157614210800
                    else
                      -18545224614709139263556640
                else
                  if i<103 then
                    5008505237292180612348360
                  else
                    if i<104 then
                      4737115776263960967597720
                    else
                      -2319798540141014053801680
              else
                if i<108 then
                  if i<106 then
                    -7075724208979675679670240
                  else
                    if i<107 then
                      14858039169580674288901680
                    else
                      4323912879527420724745200
                else
                  if i<109 then
                    -8979759822444081835043880
                  else
                    if i<110 then
                      8280888322281399607943160
                    else
                      -2451670591359231785382840
            else
              if i<117 then
                if i<114 then
                  if i<112 then
                    -1929749239518962986083960
                  else
                    if i<113 then
                      7892596238614876285136640
                    else
                      8280888322281399607943160
                else
                  if i<115 then
                    -18545224614709139263556640
                  else
                    if i<116 then
                      -1929749239518962986083960
                    else
                      4737115776263960967597720
              else
                if i<120 then
                  if i<118 then
                    -2451670591359231785382840
                  else
                    if i<119 then
                      5008505237292180612348360
                    else
                      -7350954894630825335217360
                else
                  if i<122 then
                    if i<121 then
                      -2375428229553594193098120
                    else
                      2313467871930067836143160
                  else
                    if i<123 then
                      4663829908768888280503080
                    else
                      -2375428229553594193098120
          else
            if i<136 then
              if i<130 then
                if i<127 then
                  if i<125 then
                    -3934967950022794382978280
                  else
                    if i<126 then
                      4080582566193862130121720
                    else
                      -9926970607000349863800840
                else
                  if i<128 then
                    -8284292182402985944114920
                  else
                    if i<129 then
                      22005031417863966091259640
                    else
                      3693865032265750426964880
              else
                if i<133 then
                  if i<131 then
                    22005031417863966091259640
                  else
                    if i<132 then
                      -14556133740100946619946320
                    else
                      -27788771010156634057179600
                else
                  if i<134 then
                    18680945539072078098116280
                  else
                    if i<135 then
                      5911862023438232423922360
                    else
                      16073061477704778727580400
            else
              if i<142 then
                if i<139 then
                  if i<137 then
                    -13952934722153005804625400
                  else
                    if i<138 then
                      -5264155965126029011120080
                    else
                      -8284292182402985944114920
                else
                  if i<140 then
                    8521130149541891234032680
                  else
                    if i<141 then
                      -14556133740100946619946320
                    else
                      -889820563225283666056080
              else
                if i<145 then
                  if i<143 then
                    18680945539072078098116280
                  else
                    if i<144 then
                      -15680828291487690331760760
                    else
                      -3113485517569560833339640
                else
                  if i<147 then
                    if i<146 then
                      6853574702349834716897640
                    else
                      3693865032265750426964880
                  else
                    if i<148 then
                      -15680828291487690331760760
                    else
                      16073061477704778727580400
        else
          if i<174 then
            if i<161 then
              if i<155 then
                if i<152 then
                  if i<150 then
                    6853574702349834716897640
                  else
                    if i<151 then
                      -5264155965126029011120080
                    else
                      -3113485517569560833339640
                else
                  if i<153 then
                    -13952934722153005804625400
                  else
                    if i<154 then
                      16430058980039231232746040
                    else
                      3475099009009263721405320
              else
                if i<158 then
                  if i<156 then
                    -5217733086817513331028960
                  else
                    if i<157 then
                      320962643870601310578000
                    else
                      3475099009009263721405320
                else
                  if i<159 then
                    6454394577707133973996080
                  else
                    if i<160 then
                      -9168281083875117059135280
                    else
                      -7265596679692220600410680
            else
              if i<167 then
                if i<164 then
                  if i<162 then
                    11682164466964116360995760
                  else
                    if i<163 then
                      -7383578542245816174744480
                    else
                      -12709159689326718998540160
                else
                  if i<165 then
                    -7383578542245816174744480
                  else
                    if i<166 then
                      12658653752204912410478520
                    else
                      8951111481508762465579680
              else
                if i<170 then
                  if i<168 then
                    -23148261137784480524026200
                  else
                    if i<169 then
                      -3751218646594746962314680
                    else
                      -11322146490660604091493000
                else
                  if i<172 then
                    if i<171 then
                      21061695627889207551940680
                    else
                      4394151784427255921430360
                  else
                    if i<173 then
                      11682164466964116360995760
                    else
                      158764417366222923255000
          else
            if i<186 then
              if i<180 then
                if i<177 then
                  if i<175 then
                    12658653752204912410478520
                  else
                    if i<176 then
                      -6203477208336301000107000
                    else
                      -23148261137784480524026200
                else
                  if i<178 then
                    14119974812339241562276560
                  else
                    if i<179 then
                      12795752215772482963046040
                    else
                      -13367799609747540446328840
              else
                if i<183 then
                  if i<181 then
                    -12709159689326718998540160
                  else
                    if i<182 then
                      14119974812339241562276560
                    else
                      -11322146490660604091493000
                else
                  if i<184 then
                    -13367799609747540446328840
                  else
                    if i<185 then
                      4394151784427255921430360
                    else
                      12795752215772482963046040
            else
              if i<192 then
                if i<189 then
                  if i<187 then
                    21061695627889207551940680
                  else
                    if i<188 then
                      -16547909484737397054768480
                    else
                      -3018877266667824292610880
                else
                  if i<190 then
                    6943181201370277599415680
                  else
                    if i<191 then
                      -11071013662581774468807240
                    else
                      -3018877266667824292610880
              else
                if i<195 then
                  if i<193 then
                    -7745067973756917039796560
                  else
                    if i<194 then
                      14350247247942617307135840
                    else
                      11183144048129017098454320
                else
                  if i<197 then
                    if i<196 then
                      -6131458449571887949116600
                    else
                      1293639247504580994337320
                  else
                    if i<198 then
                      7312970838900755294426160
                    else
                      1293639247504580994337320
    else
      if i<298 then
        if i<248 then
          if i<223 then
            if i<211 then
              if i<205 then
                if i<202 then
                  if i<200 then
                    -12528559046980932195600360
                  else
                    if i<201 then
                      43628579727748335880560
                    else
                      19188518846949185001067800
                else
                  if i<203 then
                    -172679434007557789952640
                  else
                    if i<204 then
                      15633624211869876324512400
                    else
                      -21325092035464507191141240
              else
                if i<208 then
                  if i<206 then
                    -2764552161320930490630120
                  else
                    if i<207 then
                      -6131458449571887949116600
                    else
                      -8346775167895391751003480
                else
                  if i<209 then
                    -12528559046980932195600360
                  else
                    if i<210 then
                      11242357290555730997537880
                    else
                      19188518846949185001067800
            else
              if i<217 then
                if i<214 then
                  if i<212 then
                    -6788082436884699374904480
                  else
                    if i<213 then
                      -17907550961313521073646080
                    else
                      15506621382809331705850920
                else
                  if i<215 then
                    7312970838900755294426160
                  else
                    if i<216 then
                      -6788082436884699374904480
                    else
                      15633624211869876324512400
              else
                if i<220 then
                  if i<218 then
                    15506621382809331705850920
                  else
                    if i<219 then
                      -2764552161320930490630120
                    else
                      -17907550961313521073646080
                else
                  if i<221 then
                    -21325092035464507191141240
                  else
                    if i<222 then
                      9492776239020999235791480
                    else
                      1076353412951216018619000
          else
            if i<235 then
              if i<229 then
                if i<226 then
                  if i<224 then
                    -6363217739406725021784960
                  else
                    if i<225 then
                      17981501110921646269171200
                    else
                      1076353412951216018619000
                else
                  if i<227 then
                    6030672636064169535722280
                  else
                    if i<228 then
                      -14896830623486040028439640
                    else
                      -7530039464185041494450760
              else
                if i<232 then
                  if i<230 then
                    3738876924248069366763000
                  else
                    if i<231 then
                      -3054247735305712548002400
                    else
                      -909056562642745386269400
                else
                  if i<233 then
                    -3054247735305712548002400
                  else
                    if i<234 then
                      7852078245114993888999000
                    else
                      6074035637693435799266880
            else
              if i<241 then
                if i<238 then
                  if i<236 then
                    -11706392123420974841501640
                  else
                    if i<237 then
                      2038149414739325231744400
                    else
                      -15753547497050262229730400
                else
                  if i<239 then
                    15165376329414895466762880
                  else
                    if i<240 then
                      747866420060221190809080
                    else
                      3738876924248069366763000
              else
                if i<244 then
                  if i<242 then
                    7158346395306604591012920
                  else
                    if i<243 then
                      7852078245114993888999000
                    else
                      -11175974303888736114973200
                else
                  if i<246 then
                    if i<245 then
                      -11706392123420974841501640
                    else
                      2343396086933658649172280
                  else
                    if i<247 then
                      15102221529448627896362040
                    else
                      -10597172556137579774762400
        else
          if i<273 then
            if i<260 then
              if i<254 then
                if i<251 then
                  if i<249 then
                    -909056562642745386269400
                  else
                    if i<250 then
                      2343396086933658649172280
                    else
                      -15753547497050262229730400
                else
                  if i<252 then
                    -10597172556137579774762400
                  else
                    if i<253 then
                      747866420060221190809080
                    else
                      15102221529448627896362040
              else
                if i<257 then
                  if i<255 then
                    15165376329414895466762880
                  else
                    if i<256 then
                      -6262972858626605733732120
                    else
                      1806172888179177312795000
                else
                  if i<258 then
                    3383296816403692142594640
                  else
                    if i<259 then
                      -17163360608795687576450160
                    else
                      1806172888179177312795000
            else
              if i<266 then
                if i<263 then
                  if i<261 then
                    -1536847451810598757349520
                  else
                    if i<262 then
                      9282125139888672974382480
                    else
                      3453548781116771024688000
                else
                  if i<264 then
                    -2760551800678636191667440
                  else
                    if i<265 then
                      2015169022191676071520800
                    else
                      462450440520210172670640
              else
                if i<269 then
                  if i<267 then
                    2015169022191676071520800
                  else
                    if i<268 then
                      -2079158538077282231289720
                    else
                      -6226737908194929176971920
                else
                  if i<271 then
                    if i<270 then
                      5527804338844757266096800
                    else
                      -1601755326160236609321960
                  else
                    if i<272 then
                      6767043067189032924376080
                    else
                      -7311608498380017244172760
          else
            if i<285 then
              if i<279 then
                if i<276 then
                  if i<274 then
                    475778135470420059076800
                  else
                    if i<275 then
                      -2760551800678636191667440
                    else
                      -3293432959559962387208040
                else
                  if i<277 then
                    -2079158538077282231289720
                  else
                    if i<278 then
                      6873132262217819929170840
                    else
                      5527804338844757266096800
              else
                if i<282 then
                  if i<280 then
                    -256003847261977597342560
                  else
                    if i<281 then
                      -8697738291270676824496320
                    else
                      3885892303070348009679240
                else
                  if i<283 then
                    462450440520210172670640
                  else
                    if i<284 then
                      -256003847261977597342560
                    else
                      6767043067189032924376080
            else
              if i<291 then
                if i<288 then
                  if i<286 then
                    3885892303070348009679240
                  else
                    if i<287 then
                      475778135470420059076800
                    else
                      -8697738291270676824496320
                else
                  if i<289 then
                    -7311608498380017244172760
                  else
                    if i<290 then
                      4989275143378348755933000
                    else
                      -3055314987709395691480200
              else
                if i<294 then
                  if i<292 then
                    -232060316644373796699120
                  else
                    if i<293 then
                      12159386425207422239038200
                    else
                      -3055314987709395691480200
                else
                  if i<296 then
                    if i<295 then
                      -1777932500086317300125400
                    else
                      -3179881410475929907587840
                  else
                    if i<297 then
                      -659425524382189819013760
                    else
                      921502422555347852299080
      else
        if i<348 then
          if i<323 then
            if i<310 then
              if i<304 then
                if i<301 then
                  if i<299 then
                    -429728748510796281466920
                  else
                    if i<300 then
                      -572251938679947655649520
                    else
                      -429728748510796281466920
                else
                  if i<302 then
                    153662084858783297356560
                  else
                    if i<303 then
                      2201937465095217891601560
                    else
                      -1821926600709302497770360
              else
                if i<307 then
                  if i<305 then
                    559717879091562041170320
                  else
                    if i<306 then
                      -1032625083223771059302280
                    else
                      2279299942206213258051720
                else
                  if i<308 then
                    -384789291499582597948320
                  else
                    if i<309 then
                      921502422555347852299080
                    else
                      981324718733445855448680
            else
              if i<316 then
                if i<313 then
                  if i<311 then
                    153662084858783297356560
                  else
                    if i<312 then
                      -2260737413989759450746000
                    else
                      -1821926600709302497770360
                else
                  if i<314 then
                    -752061797189726660516880
                  else
                    if i<315 then
                      3263399771838244820341560
                    else
                      -421563351987452363368680
              else
                if i<319 then
                  if i<317 then
                    -572251938679947655649520
                  else
                    if i<318 then
                      -752061797189726660516880
                    else
                      -1032625083223771059302280
                else
                  if i<321 then
                    if i<320 then
                      -421563351987452363368680
                    else
                      -384789291499582597948320
                  else
                    if i<322 then
                      3263399771838244820341560
                    else
                      2279299942206213258051720
          else
            if i<335 then
              if i<329 then
                if i<326 then
                  if i<324 then
                    -1523781346865733481485960
                  else
                    if i<325 then
                      1538308437142263380914320
                    else
                      -782474916406199280264000
                else
                  if i<327 then
                    -5877002906605914013410480
                  else
                    if i<328 then
                      1538308437142263380914320
                    else
                      1662458599594977453949680
              else
                if i<332 then
                  if i<330 then
                    826494596280818679254040
                  else
                    if i<331 then
                      43735630973157883960200
                    else
                      -126509110190300809651680
                else
                  if i<333 then
                    8830169227971665814240
                  else
                    if i<334 then
                      122389107960750000650280
                    else
                      8830169227971665814240
            else
              if i<341 then
                if i<338 then
                  if i<336 then
                    37367199581308514877960
                  else
                    if i<337 then
                      -329918823023085682986600
                    else
                      341230189012796793429720
                else
                  if i<339 then
                    -87408582083950140533520
                  else
                    if i<340 then
                      -21566324183973287518800
                    else
                      -418396317556750311738960
              else
                if i<344 then
                  if i<342 then
                    97326133659465229438920
                  else
                    if i<343 then
                      -126509110190300809651680
                    else
                      -176054604478648213958640
                else
                  if i<346 then
                    if i<345 then
                      37367199581308514877960
                    else
                      316869315823082331068760
                  else
                    if i<347 then
                      341230189012796793429720
                    else
                      495547671630681494664840
        else
          if i<373 then
            if i<360 then
              if i<354 then
                if i<351 then
                  if i<349 then
                    -674436184378036160240160
                  else
                    if i<350 then
                      -195853237607134081414440
                    else
                      122389107960750000650280
                else
                  if i<352 then
                    495547671630681494664840
                  else
                    if i<353 then
                      -21566324183973287518800
                    else
                      -195853237607134081414440
              else
                if i<357 then
                  if i<355 then
                    97326133659465229438920
                  else
                    if i<356 then
                      -674436184378036160240160
                    else
                      -418396317556750311738960
                else
                  if i<358 then
                    -202017834233808246173520
                  else
                    if i<359 then
                      -91844136073236686139000
                    else
                      320539633547727506192280
            else
              if i<366 then
                if i<363 then
                  if i<361 then
                    1523179801036094921319600
                  else
                    if i<362 then
                      -91844136073236686139000
                    else
                      -499288396789294405773480
                else
                  if i<364 then
                    -387808010381807696280600
                  else
                    if i<365 then
                      5314774047076869495120
                    else
                      9972467358541458891120
              else
                if i<369 then
                  if i<367 then
                    -27947038468213795170240
                  else
                    if i<368 then
                      11479738768290881688600
                    else
                      13944957209832588259320
                else
                  if i<371 then
                    if i<370 then
                      30259515477012136955640
                    else
                      -11596686929352950705280
                  else
                    if i<372 then
                      18799532221988132695080
                    else
                      5314774047076869495120
          else
            if i<385 then
              if i<379 then
                if i<376 then
                  if i<374 then
                    -9561517562750704911360
                  else
                    if i<375 then
                      -27947038468213795170240
                    else
                      -87296496391416088937160
                else
                  if i<377 then
                    59602136721797401051320
                  else
                    if i<378 then
                      41039098302174018326280
                    else
                      -87296496391416088937160
              else
                if i<382 then
                  if i<380 then
                    13944957209832588259320
                  else
                    if i<381 then
                      41039098302174018326280
                    else
                      -11596686929352950705280
                else
                  if i<383 then
                    59602136721797401051320
                  else
                    if i<384 then
                      30259515477012136955640
                    else
                      192724571903024913832080
            else
              if i<391 then
                if i<388 then
                  if i<386 then
                    -101615653682988203959200
                  else
                    if i<387 then
                      -43149760540013777569920
                    else
                      -170086896190435394930760
                else
                  if i<389 then
                    -101615653682988203959200
                  else
                    if i<390 then
                      59394420671244657878880
                    else
                      127450822442584805924760
              else
                if i<394 then
                  if i<392 then
                    -22373706669993517358520
                  else
                    if i<393 then
                      13804273588720750415280
                    else
                      5594574775488342003360
                else
                  if i<396 then
                    if i<395 then
                      7444858099362955951680
                    else
                      13804273588720750415280
                  else
                    if i<397 then
                      -7320343483489170574440
                    else
                      -10950996306014261176680
  else 0

def tabiaAssemblyFastDiag2 (i : Nat) : Int :=
  if i<398 then
    if i<199 then
      if i<99 then
        if i<49 then
          if i<24 then
            if i<12 then
              if i<6 then
                if i<3 then
                  if i<1 then
                    -340404377059003644747360
                  else
                    if i<2 then
                      -58620637673791600286880
                    else
                      277068474579131136621720
                else
                  if i<4 then
                    114019074601242152598800
                  else
                    if i<5 then
                      -58620637673791600286880
                    else
                      7561361831525684582400
              else
                if i<9 then
                  if i<7 then
                    99784180147054338758997
                  else
                    if i<8 then
                      -302422249902948935760
                    else
                      -65609078155338073716360
                else
                  if i<10 then
                    5027916968997937702194
                  else
                    if i<11 then
                      -4771121342201740365840
                    else
                      277068474579131136621720
            else
              if i<18 then
                if i<15 then
                  if i<13 then
                    99784180147054338758997
                  else
                    if i<14 then
                      2180136130051850676690
                    else
                      -65609078155338073716360
                else
                  if i<16 then
                    -191635926568806243724200
                  else
                    if i<17 then
                      -2000226031247794470120
                    else
                      -97458928592184566447040
              else
                if i<21 then
                  if i<19 then
                    114019074601242152598800
                  else
                    if i<20 then
                      5027916968997937702194
                    else
                      -2000226031247794470120
                else
                  if i<22 then
                    -4771121342201740365840
                  else
                    if i<23 then
                      -97458928592184566447040
                    else
                      2345706592524650955600
          else
            if i<36 then
              if i<30 then
                if i<27 then
                  if i<25 then
                    -7473958989906255046200
                  else
                    if i<26 then
                      -1232596670557345503490080
                    else
                      167363442533047900459320
                else
                  if i<28 then
                    1357501971415635689684040
                  else
                    if i<29 then
                      -363878848123365055080600
                    else
                      167363442533047900459320
              else
                if i<33 then
                  if i<31 then
                    -2234052958499666183880
                  else
                    if i<32 then
                      -175732379044218308992680
                    else
                      56744941645976224160520
                else
                  if i<34 then
                    1598427910524788343000
                  else
                    if i<35 then
                      -52376618475174895651424
                    else
                      -71411600096475489330480
            else
              if i<42 then
                if i<39 then
                  if i<37 then
                    51959694524949420529320
                  else
                    if i<38 then
                      1357501971415635689684040
                    else
                      -175732379044218308992680
                else
                  if i<40 then
                    -509425685719256615989680
                  else
                    if i<41 then
                      1598427910524788343000
                    else
                      -969929176160242027449720
              else
                if i<45 then
                  if i<43 then
                    -158704490634414884431532
                  else
                    if i<44 then
                      189725126993996531857920
                    else
                      371600993649896099008920
                else
                  if i<47 then
                    if i<46 then
                      -363878848123365055080600
                    else
                      -52376618475174895651424
                  else
                    if i<48 then
                      -158704490634414884431532
                    else
                      -71411600096475489330480
        else
          if i<74 then
            if i<61 then
              if i<55 then
                if i<52 then
                  if i<50 then
                    189725126993996531857920
                  else
                    if i<51 then
                      51959694524949420529320
                    else
                      371600993649896099008920
                else
                  if i<53 then
                    -2184195759944674956480
                  else
                    if i<54 then
                      49634987122489393825200
                    else
                      49634987122489393825200
              else
                if i<58 then
                  if i<56 then
                    258443702179422800040
                  else
                    if i<57 then
                      -107280775889056158348960
                    else
                      82129887336115038420000
                else
                  if i<59 then
                    4010090733277325339282640
                  else
                    if i<60 then
                      1428735126520397205389880
                    else
                      -3677232036619016206531200
            else
              if i<67 then
                if i<64 then
                  if i<62 then
                    -1057119337582017091101720
                  else
                    if i<63 then
                      1428735126520397205389880
                    else
                      91820946117226297771800
                else
                  if i<65 then
                    -972367293188712212751960
                  else
                    if i<66 then
                      -160948495456601581408680
                    else
                      -28512689045880511672200
              else
                if i<70 then
                  if i<68 then
                    176928099459476566481280
                  else
                    if i<69 then
                      212979737905158593088720
                    else
                      -122008804750853069049000
                else
                  if i<72 then
                    if i<71 then
                      -3677232036619016206531200
                    else
                      -972367293188712212751960
                  else
                    if i<73 then
                      -1841652218966924431267200
                    else
                      -28512689045880511672200
          else
            if i<86 then
              if i<80 then
                if i<77 then
                  if i<75 then
                    5340783517954305771430080
                  else
                    if i<76 then
                      308090330744310122888880
                    else
                      41473489987533171007440
                else
                  if i<78 then
                    685265248764292286890800
                  else
                    if i<79 then
                      -1057119337582017091101720
                    else
                      176928099459476566481280
              else
                if i<83 then
                  if i<81 then
                    308090330744310122888880
                  else
                    if i<82 then
                      212979737905158593088720
                    else
                      41473489987533171007440
                else
                  if i<84 then
                    -122008804750853069049000
                  else
                    if i<85 then
                      685265248764292286890800
                    else
                      97952748063716581991776
            else
              if i<92 then
                if i<89 then
                  if i<87 then
                    37809743655574780409520
                  else
                    if i<88 then
                      -117727425349280605698840
                    else
                      -117727425349280605698840
                else
                  if i<90 then
                    -205487333154770278411800
                  else
                    if i<91 then
                      311590216472970232717920
                    else
                      -304417472262189492646440
              else
                if i<95 then
                  if i<93 then
                    -4929036182887587285354840
                  else
                    if i<94 then
                      305055141140011031569800
                    else
                      3260550965697330133668840
                else
                  if i<97 then
                    if i<96 then
                      994090020139233003266280
                    else
                      305055141140011031569800
                  else
                    if i<98 then
                      142038723143964845278080
                    else
                      -1953781196099976890566920
      else
        if i<149 then
          if i<124 then
            if i<111 then
              if i<105 then
                if i<102 then
                  if i<100 then
                    1586347925421271296964680
                  else
                    if i<101 then
                      -1066874389900597662864480
                    else
                      -458447540327307762351120
                else
                  if i<103 then
                    -1551365078436852546427560
                  else
                    if i<104 then
                      1026343239132933572530680
                    else
                      3260550965697330133668840
              else
                if i<108 then
                  if i<106 then
                    -1953781196099976890566920
                  else
                    if i<107 then
                      6764178961892518201755720
                    else
                      -1066874389900597662864480
                else
                  if i<109 then
                    -8947594133013071790334080
                  else
                    if i<110 then
                      1561585229370053281353960
                    else
                      -769949899874820475050240
            else
              if i<117 then
                if i<114 then
                  if i<112 then
                    -1786905042549682070695680
                  else
                    if i<113 then
                      994090020139233003266280
                    else
                      -458447540327307762351120
                else
                  if i<115 then
                    1561585229370053281353960
                  else
                    if i<116 then
                      -1551365078436852546427560
                    else
                      -769949899874820475050240
              else
                if i<120 then
                  if i<118 then
                    1026343239132933572530680
                  else
                    if i<119 then
                      -1786905042549682070695680
                    else
                      -239545380624143678524440
                else
                  if i<122 then
                    if i<121 then
                      -77386898976846899960520
                    else
                      -392695369341922865738520
                  else
                    if i<123 then
                      -392695369341922865738520
                    else
                      359291017345262493090600
          else
            if i<136 then
              if i<130 then
                if i<127 then
                  if i<125 then
                    -1811284224218718239750760
                  else
                    if i<126 then
                      1724399795182253228479440
                    else
                      14146025192097312505871880
                else
                  if i<128 then
                    4253069879894116942380720
                  else
                    if i<129 then
                      -9636115381037745222462840
                    else
                      -8235090404839292488013520
              else
                if i<133 then
                  if i<131 then
                    4253069879894116942380720
                  else
                    if i<132 then
                      382952299104047999846520
                    else
                      1469511080070371011674000
                else
                  if i<134 then
                    -2410402182830839924927200
                  else
                    if i<135 then
                      2202843147529821214738320
                    else
                      -750660774760320019956360
            else
              if i<142 then
                if i<139 then
                  if i<137 then
                    1873314502908672796572600
                  else
                    if i<138 then
                      -2134944572326777373001840
                    else
                      -9636115381037745222462840
                else
                  if i<140 then
                    1469511080070371011674000
                  else
                    if i<141 then
                      -12545179925679535044750840
                    else
                      2202843147529821214738320
              else
                if i<145 then
                  if i<143 then
                    18984695734379901536730720
                  else
                    if i<144 then
                      -1474306116092423069536080
                    else
                      4098138699197592504655200
                else
                  if i<147 then
                    if i<146 then
                      6230596477311890064501120
                    else
                      -8235090404839292488013520
                  else
                    if i<148 then
                      -750660774760320019956360
                    else
                      -1474306116092423069536080
        else
          if i<174 then
            if i<161 then
              if i<155 then
                if i<152 then
                  if i<150 then
                    1873314502908672796572600
                  else
                    if i<151 then
                      4098138699197592504655200
                    else
                      -2134944572326777373001840
                else
                  if i<153 then
                    6230596477311890064501120
                  else
                    if i<154 then
                      806176435423942650707640
                    else
                      1251910271846727961387920
              else
                if i<158 then
                  if i<156 then
                    2224859596725280609294200
                  else
                    if i<157 then
                      2224859596725280609294200
                    else
                      712233137955218586066360
                else
                  if i<159 then
                    4632560298729027244059480
                  else
                    if i<160 then
                      -3169282068762806353757400
                    else
                      -7681637910581733706367760
            else
              if i<167 then
                if i<164 then
                  if i<162 then
                    1618016705326497461665680
                  else
                    if i<163 then
                      841588718394690230884920
                    else
                      8700541571056499610165720
                else
                  if i<165 then
                    1618016705326497461665680
                  else
                    if i<166 then
                      6715514020646942306555760
                    else
                      -8450568941666399295667920
              else
                if i<170 then
                  if i<168 then
                    6231047850224209621528920
                  else
                    if i<169 then
                      -7972711479967003423814160
                    else
                      -10586164532030687559960
                else
                  if i<172 then
                    if i<171 then
                      -4136866782309038313015480
                    else
                      1454172344048929042858320
                  else
                    if i<173 then
                      841588718394690230884920
                    else
                      -8450568941666399295667920
          else
            if i<186 then
              if i<180 then
                if i<177 then
                  if i<175 then
                    22689799466549161487420880
                  else
                    if i<176 then
                      -7972711479967003423814160
                    else
                      -16803757475642017037397240
                else
                  if i<178 then
                    7258843570196353162187160
                  else
                    if i<179 then
                      -6365527307261791225076520
                    else
                      -10186483130812719533963160
              else
                if i<183 then
                  if i<181 then
                    8700541571056499610165720
                  else
                    if i<182 then
                      -10586164532030687559960
                    else
                      7258843570196353162187160
                else
                  if i<184 then
                    -4136866782309038313015480
                  else
                    if i<185 then
                      -6365527307261791225076520
                    else
                      1454172344048929042858320
            else
              if i<192 then
                if i<189 then
                  if i<187 then
                    -10186483130812719533963160
                  else
                    if i<188 then
                      -1453202545881537851400
                    else
                      -1596079725328456440672600
                else
                  if i<190 then
                    -5647337175284920903788000
                  else
                    if i<191 then
                      -5647337175284920903788000
                    else
                      -2556804506834773056541680
              else
                if i<195 then
                  if i<193 then
                    -8699134987985806585821600
                  else
                    if i<194 then
                      5629236245767790349613920
                    else
                      5117364358215727686148080
                else
                  if i<197 then
                    if i<196 then
                      256852075871530618839360
                    else
                      -252180423027217569404520
                  else
                    if i<198 then
                      -12991077366246308086758000
                    else
                      256852075871530618839360
    else
      if i<298 then
        if i<248 then
          if i<223 then
            if i<211 then
              if i<205 then
                if i<202 then
                  if i<200 then
                    -5486262402582689972484240
                  else
                    if i<201 then
                      5775649879627318711620600
                    else
                      -5574075328070591113371600
                else
                  if i<203 then
                    9206904433228170178550040
                  else
                    if i<204 then
                      -6870182886614282204609640
                    else
                      2247764214598167487622400
              else
                if i<208 then
                  if i<206 then
                    693583699902455276034120
                  else
                    if i<207 then
                      -252180423027217569404520
                    else
                      5775649879627318711620600
                else
                  if i<209 then
                    -15012731159126320668408360
                  else
                    if i<210 then
                      9206904433228170178550040
                    else
                      5370387169217988140463240
            else
              if i<217 then
                if i<214 then
                  if i<212 then
                    -5177053649466188537687640
                  else
                    if i<213 then
                      9936759004761921745893480
                    else
                      6859191835587995823759840
                else
                  if i<215 then
                    -12991077366246308086758000
                  else
                    if i<216 then
                      -6870182886614282204609640
                    else
                      -5177053649466188537687640
              else
                if i<220 then
                  if i<218 then
                    2247764214598167487622400
                  else
                    if i<219 then
                      9936759004761921745893480
                    else
                      693583699902455276034120
                else
                  if i<221 then
                    6859191835587995823759840
                  else
                    if i<222 then
                      2740145233469944395415320
                    else
                      4366131344890628188435560
          else
            if i<235 then
              if i<229 then
                if i<226 then
                  if i<224 then
                    9620328118802330795425560
                  else
                    if i<225 then
                      9620328118802330795425560
                    else
                      3980879305452294239914920
                else
                  if i<227 then
                    11531111494435121015186760
                  else
                    if i<228 then
                      -7143911093325904516578960
                    else
                      2729553561700507285543800
              else
                if i<232 then
                  if i<230 then
                    5549930838350975457501120
                  else
                    if i<231 then
                      -4670032691583469585294920
                    else
                      2099553360656418206860320
                else
                  if i<233 then
                    5549930838350975457501120
                  else
                    if i<234 then
                      6102703967067419392240560
                    else
                      -8087410581580303600667040
            else
              if i<241 then
                if i<238 then
                  if i<236 then
                    5151882476490367136599080
                  else
                    if i<237 then
                      -7204966675173919551659760
                    else
                      -642897991743440755762440
                else
                  if i<239 then
                    -2990367446647336739343360
                  else
                    if i<240 then
                      -260221068086971488817320
                    else
                      -4670032691583469585294920
              else
                if i<244 then
                  if i<242 then
                    -8087410581580303600667040
                  else
                    if i<243 then
                      9982721730801625671705840
                    else
                      -7204966675173919551659760
                else
                  if i<246 then
                    if i<245 then
                      5422208862686214070311840
                    else
                      10146231588881559257966880
                  else
                    if i<247 then
                      -6902862463780868174269680
                    else
                      1421707764567014404880400
        else
          if i<273 then
            if i<260 then
              if i<254 then
                if i<251 then
                  if i<249 then
                    2099553360656418206860320
                  else
                    if i<250 then
                      -642897991743440755762440
                    else
                      10146231588881559257966880
                else
                  if i<252 then
                    -2990367446647336739343360
                  else
                    if i<253 then
                      -6902862463780868174269680
                    else
                      -260221068086971488817320
              else
                if i<257 then
                  if i<255 then
                    1421707764567014404880400
                  else
                    if i<256 then
                      4485901192275813378148080
                    else
                      -3122070689709580437508680
                else
                  if i<258 then
                    -10281321494809174354545000
                  else
                    if i<259 then
                      -10281321494809174354545000
                    else
                      3578159308850383026009240
            else
              if i<266 then
                if i<263 then
                  if i<261 then
                    -10963453654398825749889720
                  else
                    if i<262 then
                      7859825141077010805663960
                    else
                      -432126952625907239140440
                else
                  if i<264 then
                    -647354072434226842765080
                  else
                    if i<265 then
                      -828457597393998640188120
                    else
                      -2139672498378161688821880
              else
                if i<269 then
                  if i<267 then
                    -647354072434226842765080
                  else
                    if i<268 then
                      2246931607377795286548600
                    else
                      493128321992840481587640
                else
                  if i<271 then
                    if i<270 then
                      -697734432293463462938040
                    else
                      397801632012867452850480
                  else
                    if i<272 then
                      1227110797116642468270240
                    else
                      328107432809664817709400
          else
            if i<285 then
              if i<279 then
                if i<276 then
                  if i<274 then
                    -1750212837839402968351320
                  else
                    if i<275 then
                      -828457597393998640188120
                    else
                      493128321992840481587640
                else
                  if i<277 then
                    -2340520105760764471744200
                  else
                    if i<278 then
                      397801632012867452850480
                    else
                      -2784465807700409540547840
              else
                if i<282 then
                  if i<280 then
                    -4001681284039725853366800
                  else
                    if i<281 then
                      4090281828957459448152840
                    else
                      -4317322768328134449284400
                else
                  if i<283 then
                    -2139672498378161688821880
                  else
                    if i<284 then
                      1227110797116642468270240
                    else
                      -4001681284039725853366800
            else
              if i<291 then
                if i<288 then
                  if i<286 then
                    328107432809664817709400
                  else
                    if i<287 then
                      4090281828957459448152840
                    else
                      -1750212837839402968351320
                else
                  if i<289 then
                    -4317322768328134449284400
                  else
                    if i<290 then
                      -2072485447506908250256440
                    else
                      3529325524147963292352600
              else
                if i<294 then
                  if i<292 then
                    5094098520722817114108600
                  else
                    if i<293 then
                      5094098520722817114108600
                    else
                      -5532717676831314258088800
                else
                  if i<296 then
                    if i<295 then
                      6536066588322813921539160
                    else
                      -5297313687143221212028560
                  else
                    if i<297 then
                      390625246683310582583640
                    else
                      1754995803075999553829760
      else
        if i<348 then
          if i<323 then
            if i<310 then
              if i<304 then
                if i<301 then
                  if i<299 then
                    -313749110862486607548240
                  else
                    if i<300 then
                      -1317877832446954076418120
                    else
                      1754995803075999553829760
                else
                  if i<302 then
                    4654027379797588288215720
                  else
                    if i<303 then
                      -2380618768374587358137520
                    else
                      1150693444071911913493320
              else
                if i<307 then
                  if i<305 then
                    -185263028560917611183880
                  else
                    if i<306 then
                      -9857508623556495177996720
                    else
                      -1443036341315169609568560
                else
                  if i<308 then
                    2287276076284124227061760
                  else
                    if i<309 then
                      -313749110862486607548240
                    else
                      -2380618768374587358137520
            else
              if i<316 then
                if i<313 then
                  if i<311 then
                    2471412050655891104001240
                  else
                    if i<312 then
                      -185263028560917611183880
                    else
                      1307391693382091225989080
                else
                  if i<314 then
                    5442758184500379600137280
                  else
                    if i<315 then
                      476070794766945644666400
                    else
                      1962122853486859408865520
              else
                if i<319 then
                  if i<317 then
                    -1317877832446954076418120
                  else
                    if i<318 then
                      -9857508623556495177996720
                    else
                      5442758184500379600137280
                else
                  if i<321 then
                    if i<320 then
                      -1443036341315169609568560
                    else
                      476070794766945644666400
                  else
                    if i<322 then
                      2287276076284124227061760
                    else
                      1962122853486859408865520
          else
            if i<335 then
              if i<329 then
                if i<326 then
                  if i<324 then
                    4071361593104952294788640
                  else
                    if i<325 then
                      -488938077066714360125040
                    else
                      -93468184872319035618840
                else
                  if i<327 then
                    -93468184872319035618840
                  else
                    if i<328 then
                      6957292587397115994150120
                    else
                      -1975178156968998014113080
              else
                if i<332 then
                  if i<330 then
                    2307342544956458673824160
                  else
                    if i<331 then
                      34261795038383017625520
                    else
                      242710015199132659258080
                else
                  if i<333 then
                    -54739518240512518292880
                  else
                    if i<334 then
                      -62535009319559686990080
                    else
                      242710015199132659258080
            else
              if i<341 then
                if i<338 then
                  if i<336 then
                    2336369132901438040245840
                  else
                    if i<337 then
                      744761432188246127414760
                    else
                      861825682725262126391520
                else
                  if i<339 then
                    -683845258604277409599960
                  else
                    if i<340 then
                      2485822339104024365565120
                    else
                      -417155432544886445930520
              else
                if i<344 then
                  if i<342 then
                    -199938469686794268950520
                  else
                    if i<343 then
                      -54739518240512518292880
                    else
                      744761432188246127414760
                else
                  if i<346 then
                    if i<345 then
                      -877082696931388589722080
                    else
                      -683845258604277409599960
                  else
                    if i<347 then
                      472707869775358702605120
                    else
                      -239919106708733942730240
        else
          if i<373 then
            if i<360 then
              if i<354 then
                if i<351 then
                  if i<349 then
                    337840579580805599898600
                  else
                    if i<350 then
                      -1423280288276872683938280
                    else
                      -62535009319559686990080
                else
                  if i<352 then
                    2485822339104024365565120
                  else
                    if i<353 then
                      -239919106708733942730240
                    else
                      -417155432544886445930520
              else
                if i<357 then
                  if i<355 then
                    337840579580805599898600
                  else
                    if i<356 then
                      -199938469686794268950520
                    else
                      -1423280288276872683938280
                else
                  if i<358 then
                    4575703676596227636420960
                  else
                    if i<359 then
                      1251426393169371516497400
                    else
                      -1388048448568443511449600
            else
              if i<366 then
                if i<363 then
                  if i<361 then
                    -1388048448568443511449600
                  else
                    if i<362 then
                      -4532415416261560558490760
                    else
                      158006023435987011885600
                else
                  if i<364 then
                    -633910491667934233913160
                  else
                    if i<365 then
                      -7408188116907764963376600
                    else
                      3048106908534807449289960
              else
                if i<369 then
                  if i<367 then
                    2768077367730984649059720
                  else
                    if i<368 then
                      -3148552777985188514740800
                    else
                      -678052758489562594298160
                else
                  if i<371 then
                    if i<370 then
                      -3182168126901275647775640
                    else
                      3103082299644436351962720
                  else
                    if i<372 then
                      3048106908534807449289960
                    else
                      -3114863151814995872611320
          else
            if i<385 then
              if i<379 then
                if i<376 then
                  if i<374 then
                    -3148552777985188514740800
                  else
                    if i<375 then
                      3119793502105347370823520
                    else
                      -76660626424398888231360
                else
                  if i<377 then
                    3171544900679985370500960
                  else
                    if i<378 then
                      -3293623896533834806182240
                    else
                      -678052758489562594298160
              else
                if i<382 then
                  if i<380 then
                    -76660626424398888231360
                  else
                    if i<381 then
                      -3182168126901275647775640
                    else
                      3171544900679985370500960
                else
                  if i<383 then
                    3103082299644436351962720
                  else
                    if i<384 then
                      -3293623896533834806182240
                    else
                      -2486270262789475450568280
            else
              if i<391 then
                if i<388 then
                  if i<386 then
                    325180190851494853754880
                  else
                    if i<387 then
                      -326494985928074889045120
                    else
                      -326494985928074889045120
                else
                  if i<389 then
                    -1925970507090526647670920
                  else
                    if i<390 then
                      -2610491236373283748004520
                    else
                      2338928175624018498439920
              else
                if i<394 then
                  if i<392 then
                    442801067917331424220920
                  else
                    if i<393 then
                      3158226387878243661939960
                    else
                      -3083090182448549055662880
                else
                  if i<396 then
                    if i<395 then
                      -3083090182448549055662880
                    else
                      8257688937283447808906760
                  else
                    if i<397 then
                      3143181241648049319277560
                    else
                      -2689615302618476473441200
  else 0

def tabiaAssemblyFastCross2 (i : Nat) : Int :=
  if i<398 then
    if i<199 then
      if i<99 then
        if i<49 then
          if i<24 then
            if i<12 then
              if i<6 then
                if i<3 then
                  if i<1 then
                    1173069793479671433866520
                  else
                    if i<2 then
                      50866209954399100421160
                    else
                      -1727105703402197109831840
                else
                  if i<4 then
                    32733163886950021655160
                  else
                    if i<5 then
                      -1727105703402197109831840
                    else
                      -43814977070107193790840
              else
                if i<9 then
                  if i<7 then
                    1628912428616751599280960
                  else
                    if i<8 then
                      -75378802963650432966720
                    else
                      443850168734447550075000
                else
                  if i<10 then
                    26048225801579164223040
                  else
                    if i<11 then
                      -44246269218410729510040
                    else
                      50866209954399100421160
            else
              if i<18 then
                if i<15 then
                  if i<13 then
                    -37301714657519148476640
                  else
                    if i<14 then
                      -43814977070107193790840
                    else
                      44754163349040696030480
                else
                  if i<16 then
                    -75378802963650432966720
                  else
                    if i<17 then
                      -42901510944570277119120
                    else
                      41990261230910179507320
              else
                if i<21 then
                  if i<19 then
                    32733163886950021655160
                  else
                    if i<20 then
                      41990261230910179507320
                    else
                      -44246269218410729510040
                else
                  if i<22 then
                    -42901510944570277119120
                  else
                    if i<23 then
                      26048225801579164223040
                    else
                      51803924156890048863720
          else
            if i<36 then
              if i<30 then
                if i<27 then
                  if i<25 then
                    -44846543009868964444080
                  else
                    if i<26 then
                      -7350954894630825335217360
                    else
                      -1744037600565075689273400
                else
                  if i<28 then
                    9428048848665452643477840
                  else
                    if i<29 then
                      1544975460187066598090400
                    else
                      9428048848665452643477840
              else
                if i<33 then
                  if i<31 then
                    1636973210559853024939080
                  else
                    if i<32 then
                      -5463873352404721535921640
                    else
                      746179674804347237213760
                else
                  if i<34 then
                    -2758984930538849766073320
                  else
                    if i<35 then
                      -1042184577171703111146000
                    else
                      -341621143732152933208560
            else
              if i<42 then
                if i<39 then
                  if i<37 then
                    -162905168059147689935760
                  else
                    if i<38 then
                      -1744037600565075689273400
                    else
                      -126975276580803366315600
                else
                  if i<40 then
                    1636973210559853024939080
                  else
                    if i<41 then
                      -480412433054992148670960
                    else
                      746179674804347237213760
              else
                if i<45 then
                  if i<43 then
                    123648562135281825762120
                  else
                    if i<44 then
                      538802338209401283217200
                    else
                      -28500210640979683646040
                else
                  if i<47 then
                    if i<46 then
                      1544975460187066598090400
                    else
                      123648562135281825762120
                  else
                    if i<48 then
                      -1042184577171703111146000
                    else
                      -28500210640979683646040
        else
          if i<74 then
            if i<61 then
              if i<55 then
                if i<52 then
                  if i<50 then
                    -162905168059147689935760
                  else
                    if i<51 then
                      538802338209401283217200
                    else
                      -341621143732152933208560
                else
                  if i<53 then
                    -88949990339951545644840
                  else
                    if i<54 then
                      31537963631516925623040
                    else
                      -181870424891046543932280
              else
                if i<58 then
                  if i<56 then
                    -88949990339951545644840
                  else
                    if i<57 then
                      -435350529696815052039720
                    else
                      169937580450647298809520
                else
                  if i<59 then
                    16430058980039231232746040
                  else
                    if i<60 then
                      8280888322281399607943160
                    else
                      -18545224614709139263556640
            else
              if i<67 then
                if i<64 then
                  if i<62 then
                    -6774370829286084200456280
                  else
                    if i<63 then
                      -18545224614709139263556640
                    else
                      -7867030141533005110788120
                else
                  if i<65 then
                    948643894872893779560
                  else
                    if i<66 then
                      -2375428229553594193098120
                    else
                      4663829908768888280503080
              else
                if i<70 then
                  if i<68 then
                    2328659613319340599257960
                  else
                    if i<69 then
                      -172741820902875719094600
                    else
                      1781370332920196866968120
                else
                  if i<72 then
                    if i<71 then
                      8280888322281399607943160
                    else
                      2010365159443588573746120
                  else
                    if i<73 then
                      -7867030141533005110788120
                    else
                      2313467871930067836143160
          else
            if i<86 then
              if i<80 then
                if i<77 then
                  if i<75 then
                    -2375428229553594193098120
                  else
                    if i<76 then
                      -1676952829589188235404320
                    else
                      -2385081617780870934765840
                else
                  if i<78 then
                    241046171156257098952320
                  else
                    if i<79 then
                      -6774370829286084200456280
                    else
                      -1676952829589188235404320
              else
                if i<83 then
                  if i<81 then
                    2328659613319340599257960
                  else
                    if i<82 then
                      241046171156257098952320
                    else
                      1781370332920196866968120
                else
                  if i<84 then
                    -2385081617780870934765840
                  else
                    if i<85 then
                      -172741820902875719094600
                    else
                      407547273179901367913400
            else
              if i<92 then
                if i<89 then
                  if i<87 then
                    143344208747571935823720
                  else
                    if i<88 then
                      344403410147219805422040
                    else
                      698870930219579135458440
                else
                  if i<90 then
                    143344208747571935823720
                  else
                    if i<91 then
                      1678465729828228964542920
                    else
                      -1113833869489815706191960
              else
                if i<95 then
                  if i<93 then
                    -16547909484737397054768480
                  else
                    if i<94 then
                      -15680828291487690331760760
                    else
                      16073061477704778727580400
                else
                  if i<97 then
                    if i<96 then
                      7892596238614876285136640
                    else
                      16073061477704778727580400
                  else
                    if i<98 then
                      14858039169580674288901680
                    else
                      21436637347412769433311360
      else
        if i<149 then
          if i<124 then
            if i<111 then
              if i<105 then
                if i<102 then
                  if i<100 then
                    3475099009009263721405320
                  else
                    if i<101 then
                      320962643870601310578000
                    else
                      4755430200915919869664320
                else
                  if i<103 then
                    5008505237292180612348360
                  else
                    if i<104 then
                      -2451670591359231785382840
                    else
                      -15680828291487690331760760
              else
                if i<108 then
                  if i<106 then
                    -7075724208979675679670240
                  else
                    if i<107 then
                      14858039169580674288901680
                    else
                      -5217733086817513331028960
                else
                  if i<109 then
                    3475099009009263721405320
                  else
                    if i<110 then
                      4953126987527150372620680
                    else
                      4737115776263960967597720
            else
              if i<117 then
                if i<114 then
                  if i<112 then
                    -1929749239518962986083960
                  else
                    if i<113 then
                      7892596238614876285136640
                    else
                      4953126987527150372620680
                else
                  if i<115 then
                    4755430200915919869664320
                  else
                    if i<116 then
                      -1929749239518962986083960
                    else
                      -2451670591359231785382840
              else
                if i<120 then
                  if i<118 then
                    4737115776263960967597720
                  else
                    if i<119 then
                      5008505237292180612348360
                    else
                      872553459261108840775560
                else
                  if i<122 then
                    if i<121 then
                      1860230990410957932407640
                    else
                      -2555266796118596102502960
                  else
                    if i<123 then
                      141066830760015390670440
                    else
                      1860230990410957932407640
          else
            if i<136 then
              if i<130 then
                if i<127 then
                  if i<125 then
                    -3934967950022794382978280
                  else
                    if i<126 then
                      4080582566193862130121720
                    else
                      9492776239020999235791480
                else
                  if i<128 then
                    14119974812339241562276560
                  else
                    if i<129 then
                      -11322146490660604091493000
                    else
                      3693865032265750426964880
              else
                if i<133 then
                  if i<131 then
                    -11322146490660604091493000
                  else
                    if i<132 then
                      -14556133740100946619946320
                    else
                      -27788771010156634057179600
                else
                  if i<134 then
                    -3018877266667824292610880
                  else
                    if i<135 then
                      -11071013662581774468807240
                    else
                      -20657969417406391305515280
            else
              if i<142 then
                if i<139 then
                  if i<137 then
                    -13952934722153005804625400
                  else
                    if i<138 then
                      -3113485517569560833339640
                    else
                      14119974812339241562276560
                else
                  if i<140 then
                    8521130149541891234032680
                  else
                    if i<141 then
                      -14556133740100946619946320
                    else
                      6943181201370277599415680
              else
                if i<145 then
                  if i<143 then
                    -3018877266667824292610880
                  else
                    if i<144 then
                      -2319798540141014053801680
                    else
                      -5264155965126029011120080
                else
                  if i<147 then
                    if i<146 then
                      6853574702349834716897640
                    else
                      3693865032265750426964880
                  else
                    if i<148 then
                      -2319798540141014053801680
                    else
                      -20657969417406391305515280
        else
          if i<174 then
            if i<161 then
              if i<155 then
                if i<152 then
                  if i<150 then
                    6853574702349834716897640
                  else
                    if i<151 then
                      -3113485517569560833339640
                    else
                      -5264155965126029011120080
                else
                  if i<153 then
                    -13952934722153005804625400
                  else
                    if i<154 then
                      -9836703311601460093679880
                    else
                      -8979759822444081835043880
              else
                if i<158 then
                  if i<156 then
                    4323912879527420724745200
                  else
                    if i<157 then
                      -3740024810476157614210800
                    else
                      -8979759822444081835043880
                else
                  if i<159 then
                    6454394577707133973996080
                  else
                    if i<160 then
                      -9168281083875117059135280
                    else
                      -6262972858626605733732120
            else
              if i<167 then
                if i<164 then
                  if i<162 then
                    -6788082436884699374904480
                  else
                    if i<163 then
                      15633624211869876324512400
                    else
                      -12709159689326718998540160
                else
                  if i<165 then
                    15633624211869876324512400
                  else
                    if i<166 then
                      12658653752204912410478520
                    else
                      8951111481508762465579680
              else
                if i<170 then
                  if i<168 then
                    1076353412951216018619000
                  else
                    if i<169 then
                      17981501110921646269171200
                    else
                      22005031417863966091259640
                else
                  if i<172 then
                    if i<171 then
                      21061695627889207551940680
                    else
                      12795752215772482963046040
                  else
                    if i<173 then
                      -6788082436884699374904480
                    else
                      158764417366222923255000
          else
            if i<186 then
              if i<180 then
                if i<177 then
                  if i<175 then
                    12658653752204912410478520
                  else
                    if i<176 then
                      -6363217739406725021784960
                    else
                      1076353412951216018619000
                else
                  if i<178 then
                    -8284292182402985944114920
                  else
                    if i<179 then
                      4394151784427255921430360
                    else
                      -13367799609747540446328840
              else
                if i<183 then
                  if i<181 then
                    -12709159689326718998540160
                  else
                    if i<182 then
                      -8284292182402985944114920
                    else
                      22005031417863966091259640
                else
                  if i<184 then
                    -13367799609747540446328840
                  else
                    if i<185 then
                      12795752215772482963046040
                    else
                      4394151784427255921430360
            else
              if i<192 then
                if i<189 then
                  if i<187 then
                    21061695627889207551940680
                  else
                    if i<188 then
                      19180859065387492354801920
                    else
                      18680945539072078098116280
                else
                  if i<190 then
                    -889820563225283666056080
                  else
                    if i<191 then
                      5911862023438232423922360
                    else
                      18680945539072078098116280
              else
                if i<195 then
                  if i<193 then
                    -7745067973756917039796560
                  else
                    if i<194 then
                      14350247247942617307135840
                    else
                      4989275143378348755933000
                else
                  if i<197 then
                    if i<196 then
                      2343396086933658649172280
                    else
                      -15753547497050262229730400
                  else
                    if i<198 then
                      7312970838900755294426160
                    else
                      -15753547497050262229730400
    else
      if i<298 then
        if i<248 then
          if i<223 then
            if i<211 then
              if i<205 then
                if i<202 then
                  if i<200 then
                    -12528559046980932195600360
                  else
                    if i<201 then
                      43628579727748335880560
                    else
                      1806172888179177312795000
                else
                  if i<203 then
                    -17163360608795687576450160
                  else
                    if i<204 then
                      -7383578542245816174744480
                    else
                      -21325092035464507191141240
              else
                if i<208 then
                  if i<206 then
                    -17907550961313521073646080
                  else
                    if i<207 then
                      2343396086933658649172280
                    else
                      -8346775167895391751003480
                else
                  if i<209 then
                    -12528559046980932195600360
                  else
                    if i<210 then
                      3383296816403692142594640
                    else
                      1806172888179177312795000
            else
              if i<217 then
                if i<214 then
                  if i<212 then
                    11682164466964116360995760
                  else
                    if i<213 then
                      -2764552161320930490630120
                    else
                      15506621382809331705850920
                else
                  if i<215 then
                    7312970838900755294426160
                  else
                    if i<216 then
                      11682164466964116360995760
                    else
                      -7383578542245816174744480
              else
                if i<220 then
                  if i<218 then
                    15506621382809331705850920
                  else
                    if i<219 then
                      -17907550961313521073646080
                    else
                      -2764552161320930490630120
                else
                  if i<221 then
                    -21325092035464507191141240
                  else
                    if i<222 then
                      -9926970607000349863800840
                    else
                      -23148261137784480524026200
          else
            if i<235 then
              if i<229 then
                if i<226 then
                  if i<224 then
                    -6203477208336301000107000
                  else
                    if i<225 then
                      -3751218646594746962314680
                    else
                      -23148261137784480524026200
                else
                  if i<227 then
                    6030672636064169535722280
                  else
                    if i<228 then
                      -14896830623486040028439640
                    else
                      -1523781346865733481485960
              else
                if i<232 then
                  if i<230 then
                    -256003847261977597342560
                  else
                    if i<231 then
                      6767043067189032924376080
                    else
                      -909056562642745386269400
                else
                  if i<233 then
                    6767043067189032924376080
                  else
                    if i<234 then
                      7852078245114993888999000
                    else
                      6074035637693435799266880
            else
              if i<241 then
                if i<238 then
                  if i<236 then
                    -3055314987709395691480200
                  else
                    if i<237 then
                      12159386425207422239038200
                    else
                      1293639247504580994337320
                else
                  if i<239 then
                    15165376329414895466762880
                  else
                    if i<240 then
                      15102221529448627896362040
                    else
                      -256003847261977597342560
              else
                if i<244 then
                  if i<242 then
                    7158346395306604591012920
                  else
                    if i<243 then
                      7852078245114993888999000
                    else
                      -232060316644373796699120
                else
                  if i<246 then
                    if i<245 then
                      -3055314987709395691480200
                    else
                      -6131458449571887949116600
                  else
                    if i<247 then
                      747866420060221190809080
                    else
                      -10597172556137579774762400
        else
          if i<273 then
            if i<260 then
              if i<254 then
                if i<251 then
                  if i<249 then
                    -909056562642745386269400
                  else
                    if i<250 then
                      -6131458449571887949116600
                    else
                      1293639247504580994337320
                else
                  if i<252 then
                    -10597172556137579774762400
                  else
                    if i<253 then
                      15102221529448627896362040
                    else
                      747866420060221190809080
              else
                if i<257 then
                  if i<255 then
                    15165376329414895466762880
                  else
                    if i<256 then
                      -7265596679692220600410680
                    else
                      19188518846949185001067800
                else
                  if i<258 then
                    11242357290555730997537880
                  else
                    if i<259 then
                      -172679434007557789952640
                    else
                      19188518846949185001067800
            else
              if i<266 then
                if i<263 then
                  if i<261 then
                    -1536847451810598757349520
                  else
                    if i<262 then
                      9282125139888672974382480
                    else
                      -202017834233808246173520
                else
                  if i<264 then
                    -752061797189726660516880
                  else
                    if i<265 then
                      -1032625083223771059302280
                    else
                      462450440520210172670640
              else
                if i<269 then
                  if i<267 then
                    -1032625083223771059302280
                  else
                    if i<268 then
                      -2079158538077282231289720
                    else
                      -6226737908194929176971920
                else
                  if i<271 then
                    if i<270 then
                      1538308437142263380914320
                    else
                      -5877002906605914013410480
                  else
                    if i<272 then
                      -3054247735305712548002400
                    else
                      -7311608498380017244172760
          else
            if i<285 then
              if i<279 then
                if i<276 then
                  if i<274 then
                    -8697738291270676824496320
                  else
                    if i<275 then
                      -752061797189726660516880
                    else
                      -3293432959559962387208040
                else
                  if i<277 then
                    -2079158538077282231289720
                  else
                    if i<278 then
                      -782474916406199280264000
                    else
                      1538308437142263380914320
              else
                if i<282 then
                  if i<280 then
                    3738876924248069366763000
                  else
                    if i<281 then
                      475778135470420059076800
                    else
                      3885892303070348009679240
                else
                  if i<283 then
                    462450440520210172670640
                  else
                    if i<284 then
                      3738876924248069366763000
                    else
                      -3054247735305712548002400
            else
              if i<291 then
                if i<288 then
                  if i<286 then
                    3885892303070348009679240
                  else
                    if i<287 then
                      -8697738291270676824496320
                    else
                      475778135470420059076800
                else
                  if i<289 then
                    -7311608498380017244172760
                  else
                    if i<290 then
                      11183144048129017098454320
                    else
                      -11706392123420974841501640
              else
                if i<294 then
                  if i<292 then
                    -11175974303888736114973200
                  else
                    if i<293 then
                      2038149414739325231744400
                    else
                      -11706392123420974841501640
                else
                  if i<296 then
                    if i<295 then
                      -1777932500086317300125400
                    else
                      -3179881410475929907587840
                  else
                    if i<297 then
                      192724571903024913832080
                    else
                      495547671630681494664840
      else
        if i<348 then
          if i<323 then
            if i<310 then
              if i<304 then
                if i<301 then
                  if i<299 then
                    -21566324183973287518800
                  else
                    if i<300 then
                      -572251938679947655649520
                    else
                      -21566324183973287518800
                else
                  if i<302 then
                    153662084858783297356560
                  else
                    if i<303 then
                      2201937465095217891601560
                    else
                      -91844136073236686139000
              else
                if i<307 then
                  if i<305 then
                    1523179801036094921319600
                  else
                    if i<306 then
                      2015169022191676071520800
                    else
                      2279299942206213258051720
                else
                  if i<308 then
                    3263399771838244820341560
                  else
                    if i<309 then
                      495547671630681494664840
                    else
                      981324718733445855448680
            else
              if i<316 then
                if i<313 then
                  if i<311 then
                    153662084858783297356560
                  else
                    if i<312 then
                      320539633547727506192280
                    else
                      -91844136073236686139000
                else
                  if i<314 then
                    -2760551800678636191667440
                  else
                    if i<315 then
                      -384789291499582597948320
                    else
                      -421563351987452363368680
              else
                if i<319 then
                  if i<317 then
                    -572251938679947655649520
                  else
                    if i<318 then
                      -2760551800678636191667440
                    else
                      2015169022191676071520800
                else
                  if i<321 then
                    if i<320 then
                      -421563351987452363368680
                    else
                      3263399771838244820341560
                  else
                    if i<322 then
                      -384789291499582597948320
                    else
                      2279299942206213258051720
          else
            if i<335 then
              if i<329 then
                if i<326 then
                  if i<324 then
                    -7530039464185041494450760
                  else
                    if i<325 then
                      5527804338844757266096800
                    else
                      6873132262217819929170840
                else
                  if i<327 then
                    -1601755326160236609321960
                  else
                    if i<328 then
                      5527804338844757266096800
                    else
                      1662458599594977453949680
              else
                if i<332 then
                  if i<330 then
                    826494596280818679254040
                  else
                    if i<331 then
                      -22373706669993517358520
                    else
                      -87296496391416088937160
                else
                  if i<333 then
                    13944957209832588259320
                  else
                    if i<334 then
                      122389107960750000650280
                    else
                      13944957209832588259320
            else
              if i<341 then
                if i<338 then
                  if i<336 then
                    37367199581308514877960
                  else
                    if i<337 then
                      -329918823023085682986600
                    else
                      -101615653682988203959200
                else
                  if i<339 then
                    -170086896190435394930760
                  else
                    if i<340 then
                      -429728748510796281466920
                    else
                      -418396317556750311738960
              else
                if i<344 then
                  if i<342 then
                    -674436184378036160240160
                  else
                    if i<343 then
                      -87296496391416088937160
                    else
                      -176054604478648213958640
                else
                  if i<346 then
                    if i<345 then
                      37367199581308514877960
                    else
                      -43149760540013777569920
                  else
                    if i<347 then
                      -101615653682988203959200
                    else
                      921502422555347852299080
        else
          if i<373 then
            if i<360 then
              if i<354 then
                if i<351 then
                  if i<349 then
                    97326133659465229438920
                  else
                    if i<350 then
                      -195853237607134081414440
                    else
                      122389107960750000650280
                else
                  if i<352 then
                    921502422555347852299080
                  else
                    if i<353 then
                      -429728748510796281466920
                    else
                      -195853237607134081414440
              else
                if i<357 then
                  if i<355 then
                    -674436184378036160240160
                  else
                    if i<356 then
                      97326133659465229438920
                    else
                      -418396317556750311738960
                else
                  if i<358 then
                    3453548781116771024688000
                  else
                    if i<359 then
                      -1821926600709302497770360
                    else
                      -2260737413989759450746000
            else
              if i<366 then
                if i<363 then
                  if i<361 then
                    559717879091562041170320
                  else
                    if i<362 then
                      -1821926600709302497770360
                    else
                      -499288396789294405773480
                else
                  if i<364 then
                    -387808010381807696280600
                  else
                    if i<365 then
                      5314774047076869495120
                    else
                      9972467358541458891120
              else
                if i<369 then
                  if i<367 then
                    13804273588720750415280
                  else
                    if i<368 then
                      7444858099362955951680
                    else
                      8830169227971665814240
                else
                  if i<371 then
                    if i<370 then
                      30259515477012136955640
                    else
                      59602136721797401051320
                  else
                    if i<372 then
                      18799532221988132695080
                    else
                      5314774047076869495120
          else
            if i<385 then
              if i<379 then
                if i<376 then
                  if i<374 then
                    5594574775488342003360
                  else
                    if i<375 then
                      13804273588720750415280
                    else
                      -126509110190300809651680
                else
                  if i<377 then
                    -11596686929352950705280
                  else
                    if i<378 then
                      41039098302174018326280
                    else
                      -126509110190300809651680
              else
                if i<382 then
                  if i<380 then
                    8830169227971665814240
                  else
                    if i<381 then
                      41039098302174018326280
                    else
                      59602136721797401051320
                else
                  if i<383 then
                    -11596686929352950705280
                  else
                    if i<384 then
                      30259515477012136955640
                    else
                      -659425524382189819013760
            else
              if i<391 then
                if i<388 then
                  if i<386 then
                    341230189012796793429720
                  else
                    if i<387 then
                      316869315823082331068760
                    else
                      -87408582083950140533520
                else
                  if i<389 then
                    341230189012796793429720
                  else
                    if i<390 then
                      59394420671244657878880
                    else
                      127450822442584805924760
              else
                if i<394 then
                  if i<392 then
                    43735630973157883960200
                  else
                    if i<393 then
                      -27947038468213795170240
                    else
                      -9561517562750704911360
                else
                  if i<396 then
                    if i<395 then
                      11479738768290881688600
                    else
                      -27947038468213795170240
                  else
                    if i<397 then
                      -7320343483489170574440
                    else
                      -10950996306014261176680
  else 0

end WernerNPT.Tabia
