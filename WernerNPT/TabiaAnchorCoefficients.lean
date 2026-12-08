import WernerNPT.TabiaQutritDiagrams

namespace WernerNPT.Tabia

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Binary lookup for the common-denominator anchor coefficients. -/
def tabiaAnchorCoefficientFast (i : ℕ) : ℤ :=
  if i < 398 then
    if i < 199 then
      if i < 99 then
        if i < 49 then
          if i < 24 then
            if i < 12 then
              if i < 6 then
                if i < 3 then
                  if i < 1 then
                    -603751484690968
                  else
                    if i < 2 then
                      41869570700516
                    else
                      1307305478110832
                else
                  if i < 4 then
                    -175275723334280
                  else
                    if i < 5 then
                      1434299757007676
                    else
                      49727192830950
              else
                if i < 9 then
                  if i < 7 then
                    -2064694560355701
                  else
                    if i < 8 then
                      108847473494760
                    else
                      157937366026440
                else
                  if i < 10 then
                    -37116254298162
                  else
                    if i < 11 then
                      53629058803320
                    else
                      -85124708196328
            else
              if i < 18 then
                if i < 15 then
                  if i < 13 then
                    -74626863938901
                  else
                    if i < 14 then
                      43300045708920
                    else
                      -96950123590320
                else
                  if i < 16 then
                    105930070646400
                  else
                    if i < 17 then
                      58544651004840
                    else
                      66249829605960
              else
                if i < 21 then
                  if i < 19 then
                    -175275723334280
                  else
                    if i < 20 then
                      -56156861924202
                    else
                      56938518917280
                else
                  if i < 22 then
                    55235190890880
                  else
                    if i < 23 then
                      85290437232000
                    else
                      -64674418568760
          else
            if i < 36 then
              if i < 30 then
                if i < 27 then
                  if i < 25 then
                    62489771384040
                  else
                    if i < 26 then
                      -756042633506160
                    else
                      1634921327959920
                else
                  if i < 28 then
                    -2992586029753320
                  else
                    if i < 29 then
                      -1410660342491400
                    else
                      -3149241595620120
              else
                if i < 33 then
                  if i < 31 then
                    -1346703192034200
                  else
                    if i < 32 then
                      6735747161903760
                    else
                      -216363923095320
                else
                  if i < 34 then
                    -694097406802800
                  else
                    if i < 35 then
                      1731873576593160
                    else
                      493311813714720
            else
              if i < 42 then
                if i < 39 then
                  if i < 37 then
                    -870127636538160
                  else
                    if i < 38 then
                      1791576893826720
                    else
                      361543400258040
                else
                  if i < 40 then
                    -1952475078153600
                  else
                    if i < 41 then
                      -270733840977600
                    else
                      74221566859440
              else
                if i < 45 then
                  if i < 43 then
                    9261616323960
                  else
                    if i < 44 then
                      132509379922920
                    else
                      -409787533995840
                else
                  if i < 47 then
                    if i < 46 then
                      -1410660342491400
                    else
                      -391673678235840
                  else
                    if i < 48 then
                      2132808871152960
                    else
                      119331160308360
        else
          if i < 74 then
            if i < 61 then
              if i < 55 then
                if i < 52 then
                  if i < 50 then
                    -705585438918360
                  else
                    if i < 51 then
                      -32032817696880
                    else
                      -35806880589480
                else
                  if i < 53 then
                    90390999338640
                  else
                    if i < 54 then
                      24908378334840
                    else
                      -451757884097520
              else
                if i < 58 then
                  if i < 56 then
                    318913021987560
                  else
                    if i < 57 then
                      648099787575240
                    else
                      -301060537137360
                else
                  if i < 59 then
                    10785744371722320
                  else
                    if i < 60 then
                      -7780943635985520
                    else
                      -5132165285847600
            else
              if i < 67 then
                if i < 64 then
                  if i < 62 then
                    9353657006694000
                  else
                    if i < 63 then
                      -7544821532288040
                    else
                      11595709482116760
                else
                  if i < 65 then
                    1160228342473200
                  else
                    if i < 66 then
                      -2129366413334160
                    else
                      300536295499440
              else
                if i < 70 then
                  if i < 68 then
                    -12881883377202840
                  else
                    if i < 69 then
                      -48058755905160
                    else
                      2799123298171200
                else
                  if i < 72 then
                    if i < 71 then
                      -5368287389545080
                    else
                      -1239748222592880
                  else
                    if i < 73 then
                      9286436989589760
                    else
                      3520942550765640
          else
            if i < 86 then
              if i < 80 then
                if i < 77 then
                  if i < 75 then
                    -2650919191240320
                  else
                    if i < 76 then
                      1883124280477440
                    else
                      -1981883173430160
                else
                  if i < 78 then
                    -1106353850762160
                  else
                    if i < 79 then
                      9353657006694000
                    else
                      461664589866480
              else
                if i < 83 then
                  if i < 81 then
                    -11460423686591880
                  else
                    if i < 82 then
                      -542272611600720
                    else
                      2994380813544120
                else
                  if i < 84 then
                    -2177140688803080
                  else
                    if i < 85 then
                      -612139995066600
                    else
                      -994506350717880
            else
              if i < 92 then
                if i < 89 then
                  if i < 87 then
                    -958984982996040
                  else
                    if i < 88 then
                      571878643616280
                    else
                      3293325667391760
                else
                  if i < 90 then
                    267238551860280
                  else
                    if i < 91 then
                      -2376852980622120
                    else
                      1693909628611200
              else
                if i < 95 then
                  if i < 93 then
                    -22907209255290360
                  else
                    if i < 94 then
                      4531545446107680
                    else
                      25569716558906520
                else
                  if i < 97 then
                    if i < 96 then
                      -10613946186403560
                    else
                      26434013158032480
                  else
                    if i < 98 then
                      -25824818497678200
                    else
                      -23269639630156920
      else
        if i < 149 then
          if i < 124 then
            if i < 111 then
              if i < 105 then
                if i < 102 then
                  if i < 100 then
                    9229872291920280
                  else
                    if i < 101 then
                      1809660156103800
                    else
                      26541722320233120
                else
                  if i < 103 then
                    -4129086876314400
                  else
                    if i < 104 then
                      -4738243693823640
                    else
                      3667248846981720
              else
                if i < 108 then
                  if i < 106 then
                    10784524362491880
                  else
                    if i < 107 then
                      -17915566602613680
                    else
                      -7821624014404200
                else
                  if i < 109 then
                    9874443720501360
                  else
                    if i < 110 then
                      -11596833484956720
                    else
                      1702360967186880
            else
              if i < 117 then
                if i < 114 then
                  if i < 112 then
                    4439041437350520
                  else
                    if i < 113 then
                      -10613946186403560
                    else
                      -5498445500828280
                else
                  if i < 115 then
                    20443334336104680
                  else
                    if i < 116 then
                      4157720770563360
                    else
                      -6883673177581200
              else
                if i < 120 then
                  if i < 118 then
                    3847790450944440
                  else
                    if i < 119 then
                      -3847766209527240
                    else
                      10251892747015920
                else
                  if i < 122 then
                    if i < 121 then
                      3029359345412400
                    else
                      -2729070279215280
                  else
                    if i < 123 then
                      -5536260209319840
                    else
                      -3541716286388280
          else
            if i < 136 then
              if i < 130 then
                if i < 127 then
                  if i < 125 then
                    6863121930384720
                  else
                    if i < 126 then
                      -6933267204743880
                    else
                      8583692002245360
                else
                  if i < 128 then
                    1224759833977680
                  else
                    if i < 129 then
                      -26269393508598240
                    else
                      5423880209267520
              else
                if i < 133 then
                  if i < 131 then
                    -34951745260832400
                  else
                    if i < 132 then
                      32368857913271880
                    else
                      31434800377780800
                else
                  if i < 134 then
                    -20405564129190240
                  else
                    if i < 135 then
                      -315939195051480
                    else
                      -23091388183183320
            else
              if i < 142 then
                if i < 139 then
                  if i < 137 then
                    14427474451790400
                  else
                    if i < 138 then
                      1392650100681840
                    else
                      9907111586211840
                else
                  if i < 140 then
                    -11932471259949240
                  else
                    if i < 141 then
                      16927950500861400
                    else
                      7807751779267440
              else
                if i < 145 then
                  if i < 143 then
                    -19258108167097800
                  else
                    if i < 144 then
                      18364283833175280
                    else
                      6268540704065640
                else
                  if i < 147 then
                    if i < 146 then
                      -15627274863880680
                    else
                      5423880209267520
                  else
                    if i < 148 then
                      14834343344380560
                    else
                      -19561447694388600
        else
          if i < 174 then
            if i < 161 then
              if i < 155 then
                if i < 152 then
                  if i < 150 then
                    -10423090193836320
                  else
                    if i < 151 then
                      8837226008170560
                    else
                      -1176035203423080
                else
                  if i < 153 then
                    9223289781746040
                  else
                    if i < 154 then
                      -24412997464095240
                    else
                      -6045214585410000
              else
                if i < 158 then
                  if i < 156 then
                    7506114609913920
                  else
                    if i < 157 then
                      890890811450640
                    else
                      6536156117170680
                else
                  if i < 159 then
                    -13241869804243080
                  else
                    if i < 160 then
                      14735552438847240
                    else
                      3319970735881800
            else
              if i < 167 then
                if i < 164 then
                  if i < 162 then
                    -7769476061507160
                  else
                    if i < 163 then
                      17024192410385160
                    else
                      4787752796746920
                else
                  if i < 165 then
                    15001978270439160
                  else
                    if i < 166 then
                      -42218951959384200
                    else
                      -597830442889680
              else
                if i < 170 then
                  if i < 168 then
                    22432716659873520
                  else
                    if i < 169 then
                      -7009858375359840
                    else
                      25031812442757120
                else
                  if i < 172 then
                    if i < 171 then
                      -20214421590963600
                    else
                      2354541738428880
                  else
                    if i < 173 then
                      -5747261921561160
                    else
                      9903440320333560
          else
            if i < 186 then
              if i < 180 then
                if i < 177 then
                  if i < 175 then
                    -23139826045376040
                  else
                    if i < 176 then
                      -4080966812002080
                    else
                      22892848175237040
                else
                  if i < 178 then
                    -21944119772615040
                  else
                    if i < 179 then
                      -17019609788661480
                    else
                      28132408660356000
              else
                if i < 183 then
                  if i < 181 then
                    4787752796746920
                  else
                    if i < 182 then
                      -5355364342287960
                    else
                      8443057012430040
                else
                  if i < 184 then
                    20906959206893760
                  else
                    if i < 185 then
                      -6985033090275240
                    else
                      -7680034959957360
            else
              if i < 192 then
                if i < 189 then
                  if i < 187 then
                    -12988972137501360
                  else
                    if i < 188 then
                      25651310165240760
                    else
                      6484540832209440
                else
                  if i < 190 then
                    -10923690499722000
                  else
                    if i < 191 then
                      10591831631941560
                    else
                      -19069013252409120
              else
                if i < 195 then
                  if i < 193 then
                    19640378903024880
                  else
                    if i < 194 then
                      -23862793898623680
                    else
                      -10881450891150840
                else
                  if i < 197 then
                    if i < 196 then
                      -4795104137864040
                    else
                      -777222517911840
                  else
                    if i < 198 then
                      6781731161325120
                    else
                      -13663380241110600
    else
      if i < 298 then
        if i < 248 then
          if i < 223 then
            if i < 211 then
              if i < 205 then
                if i < 202 then
                  if i < 200 then
                    32894350451922960
                  else
                    if i < 201 then
                      -6950341962443880
                    else
                      -19189201821950160
                else
                  if i < 203 then
                    12485891822924520
                  else
                    if i < 204 then
                      -19677416121122760
                    else
                      22785290824416120
              else
                if i < 208 then
                  if i < 206 then
                    -8566232142948480
                  else
                    if i < 207 then
                      8091053585334720
                    else
                      3070861809855840
                else
                  if i < 209 then
                    21516270503527800
                  else
                    if i < 210 then
                      -1147827426585840
                    else
                      -27191721385548720
            else
              if i < 217 then
                if i < 214 then
                  if i < 212 then
                    6174945064688400
                  else
                    if i < 213 then
                      20559758367428280
                    else
                      -26712942372796680
                else
                  if i < 215 then
                    6781731161325120
                  else
                    if i < 216 then
                      7102283403295080
                    else
                      -20604754459729440
              else
                if i < 220 then
                  if i < 218 then
                    -21205215061790760
                  else
                    if i < 219 then
                      2473492049028000
                    else
                      9520034175451800
                else
                  if i < 221 then
                    17277563513410200
                  else
                    if i < 222 then
                      -28233354818148480
                    else
                      -8727703613188560
          else
            if i < 235 then
              if i < 229 then
                if i < 226 then
                  if i < 224 then
                    17122330735670160
                  else
                    if i < 225 then
                      -11954147073588720
                    else
                      18784259454280320
                else
                  if i < 227 then
                    -20975178629124720
                  else
                    if i < 228 then
                      26324688379789800
                    else
                      4130923465829160
              else
                if i < 232 then
                  if i < 230 then
                    313884304133400
                  else
                    if i < 231 then
                      2182268235026880
                    else
                      -1421887594687560
                else
                  if i < 233 then
                    8427353990655600
                  else
                    if i < 234 then
                      -21301259173314120
                    else
                      2404704372950880
            else
              if i < 241 then
                if i < 238 then
                  if i < 236 then
                    9766401369444720
                  else
                    if i < 237 then
                      -8518506625629000
                    else
                      19116679701679560
                else
                  if i < 239 then
                    -14541403323807360
                  else
                    if i < 240 then
                      7351311263095800
                    else
                      -5931201451495320
              else
                if i < 244 then
                  if i < 242 then
                    1109641658285160
                  else
                    if i < 243 then
                      -16667102126755080
                    else
                      7263978990067800
                else
                  if i < 246 then
                    if i < 245 then
                      20589787733434920
                    else
                      -3105645149126520
                  else
                    if i < 247 then
                      -17726764466370960
                    else
                      10958853131226000
        else
          if i < 273 then
            if i < 260 then
              if i < 254 then
                if i < 251 then
                  if i < 249 then
                    -1421887594687560
                  else
                    if i < 250 then
                      -2497674597097680
                    else
                      18508709149650720
                else
                  if i < 252 then
                    16228480920331680
                  else
                    if i < 253 then
                      -582426494329680
                    else
                      -9793026708945480
              else
                if i < 257 then
                  if i < 255 then
                    -19811031112913040
                  else
                    if i < 256 then
                      16654953712236840
                    else
                      4500250438483800
                else
                  if i < 258 then
                    -15037294515483240
                  else
                    if i < 259 then
                      9502912021763160
                    else
                      -8571431468920320
            else
              if i < 266 then
                if i < 263 then
                  if i < 261 then
                    14929920939253320
                  else
                    if i < 262 then
                      -20473743813442920
                    else
                      -9589857346349280
                else
                  if i < 264 then
                    -3203533171959120
                  else
                    if i < 265 then
                      9366615190492560
                    else
                      2003215163269320
              else
                if i < 269 then
                  if i < 267 then
                    -8907486517369440
                  else
                    if i < 268 then
                      5278709062186560
                    else
                      6848022066926040
                else
                  if i < 271 then
                    if i < 270 then
                      -6018245022469680
                    else
                      2024715467174400
                  else
                    if i < 272 then
                      -2504595597383880
                    else
                      8340848584548480
          else
            if i < 285 then
              if i < 279 then
                if i < 276 then
                  if i < 274 then
                    -5453541774200520
                  else
                    if i < 275 then
                      15070568535902880
                    else
                      3344585581537200
                else
                  if i < 277 then
                    -200382265923840
                  else
                    if i < 278 then
                      -8097392839536000
                    else
                      -14911761600295560
              else
                if i < 282 then
                  if i < 280 then
                    -6322880606122080
                  else
                    if i < 281 then
                      12478666154474520
                    else
                      515285406515880
                else
                  if i < 283 then
                    2003215163269320
                  else
                    if i < 284 then
                      5883485161193640
                    else
                      -14710961364699600
            else
              if i < 291 then
                if i < 288 then
                  if i < 286 then
                    -5033053392887520
                  else
                    if i < 287 then
                      1522140081822360
                    else
                      5502984298451640
                else
                  if i < 289 then
                    13889187383951880
                  else
                    if i < 290 then
                      -12071015525008440
                    else
                      -2504066628903840
              else
                if i < 294 then
                  if i < 292 then
                    8882524034223840
                  else
                    if i < 293 then
                      -5917385072518920
                    else
                      -2826934977386520
                else
                  if i < 296 then
                    if i < 295 then
                      -5682948366775680
                    else
                      10124864314765200
                  else
                    if i < 297 then
                      3757108649013720
                    else
                      -814059192066120
      else
        if i < 348 then
          if i < 323 then
            if i < 310 then
              if i < 304 then
                if i < 301 then
                  if i < 299 then
                    -2455726025352600
                  else
                    if i < 300 then
                      2257504663934520
                    else
                      799803896771880
                else
                  if i < 302 then
                    -3135296419655400
                  else
                    if i < 303 then
                      213410677760280
                    else
                      681385426001280
              else
                if i < 307 then
                  if i < 305 then
                    989328961661040
                  else
                    if i < 306 then
                      2222811838447200
                    else
                      -998803895969880
                else
                  if i < 308 then
                    -109023423949440
                  else
                    if i < 309 then
                      -4069589114190600
                    else
                      1671267704226120
            else
              if i < 316 then
                if i < 313 then
                  if i < 311 then
                    -5742135569210040
                  else
                    if i < 312 then
                      4357981778950800
                    else
                      7589403097436160
                else
                  if i < 314 then
                    1671413201738280
                  else
                    if i < 315 then
                      -6629532430280760
                    else
                      -1839990202170120
              else
                if i < 319 then
                  if i < 317 then
                    2257504663934520
                  else
                    if i < 318 then
                      1887716896065000
                    else
                      2006508144120480
                else
                  if i < 321 then
                    if i < 320 then
                      2227012434967320
                    else
                      -2272263447373920
                  else
                    if i < 322 then
                      -4466292406856280
                    else
                      -5065806533107320
          else
            if i < 335 then
              if i < 329 then
                if i < 326 then
                  if i < 324 then
                    -1440132016443120
                  else
                    if i < 325 then
                      -1003952091182040
                    else
                      459440270649360
                else
                  if i < 327 then
                    6544165708080000
                  else
                    if i < 328 then
                      1488366629109360
                    else
                      373501264336200
              else
                if i < 332 then
                  if i < 330 then
                    -3742945098492600
                  else
                    if i < 331 then
                      -581102357996160
                    else
                      242658803106720
                else
                  if i < 333 then
                    799295974036560
                  else
                    if i < 334 then
                      -71487634818600
                    else
                      81014317544160
            else
              if i < 341 then
                if i < 338 then
                  if i < 336 then
                    1002926719955160
                  else
                    if i < 337 then
                      -495473453354880
                    else
                      -795937169827800
                else
                  if i < 339 then
                    494351895557520
                  else
                    if i < 340 then
                      400488987618720
                    else
                      997953686369640
              else
                if i < 344 then
                  if i < 342 then
                    -519747849981360
                  else
                    if i < 343 then
                      960940459599120
                    else
                      -679243476071160
                else
                  if i < 346 then
                    if i < 345 then
                      -2835107368493400
                    else
                      11496562557480
                  else
                    if i < 347 then
                      1892758218951600
                    else
                      -2687970142657800
        else
          if i < 373 then
            if i < 360 then
              if i < 354 then
                if i < 351 then
                  if i < 349 then
                    1044322400361240
                  else
                    if i < 350 then
                      1933836259314960
                    else
                      -71487634818600
                else
                  if i < 352 then
                    -217133820703800
                  else
                    if i < 353 then
                      -2070347334335280
                    else
                      732156041897280
              else
                if i < 357 then
                  if i < 355 then
                    122556572938800
                  else
                    if i < 356 then
                      402017977441080
                    else
                      2199633903787320
                else
                  if i < 358 then
                    757400277914280
                  else
                    if i < 359 then
                      -1264652452823760
                    else
                      -161569629421200
            else
              if i < 366 then
                if i < 363 then
                  if i < 361 then
                    -1597960838433960
                  else
                    if i < 362 then
                      -1451807342425440
                    else
                      407615689320840
                else
                  if i < 364 then
                    1220304721315680
                  else
                    if i < 365 then
                      3713935451826600
                    else
                      -3652462682308440
              else
                if i < 369 then
                  if i < 367 then
                    -3738695796795960
                  else
                    if i < 368 then
                      3668623714796040
                    else
                      48723591997080
                else
                  if i < 371 then
                    if i < 370 then
                      3764529028260000
                    else
                      -3774131247126240
                  else
                    if i < 372 then
                      -3663005418792720
                    else
                      -43382305320714360
          else
            if i < 385 then
              if i < 379 then
                if i < 376 then
                  if i < 374 then
                    3693754652908320
                  else
                    if i < 375 then
                      43797034653011640
                    else
                      -185620452577560
                else
                  if i < 377 then
                    -3777399295389720
                  else
                    if i < 378 then
                      3884773132520280
                    else
                      169642831077720
              else
                if i < 382 then
                  if i < 380 then
                    -306539691658200
                  else
                    if i < 381 then
                      3751654272846480
                    else
                      -3692361919165920
                else
                  if i < 383 then
                    -3859168623350040
                  else
                    if i < 384 then
                      3897647887933800
                    else
                      -696732550473960
            else
              if i < 391 then
                if i < 388 then
                  if i < 386 then
                    -907968178877760
                  else
                    if i < 387 then
                      868297336746840
                    else
                      1019906596668960
                else
                  if i < 389 then
                    -443219519302560
                  else
                    if i < 390 then
                      3046940505128520
                    else
                      -2945756516943240
              else
                if i < 394 then
                  if i < 392 then
                    -14198715531000
                  else
                    if i < 393 then
                      -6831948798675000
                    else
                      3753838974805920
                else
                  if i < 396 then
                    if i < 395 then
                      3751629061340160
                    else
                      -3742659208688400
                  else
                    if i < 397 then
                      -3745362202742160
                    else
                      6829061610210840
  else 0

/-- The cached integer is exactly the sum of the two published numerators. -/
theorem tabia_anchor_coefficient_fast_eq :
    ∀ i : TabiaDiagram, tabiaAnchorCoefficientFast i.val =
      tabiaDefectNumerator i + tabiaCrossNumerator i := by decide +kernel

end WernerNPT.Tabia
