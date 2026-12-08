import WernerNPT.TabiaReplayCase1Batch0
import WernerNPT.TabiaReplayCase1Batch1
import WernerNPT.TabiaReplayCase1Batch2
import WernerNPT.TabiaReplayCase1Batch3
import WernerNPT.TabiaReplayCase1Batch4
import WernerNPT.TabiaReplayCase1Batch5
import WernerNPT.TabiaReplayCase1Batch6
import WernerNPT.TabiaReplayCase1Batch7
import WernerNPT.TabiaReplayCase1Batch8
import WernerNPT.TabiaReplayCase1Batch9
import WernerNPT.TabiaReplayCase1Batch10
import WernerNPT.TabiaReplayCase1Batch11
import WernerNPT.TabiaReplayCase1Batch12
import WernerNPT.TabiaReplayCase1Batch13
import WernerNPT.TabiaReplayCase1Batch14
import WernerNPT.TabiaReplayCase1Batch15
import WernerNPT.TabiaReplayCase1Batch16
import WernerNPT.TabiaReplayCase1Batch17
import WernerNPT.TabiaReplayCase1Batch18
import WernerNPT.TabiaReplayCase1Batch19
import WernerNPT.TabiaReplayCase1Batch20
import WernerNPT.TabiaReplayCase1Batch21
import WernerNPT.TabiaReplayCase1Batch22
import WernerNPT.TabiaReplayCase1Batch23
import WernerNPT.TabiaReplayCase1Batch24
import WernerNPT.TabiaReplayCase1Batch25
import WernerNPT.TabiaReplayCase1Batch26
import WernerNPT.TabiaReplayCase1Batch27
import WernerNPT.TabiaReplayCase1Batch28
import WernerNPT.TabiaReplayCase1Batch29
import WernerNPT.TabiaReplayCase1Batch30
import WernerNPT.TabiaReplayCase1Batch31
import WernerNPT.TabiaReplayCase1Batch32
import WernerNPT.TabiaReplayCase1Batch33
import WernerNPT.TabiaReplayCase1Batch34
import WernerNPT.TabiaReplayCase1Batch35
import WernerNPT.TabiaReplayCase1Batch36
import WernerNPT.TabiaReplayCase1Batch37
import WernerNPT.TabiaReplayCase1Batch38
import WernerNPT.TabiaReplayCase1Batch39
import WernerNPT.TabiaReplayCase1Batch40
import WernerNPT.TabiaReplayCase1Batch41
import WernerNPT.TabiaReplayCase1Batch42
import WernerNPT.TabiaReplayCase1Batch43
import WernerNPT.TabiaReplayCase1Batch44
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

def tabiaReplayCase1Middle (b : Fin 45) : Matrix (Fin 32) (Fin 1432) ℤ :=
  ![
  tabiaReplayCase1Middle0,
  tabiaReplayCase1Middle1,
  tabiaReplayCase1Middle2,
  tabiaReplayCase1Middle3,
  tabiaReplayCase1Middle4,
  tabiaReplayCase1Middle5,
  tabiaReplayCase1Middle6,
  tabiaReplayCase1Middle7,
  tabiaReplayCase1Middle8,
  tabiaReplayCase1Middle9,
  tabiaReplayCase1Middle10,
  tabiaReplayCase1Middle11,
  tabiaReplayCase1Middle12,
  tabiaReplayCase1Middle13,
  tabiaReplayCase1Middle14,
  tabiaReplayCase1Middle15,
  tabiaReplayCase1Middle16,
  tabiaReplayCase1Middle17,
  tabiaReplayCase1Middle18,
  tabiaReplayCase1Middle19,
  tabiaReplayCase1Middle20,
  tabiaReplayCase1Middle21,
  tabiaReplayCase1Middle22,
  tabiaReplayCase1Middle23,
  tabiaReplayCase1Middle24,
  tabiaReplayCase1Middle25,
  tabiaReplayCase1Middle26,
  tabiaReplayCase1Middle27,
  tabiaReplayCase1Middle28,
  tabiaReplayCase1Middle29,
  tabiaReplayCase1Middle30,
  tabiaReplayCase1Middle31,
  tabiaReplayCase1Middle32,
  tabiaReplayCase1Middle33,
  tabiaReplayCase1Middle34,
  tabiaReplayCase1Middle35,
  tabiaReplayCase1Middle36,
  tabiaReplayCase1Middle37,
  tabiaReplayCase1Middle38,
  tabiaReplayCase1Middle39,
  tabiaReplayCase1Middle40,
  tabiaReplayCase1Middle41,
  tabiaReplayCase1Middle42,
  tabiaReplayCase1Middle43,
  tabiaReplayCase1Middle44
  ] b

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem tabia_replay_case_1_all_batches (b : Fin 45) :
    tabiaCongruenceRowsCheck tabiaReplayCase1Change tabiaReplayCase1Rounded
      (tabiaBalancedBatchRow b) (tabiaReplayCase1Middle b) = true := by
  fin_cases b
  · exact tabia_replay_case_1_batch_0
  · exact tabia_replay_case_1_batch_1
  · exact tabia_replay_case_1_batch_2
  · exact tabia_replay_case_1_batch_3
  · exact tabia_replay_case_1_batch_4
  · exact tabia_replay_case_1_batch_5
  · exact tabia_replay_case_1_batch_6
  · exact tabia_replay_case_1_batch_7
  · exact tabia_replay_case_1_batch_8
  · exact tabia_replay_case_1_batch_9
  · exact tabia_replay_case_1_batch_10
  · exact tabia_replay_case_1_batch_11
  · exact tabia_replay_case_1_batch_12
  · exact tabia_replay_case_1_batch_13
  · exact tabia_replay_case_1_batch_14
  · exact tabia_replay_case_1_batch_15
  · exact tabia_replay_case_1_batch_16
  · exact tabia_replay_case_1_batch_17
  · exact tabia_replay_case_1_batch_18
  · exact tabia_replay_case_1_batch_19
  · exact tabia_replay_case_1_batch_20
  · exact tabia_replay_case_1_batch_21
  · exact tabia_replay_case_1_batch_22
  · exact tabia_replay_case_1_batch_23
  · exact tabia_replay_case_1_batch_24
  · exact tabia_replay_case_1_batch_25
  · exact tabia_replay_case_1_batch_26
  · exact tabia_replay_case_1_batch_27
  · exact tabia_replay_case_1_batch_28
  · exact tabia_replay_case_1_batch_29
  · exact tabia_replay_case_1_batch_30
  · exact tabia_replay_case_1_batch_31
  · exact tabia_replay_case_1_batch_32
  · exact tabia_replay_case_1_batch_33
  · exact tabia_replay_case_1_batch_34
  · exact tabia_replay_case_1_batch_35
  · exact tabia_replay_case_1_batch_36
  · exact tabia_replay_case_1_batch_37
  · exact tabia_replay_case_1_batch_38
  · exact tabia_replay_case_1_batch_39
  · exact tabia_replay_case_1_batch_40
  · exact tabia_replay_case_1_batch_41
  · exact tabia_replay_case_1_batch_42
  · exact tabia_replay_case_1_batch_43
  · exact tabia_replay_case_1_batch_44

theorem tabia_replay_case_1_margin (i : Fin 1432) :
    let W := tabiaReplayCase1Change
    let X := W*tabiaReplayCase1Rounded*Wᵀ
    2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥ (∑ t, |W i t|)*(∑ j, ∑ t, |W j t|) :=
  tabia_congruence_margin_of_cover tabiaReplayCase1Change tabiaReplayCase1Rounded
    (fun _ => 32) tabiaBalancedBatchRow tabiaReplayCase1Middle
    tabia_replay_case_1_all_batches tabia_balanced_batch_row_cover i

end WernerNPT.Tabia
