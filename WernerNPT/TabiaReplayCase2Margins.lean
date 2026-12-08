import WernerNPT.TabiaReplayCase2Batch0
import WernerNPT.TabiaReplayCase2Batch1
import WernerNPT.TabiaReplayCase2Batch2
import WernerNPT.TabiaReplayCase2Batch3
import WernerNPT.TabiaReplayCase2Batch4
import WernerNPT.TabiaReplayCase2Batch5
import WernerNPT.TabiaReplayCase2Batch6
import WernerNPT.TabiaReplayCase2Batch7
import WernerNPT.TabiaReplayCase2Batch8
import WernerNPT.TabiaReplayCase2Batch9
import WernerNPT.TabiaReplayCase2Batch10
import WernerNPT.TabiaReplayCase2Batch11
import WernerNPT.TabiaReplayCase2Batch12
import WernerNPT.TabiaReplayCase2Batch13
import WernerNPT.TabiaReplayCase2Batch14
import WernerNPT.TabiaReplayCase2Batch15
import WernerNPT.TabiaReplayCase2Batch16
import WernerNPT.TabiaReplayCase2Batch17
import WernerNPT.TabiaReplayCase2Batch18
import WernerNPT.TabiaReplayCase2Batch19
import WernerNPT.TabiaReplayCase2Batch20
import WernerNPT.TabiaReplayCase2Batch21
import WernerNPT.TabiaReplayCase2Batch22
import WernerNPT.TabiaReplayCase2Batch23
import WernerNPT.TabiaReplayCase2Batch24
import WernerNPT.TabiaReplayCase2Batch25
import WernerNPT.TabiaReplayCase2Batch26
import WernerNPT.TabiaReplayCase2Batch27
import WernerNPT.TabiaReplayCase2Batch28
import WernerNPT.TabiaReplayCase2Batch29
import WernerNPT.TabiaReplayCase2Batch30
import WernerNPT.TabiaReplayCase2Batch31
import WernerNPT.TabiaReplayCase2Batch32
import WernerNPT.TabiaReplayCase2Batch33
import WernerNPT.TabiaReplayCase2Batch34
import WernerNPT.TabiaReplayCase2Batch35
import WernerNPT.TabiaReplayCase2Batch36
import WernerNPT.TabiaReplayCase2Batch37
import WernerNPT.TabiaReplayCase2Batch38
import WernerNPT.TabiaReplayCase2Batch39
import WernerNPT.TabiaReplayCase2Batch40
import WernerNPT.TabiaReplayCase2Batch41
import WernerNPT.TabiaReplayCase2Batch42
import WernerNPT.TabiaReplayCase2Batch43
import WernerNPT.TabiaReplayCase2Batch44
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

def tabiaReplayCase2Middle (b : Fin 45) : Matrix (Fin 32) (Fin 1432) ℤ :=
  ![
  tabiaReplayCase2Middle0,
  tabiaReplayCase2Middle1,
  tabiaReplayCase2Middle2,
  tabiaReplayCase2Middle3,
  tabiaReplayCase2Middle4,
  tabiaReplayCase2Middle5,
  tabiaReplayCase2Middle6,
  tabiaReplayCase2Middle7,
  tabiaReplayCase2Middle8,
  tabiaReplayCase2Middle9,
  tabiaReplayCase2Middle10,
  tabiaReplayCase2Middle11,
  tabiaReplayCase2Middle12,
  tabiaReplayCase2Middle13,
  tabiaReplayCase2Middle14,
  tabiaReplayCase2Middle15,
  tabiaReplayCase2Middle16,
  tabiaReplayCase2Middle17,
  tabiaReplayCase2Middle18,
  tabiaReplayCase2Middle19,
  tabiaReplayCase2Middle20,
  tabiaReplayCase2Middle21,
  tabiaReplayCase2Middle22,
  tabiaReplayCase2Middle23,
  tabiaReplayCase2Middle24,
  tabiaReplayCase2Middle25,
  tabiaReplayCase2Middle26,
  tabiaReplayCase2Middle27,
  tabiaReplayCase2Middle28,
  tabiaReplayCase2Middle29,
  tabiaReplayCase2Middle30,
  tabiaReplayCase2Middle31,
  tabiaReplayCase2Middle32,
  tabiaReplayCase2Middle33,
  tabiaReplayCase2Middle34,
  tabiaReplayCase2Middle35,
  tabiaReplayCase2Middle36,
  tabiaReplayCase2Middle37,
  tabiaReplayCase2Middle38,
  tabiaReplayCase2Middle39,
  tabiaReplayCase2Middle40,
  tabiaReplayCase2Middle41,
  tabiaReplayCase2Middle42,
  tabiaReplayCase2Middle43,
  tabiaReplayCase2Middle44
  ] b

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem tabia_replay_case_2_all_batches (b : Fin 45) :
    tabiaCongruenceRowsCheck tabiaReplayCase2Change tabiaReplayCase2Rounded
      (tabiaBalancedBatchRow b) (tabiaReplayCase2Middle b) = true := by
  fin_cases b
  · exact tabia_replay_case_2_batch_0
  · exact tabia_replay_case_2_batch_1
  · exact tabia_replay_case_2_batch_2
  · exact tabia_replay_case_2_batch_3
  · exact tabia_replay_case_2_batch_4
  · exact tabia_replay_case_2_batch_5
  · exact tabia_replay_case_2_batch_6
  · exact tabia_replay_case_2_batch_7
  · exact tabia_replay_case_2_batch_8
  · exact tabia_replay_case_2_batch_9
  · exact tabia_replay_case_2_batch_10
  · exact tabia_replay_case_2_batch_11
  · exact tabia_replay_case_2_batch_12
  · exact tabia_replay_case_2_batch_13
  · exact tabia_replay_case_2_batch_14
  · exact tabia_replay_case_2_batch_15
  · exact tabia_replay_case_2_batch_16
  · exact tabia_replay_case_2_batch_17
  · exact tabia_replay_case_2_batch_18
  · exact tabia_replay_case_2_batch_19
  · exact tabia_replay_case_2_batch_20
  · exact tabia_replay_case_2_batch_21
  · exact tabia_replay_case_2_batch_22
  · exact tabia_replay_case_2_batch_23
  · exact tabia_replay_case_2_batch_24
  · exact tabia_replay_case_2_batch_25
  · exact tabia_replay_case_2_batch_26
  · exact tabia_replay_case_2_batch_27
  · exact tabia_replay_case_2_batch_28
  · exact tabia_replay_case_2_batch_29
  · exact tabia_replay_case_2_batch_30
  · exact tabia_replay_case_2_batch_31
  · exact tabia_replay_case_2_batch_32
  · exact tabia_replay_case_2_batch_33
  · exact tabia_replay_case_2_batch_34
  · exact tabia_replay_case_2_batch_35
  · exact tabia_replay_case_2_batch_36
  · exact tabia_replay_case_2_batch_37
  · exact tabia_replay_case_2_batch_38
  · exact tabia_replay_case_2_batch_39
  · exact tabia_replay_case_2_batch_40
  · exact tabia_replay_case_2_batch_41
  · exact tabia_replay_case_2_batch_42
  · exact tabia_replay_case_2_batch_43
  · exact tabia_replay_case_2_batch_44

theorem tabia_replay_case_2_margin (i : Fin 1432) :
    let W := tabiaReplayCase2Change
    let X := W*tabiaReplayCase2Rounded*Wᵀ
    2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥ (∑ t, |W i t|)*(∑ j, ∑ t, |W j t|) :=
  tabia_congruence_margin_of_cover tabiaReplayCase2Change tabiaReplayCase2Rounded
    (fun _ => 32) tabiaBalancedBatchRow tabiaReplayCase2Middle
    tabia_replay_case_2_all_batches tabia_balanced_batch_row_cover i

end WernerNPT.Tabia
