import WernerNPT.TabiaReplayCase0Batch0
import WernerNPT.TabiaReplayCase0Batch1
import WernerNPT.TabiaReplayCase0Batch2
import WernerNPT.TabiaReplayCase0Batch3
import WernerNPT.TabiaReplayCase0Batch4
import WernerNPT.TabiaReplayCase0Batch5
import WernerNPT.TabiaReplayCase0Batch6
import WernerNPT.TabiaReplayCase0Batch7
import WernerNPT.TabiaReplayCase0Batch8
import WernerNPT.TabiaReplayCase0Batch9
import WernerNPT.TabiaReplayCase0Batch10
import WernerNPT.TabiaReplayCase0Batch11
import WernerNPT.TabiaReplayCase0Batch12
import WernerNPT.TabiaReplayCase0Batch13
import WernerNPT.TabiaReplayCase0Batch14
import WernerNPT.TabiaReplayCase0Batch15
import WernerNPT.TabiaReplayCase0Batch16
import WernerNPT.TabiaReplayCase0Batch17
import WernerNPT.TabiaReplayCase0Batch18
import WernerNPT.TabiaReplayCase0Batch19
import WernerNPT.TabiaReplayCase0Batch20
import WernerNPT.TabiaReplayCase0Batch21
import WernerNPT.TabiaReplayCase0Batch22
import WernerNPT.TabiaReplayCase0Batch23
import WernerNPT.TabiaReplayCase0Batch24
import WernerNPT.TabiaReplayCase0Batch25
import WernerNPT.TabiaReplayCase0Batch26
import WernerNPT.TabiaReplayCase0Batch27
import WernerNPT.TabiaReplayCase0Batch28
import WernerNPT.TabiaReplayCase0Batch29
import WernerNPT.TabiaReplayCase0Batch30
import WernerNPT.TabiaReplayCase0Batch31
import WernerNPT.TabiaReplayCase0Batch32
import WernerNPT.TabiaReplayCase0Batch33
import WernerNPT.TabiaReplayCase0Batch34
import WernerNPT.TabiaReplayCase0Batch35
import WernerNPT.TabiaReplayCase0Batch36
import WernerNPT.TabiaReplayCase0Batch37
import WernerNPT.TabiaReplayCase0Batch38
import WernerNPT.TabiaReplayCase0Batch39
import WernerNPT.TabiaReplayCase0Batch40
import WernerNPT.TabiaReplayCase0Batch41
import WernerNPT.TabiaReplayCase0Batch42
import WernerNPT.TabiaReplayCase0Batch43
import WernerNPT.TabiaReplayCase0Batch44
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

def tabiaReplayCase0Middle (b : Fin 45) : Matrix (Fin 32) (Fin 1432) ℤ :=
  ![
  tabiaReplayCase0Middle0,
  tabiaReplayCase0Middle1,
  tabiaReplayCase0Middle2,
  tabiaReplayCase0Middle3,
  tabiaReplayCase0Middle4,
  tabiaReplayCase0Middle5,
  tabiaReplayCase0Middle6,
  tabiaReplayCase0Middle7,
  tabiaReplayCase0Middle8,
  tabiaReplayCase0Middle9,
  tabiaReplayCase0Middle10,
  tabiaReplayCase0Middle11,
  tabiaReplayCase0Middle12,
  tabiaReplayCase0Middle13,
  tabiaReplayCase0Middle14,
  tabiaReplayCase0Middle15,
  tabiaReplayCase0Middle16,
  tabiaReplayCase0Middle17,
  tabiaReplayCase0Middle18,
  tabiaReplayCase0Middle19,
  tabiaReplayCase0Middle20,
  tabiaReplayCase0Middle21,
  tabiaReplayCase0Middle22,
  tabiaReplayCase0Middle23,
  tabiaReplayCase0Middle24,
  tabiaReplayCase0Middle25,
  tabiaReplayCase0Middle26,
  tabiaReplayCase0Middle27,
  tabiaReplayCase0Middle28,
  tabiaReplayCase0Middle29,
  tabiaReplayCase0Middle30,
  tabiaReplayCase0Middle31,
  tabiaReplayCase0Middle32,
  tabiaReplayCase0Middle33,
  tabiaReplayCase0Middle34,
  tabiaReplayCase0Middle35,
  tabiaReplayCase0Middle36,
  tabiaReplayCase0Middle37,
  tabiaReplayCase0Middle38,
  tabiaReplayCase0Middle39,
  tabiaReplayCase0Middle40,
  tabiaReplayCase0Middle41,
  tabiaReplayCase0Middle42,
  tabiaReplayCase0Middle43,
  tabiaReplayCase0Middle44
  ] b

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem tabia_replay_case_0_all_batches (b : Fin 45) :
    tabiaCongruenceRowsCheck tabiaReplayCase0Change tabiaReplayCase0Rounded
      (tabiaBalancedBatchRow b) (tabiaReplayCase0Middle b) = true := by
  fin_cases b
  · exact tabia_replay_case_0_batch_0
  · exact tabia_replay_case_0_batch_1
  · exact tabia_replay_case_0_batch_2
  · exact tabia_replay_case_0_batch_3
  · exact tabia_replay_case_0_batch_4
  · exact tabia_replay_case_0_batch_5
  · exact tabia_replay_case_0_batch_6
  · exact tabia_replay_case_0_batch_7
  · exact tabia_replay_case_0_batch_8
  · exact tabia_replay_case_0_batch_9
  · exact tabia_replay_case_0_batch_10
  · exact tabia_replay_case_0_batch_11
  · exact tabia_replay_case_0_batch_12
  · exact tabia_replay_case_0_batch_13
  · exact tabia_replay_case_0_batch_14
  · exact tabia_replay_case_0_batch_15
  · exact tabia_replay_case_0_batch_16
  · exact tabia_replay_case_0_batch_17
  · exact tabia_replay_case_0_batch_18
  · exact tabia_replay_case_0_batch_19
  · exact tabia_replay_case_0_batch_20
  · exact tabia_replay_case_0_batch_21
  · exact tabia_replay_case_0_batch_22
  · exact tabia_replay_case_0_batch_23
  · exact tabia_replay_case_0_batch_24
  · exact tabia_replay_case_0_batch_25
  · exact tabia_replay_case_0_batch_26
  · exact tabia_replay_case_0_batch_27
  · exact tabia_replay_case_0_batch_28
  · exact tabia_replay_case_0_batch_29
  · exact tabia_replay_case_0_batch_30
  · exact tabia_replay_case_0_batch_31
  · exact tabia_replay_case_0_batch_32
  · exact tabia_replay_case_0_batch_33
  · exact tabia_replay_case_0_batch_34
  · exact tabia_replay_case_0_batch_35
  · exact tabia_replay_case_0_batch_36
  · exact tabia_replay_case_0_batch_37
  · exact tabia_replay_case_0_batch_38
  · exact tabia_replay_case_0_batch_39
  · exact tabia_replay_case_0_batch_40
  · exact tabia_replay_case_0_batch_41
  · exact tabia_replay_case_0_batch_42
  · exact tabia_replay_case_0_batch_43
  · exact tabia_replay_case_0_batch_44

theorem tabia_replay_case_0_margin (i : Fin 1432) :
    let W := tabiaReplayCase0Change
    let X := W*tabiaReplayCase0Rounded*Wᵀ
    2*(X i i - ∑ j, if i=j then 0 else |X i j|) ≥ (∑ t, |W i t|)*(∑ j, ∑ t, |W j t|) :=
  tabia_congruence_margin_of_cover tabiaReplayCase0Change tabiaReplayCase0Rounded
    (fun _ => 32) tabiaBalancedBatchRow tabiaReplayCase0Middle
    tabia_replay_case_0_all_batches tabia_balanced_batch_row_cover i

end WernerNPT.Tabia
