import WernerNPT.TabiaDominantWeightRows
import WernerNPT.TabiaIntegerCoreGenerator

open Matrix

namespace WernerNPT.Tabia

/-- The two simple color-raising steps, from 1 to 0 and from 2 to 1. -/
def tabiaRaisingTargetColor (q : Fin 2) : Fin 3 := q.castSucc
def tabiaRaisingSourceColor (q : Fin 2) : Fin 3 := q.succ

/-- The signed integer entry for a raising row and a source occupation. -/
def tabiaIntegerRaisingEntry (q : Fin 2) (target source : TabiaCoreBasis) : ℤ :=
  tabiaCoreGeneratorInt (tabiaRaisingTargetColor q) (tabiaRaisingSourceColor q) target source

/-- Exact integer entries represent the actual occupation raising matrix. -/
theorem tabia_integer_raising_entry_eq (q : Fin 2) (target source : TabiaCoreBasis) :
    (tabiaIntegerRaisingEntry q target source : ℂ) =
      tabiaCoreOccupationGenerator (tabiaRaisingTargetColor q) (tabiaRaisingSourceColor q)
        target source := by
  have h := tabia_core_generator_int_eq (tabiaRaisingTargetColor q) (tabiaRaisingSourceColor q)
  exact congrArg (fun A : Matrix TabiaCoreBasis TabiaCoreBasis ℂ => A target source) h

end WernerNPT.Tabia
