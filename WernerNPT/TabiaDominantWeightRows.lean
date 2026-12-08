import WernerNPT.TabiaBalancedCoordinates

open scoped BigOperators

namespace WernerNPT.Tabia

abbrev TabiaWeight := Fin 3 → ℤ

/-- Signed physical color charge of a core occupation. -/
def tabiaCoreWeight (r : TabiaCoreBasis) : TabiaWeight :=
  tabiaOccupationCharge (tabiaCoreOccupation r)

theorem tabia_core_weight_entry (r : TabiaCoreBasis) (i : Fin 3) :
    tabiaCoreWeight r i = -(r.1.1.val i).val + (r.1.2.val i).val +
      (if r.2.1=i then 1 else 0) + (if r.2.2=i then 1 else 0) := by
  simp [tabiaCoreWeight,tabiaOccupationCharge,Fin.sum_univ_four,tabiaCoreOccupation]

/-- Solve for Bob's occupation count at a fixed target weight. -/
def tabiaWeightBobCount (w : TabiaWeight) (a : TabiaSymmetricInput) (x y i : Fin 3) : ℤ :=
  (a.val i).val + w i - (if x=i then 1 else 0) - (if y=i then 1 else 0)

def tabiaWeightBob (w : TabiaWeight) (a : TabiaSymmetricInput) (x y : Fin 3) :
    Option TabiaSymmetricInput :=
  let f (i : Fin 3) := (tabiaWeightBobCount w a x y i).toNat
  if h : (∀ i, 0 ≤ tabiaWeightBobCount w a x y i) ∧ (∑ i, f i)=12 then
    some ⟨fun i => ⟨f i,Nat.lt_succ_of_le (by
      rw [← h.2]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i))⟩,h.2⟩
  else none

theorem tabia_weight_bob_eq_some (w : TabiaWeight) (a b : TabiaSymmetricInput) (x y : Fin 3) :
    tabiaWeightBob w a x y=some b ↔
      ∀ i, ((b.val i).val : ℤ)=tabiaWeightBobCount w a x y i := by
  constructor
  · intro h i
    unfold tabiaWeightBob at h
    dsimp only at h
    split at h
    next hn =>
      have hi := congrArg (fun q : Option TabiaSymmetricInput =>
        q.map fun k => ((k.val i).val : ℤ)) h
      simpa only [Option.map_some,Option.some.injEq,Int.toNat_of_nonneg (hn.1 i)] using hi.symm
    next => contradiction
  · intro h
    have hn (i : Fin 3) : 0 ≤ tabiaWeightBobCount w a x y i := by
      rw [← h i]
      exact Int.natCast_nonneg _
    have hf (i : Fin 3) : (tabiaWeightBobCount w a x y i).toNat=(b.val i).val := by
      rw [← h i,Int.toNat_natCast]
    have hs : (∑ i, (tabiaWeightBobCount w a x y i).toNat)=12 := by
      simpa only [hf] using b.property
    unfold tabiaWeightBob
    rw [dif_pos ⟨hn,hs⟩]
    dsimp only
    exact congrArg some (Subtype.ext (funext fun i => Fin.ext (hf i)))

private theorem weight_eq_iff_bob (w : TabiaWeight) (a b : TabiaSymmetricInput) (x y : Fin 3) :
    tabiaCoreWeight ((a,b),(x,y))=w ↔ tabiaWeightBob w a x y=some b := by
  rw [tabia_weight_bob_eq_some]
  constructor
  · intro h i
    have hi := congrFun h i
    rw [tabia_core_weight_entry] at hi
    simp only [Prod.fst,Prod.snd] at hi
    unfold tabiaWeightBobCount
    omega
  · intro h
    funext i
    have hi := h i
    rw [tabia_core_weight_entry]
    simp only [Prod.fst,Prod.snd]
    unfold tabiaWeightBobCount at hi
    omega

/-- The ascending pair enumeration used by the exact raising traces. -/
def tabiaAscendingOccupations : List TabiaSymmetricInput :=
  (List.finRange 13).flatMap fun a =>
    (List.finRange 13).filterMap fun b =>
      if h : a.val+b.val≤12 then some (qutritHistogramFromPair ⟨(a,b),h⟩) else none

theorem tabia_mem_ascending_occupations (a : TabiaSymmetricInput) : a∈tabiaAscendingOccupations := by
  let p := qutritHistogramToPair a
  unfold tabiaAscendingOccupations
  apply List.mem_flatMap.mpr
  refine ⟨p.val.1,by simp,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨p.val.2,by simp,?_⟩
  have hp := p.property
  have he : qutritHistogramFromPair p=a := (qutritHistogramPairEquiv 12).left_inv a
  simpa [hp] using congrArg some he

private def traceOrder (r : TabiaCoreBasis) : ℕ :=
  ((r.1.2.val 0).val*13+(r.1.2.val 1).val)*9+r.2.1.val*3+r.2.2.val

private def insertTraceRow (x : TabiaCoreBasis) : List TabiaCoreBasis → List TabiaCoreBasis
  | [] => [x]
  | y::rest => if traceOrder x ≤ traceOrder y then x::y::rest else y::insertTraceRow x rest

private theorem mem_insert_trace_row (x p : TabiaCoreBasis) (l : List TabiaCoreBasis) :
    p∈insertTraceRow x l ↔ p=x ∨ p∈l := by
  induction l with
  | nil => simp [insertTraceRow]
  | cons y rest ih =>
    unfold insertTraceRow
    split <;> simp [ih,or_assoc,or_left_comm]

private theorem mem_sorted_trace_rows (p : TabiaCoreBasis) (l : List TabiaCoreBasis) :
    p∈l.foldr insertTraceRow [] ↔ p∈l := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [mem_insert_trace_row,ih]

/-- Enumerate any signed weight by solving for Bob's counts and
sorting the at most nine rows for each Alice occupation. -/
def tabiaWeightRows (w : TabiaWeight) : List TabiaCoreBasis :=
  tabiaAscendingOccupations.flatMap fun a =>
    let choices := (List.finRange 3).flatMap fun x =>
      (List.finRange 3).filterMap fun y => (tabiaWeightBob w a x y).map fun b => ((a,b),(x,y))
    choices.foldr insertTraceRow []

theorem tabia_mem_weight_rows (w : TabiaWeight) (r : TabiaCoreBasis) :
    r∈tabiaWeightRows w ↔ tabiaCoreWeight r=w := by
  rcases r with ⟨⟨a,b⟩,x,y⟩
  rw [weight_eq_iff_bob]
  unfold tabiaWeightRows
  simp only [List.mem_flatMap,mem_sorted_trace_rows,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨a',_,x',y',h⟩
    cases hb : tabiaWeightBob w a' x' y' with
    | none => simp [hb] at h
    | some b' =>
      simp only [hb,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      exact hb
  · intro h
    refine ⟨a,tabia_mem_ascending_occupations a,x,y,?_⟩
    simp [h]

end WernerNPT.Tabia
