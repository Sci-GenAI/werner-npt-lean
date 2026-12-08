import WernerNPT.TabiaQutritMatrix
import WernerNPT.TabiaQutritHistogramEnumeration
import WernerNPT.TabiaCrossCharge

open scoped BigOperators

namespace WernerNPT.Tabia

/-- The balanced charge of the two output colors. -/
def tabiaBalancedCharge (a : Fin 3) : ℤ := if a=2 then 0 else 1

/-- The first two counts order the nondecreasing words used to
index the original occupation certificate. -/
def tabiaOccupationOrder (a : TabiaSymmetricInput) : ℕ :=
  (12-(a.val 0).val)*13+(12-(a.val 1).val)

def tabiaCoreOrder (i : TabiaCoreBasis) : ℕ :=
  ((tabiaOccupationOrder i.1.1*169+tabiaOccupationOrder i.1.2)*3+i.2.1.val)*3+i.2.2.val

/-- All occupations in the order of lexicographically sorted
nondecreasing words. -/
def tabiaInputOccupations : List TabiaSymmetricInput :=
  (List.finRange 13).reverse.flatMap fun a =>
    (List.finRange 13).reverse.filterMap fun b =>
      if h : a.val+b.val≤12 then some (qutritHistogramFromPair ⟨(a,b),h⟩) else none

/-- Alice's occupation and the two output colors fix Bob's
occupation whenever the physical charge is balanced. -/
def tabiaBalancedBobCount (a : TabiaSymmetricInput) (x y i : Fin 3) : ℤ :=
  (a.val i).val + tabiaBalancedCharge i - (if x=i then 1 else 0) - (if y=i then 1 else 0)

theorem tabia_balanced_bob_total (a : TabiaSymmetricInput) (x y : Fin 3) :
    (∑ i, tabiaBalancedBobCount a x y i)=12 := by
  have ha := a.property
  rw [Fin.sum_univ_three] at ha
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_three,tabiaBalancedBobCount,tabiaBalancedCharge] <;> omega

def tabiaBalancedBob (a : TabiaSymmetricInput) (x y : Fin 3) : Option TabiaSymmetricInput :=
  if h : ∀ i : Fin 3, 0≤tabiaBalancedBobCount a x y i then
    let count (i : Fin 3) := (tabiaBalancedBobCount a x y i).toNat
    have hsum : (∑ i, count i)=12 := by
      have he : ((∑ i, count i : ℕ) : ℤ)=12 := by
        rw [Nat.cast_sum]
        simpa only [count,Int.toNat_of_nonneg (h _)] using tabia_balanced_bob_total a x y
      exact_mod_cast he
    some ⟨fun i => ⟨count i,Nat.lt_succ_of_le (by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (count j)) (Finset.mem_univ i))⟩,hsum⟩
  else none

theorem tabia_balanced_bob_eq_some (a b : TabiaSymmetricInput) (x y : Fin 3) :
    tabiaBalancedBob a x y=some b ↔
      ∀ i, ((b.val i).val : ℤ)=tabiaBalancedBobCount a x y i := by
  constructor
  · intro h i
    unfold tabiaBalancedBob at h
    split at h
    next hn =>
      have hi := congrArg (fun v : Option TabiaSymmetricInput =>
        v.map fun k => ((k.val i).val : ℤ)) h
      simpa only [Option.map_some,Option.some.injEq,Int.toNat_of_nonneg (hn i)] using hi.symm
    next => contradiction
  · intro h
    have hn (i : Fin 3) : 0≤tabiaBalancedBobCount a x y i := by
      rw [← h i]
      exact Int.natCast_nonneg _
    unfold tabiaBalancedBob
    rw [dif_pos hn]
    dsimp only
    apply congrArg some
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrArg Int.toNat (h i)
    simpa using hi.symm

theorem tabia_core_charge_balanced_iff (a b : TabiaSymmetricInput) (x y : Fin 3) :
    (∀ i, tabiaOccupationCharge (tabiaCoreOccupation ((a,b),(x,y))) i=tabiaBalancedCharge i) ↔
      tabiaBalancedBob a x y=some b := by
  rw [tabia_balanced_bob_eq_some]
  constructor <;> intro h i <;> have hi := h i <;>
    simp [tabiaOccupationCharge,Fin.sum_univ_four,tabiaCoreOccupation,tabiaBalancedBobCount] at * <;> omega

/-- Insert into the at most nine rows with one fixed Alice occupation. -/
private def tabiaInsertCore (x : TabiaCoreBasis) : List TabiaCoreBasis → List TabiaCoreBasis
  | [] => [x]
  | y::rest =>
    if tabiaCoreOrder x≤tabiaCoreOrder y then x::y::rest else y::tabiaInsertCore x rest

private theorem tabia_mem_insert_core (x p : TabiaCoreBasis) (l : List TabiaCoreBasis) :
    p∈tabiaInsertCore x l ↔ p=x ∨ p∈l := by
  induction l with
  | nil => simp [tabiaInsertCore]
  | cons y rest ih =>
    unfold tabiaInsertCore
    split <;> simp [ih,or_assoc,or_left_comm]

private theorem tabia_mem_sort_core (p : TabiaCoreBasis) (l : List TabiaCoreBasis) :
    p∈l.foldr tabiaInsertCore [] ↔ p∈l := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [tabia_mem_insert_core,ih]

/-- Build balanced rows by solving for Bob, then sort each Alice
occupation's output choices in the certificate order. -/
def tabiaBalancedRows : List TabiaCoreBasis :=
  tabiaInputOccupations.flatMap fun a =>
    let rows := (List.finRange 3).flatMap fun x =>
      (List.finRange 3).filterMap fun y => (tabiaBalancedBob a x y).map fun b => ((a,b),(x,y))
    rows.foldr tabiaInsertCore []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem tabia_balanced_rows_count : tabiaBalancedRows.length=716 := by
  decide +kernel

theorem tabia_mem_input_occupations (a : TabiaSymmetricInput) :
    a ∈ tabiaInputOccupations := by
  let p := qutritHistogramToPair a
  unfold tabiaInputOccupations
  apply List.mem_flatMap.mpr
  refine ⟨p.val.1,by simp,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨p.val.2,by simp,?_⟩
  have hp := p.property
  have he : qutritHistogramFromPair p=a := (qutritHistogramPairEquiv 12).left_inv a
  simpa [hp] using congrArg some he

theorem tabia_mem_balanced_rows (a b : TabiaSymmetricInput) (x y : Fin 3) :
    ((a,b),(x,y)) ∈ tabiaBalancedRows ↔
      ∀ i, tabiaOccupationCharge (tabiaCoreOccupation ((a,b),(x,y))) i=tabiaBalancedCharge i := by
  rw [tabia_core_charge_balanced_iff]
  unfold tabiaBalancedRows
  simp only [List.mem_flatMap,tabia_mem_sort_core,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨a',_,x',y',h⟩
    cases hb : tabiaBalancedBob a' x' y' with
    | none => simp [hb] at h
    | some b' =>
      simp only [hb,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      exact hb
  · intro h
    refine ⟨a,tabia_mem_input_occupations a,x,y,?_⟩
    simp [h]

def tabiaBalancedCore (i : Fin 716) : TabiaCoreBasis :=
  tabiaBalancedRows.get (Fin.cast tabia_balanced_rows_count.symm i)

theorem tabia_balanced_core_charge (i : Fin 716) :
    ∀ a, tabiaOccupationCharge (tabiaCoreOccupation (tabiaBalancedCore i)) a =
      tabiaBalancedCharge a := by
  have hi : tabiaBalancedCore i ∈ tabiaBalancedRows := List.get_mem _ _
  rcases h : tabiaBalancedCore i with ⟨⟨a,b⟩,x,y⟩
  rw [h] at hi
  exact (tabia_mem_balanced_rows a b x y).1 hi

end WernerNPT.Tabia
