import WernerNPT.TabiaPreparedContraction
import WernerNPT.TabiaClosedDiagramContraction
import WernerNPT.TabiaMatchedAssembly
import WernerNPT.TabiaCertificateDiagramTransforms
import WernerNPT.TabiaAdjointCountsVerified

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

private theorem singleton_balanced (r : Fin 716) : TabiaBalancedColumn [(tabiaBalancedCore r,1)] := by
  intro t ht a
  rcases List.mem_singleton.mp ht with rfl
  exact tabia_balanced_core_charge r a

private def preparePhysicalDiagram (t : Fin 716) (d : TabiaDiagram) : Fin 716 → ℤ :=
    if d=24 then
      fun r => (tabiaIdentityOrCompletionEntry true (tabiaBalancedCore r) (tabiaBalancedCore t) : ℤ)
    else if d=397 then
      fun r => (tabiaIdentityOrCompletionEntry false (tabiaBalancedCore r) (tabiaBalancedCore t) : ℤ)
    else
      let column := tabiaScatteredColumnMeasure d [(tabiaBalancedCore t,1)]
      fun r => tabiaScatteredColumnValue column (tabiaBalancedCore r)

/-- Read one physical balanced occupation column, sharing the
scattered diagram counts across all selected source rows. -/
def tabiaPreparePhysicalBalancedColumn (t : Fin 716) :
    Vector (Fin 716 → ℤ) 398 :=
  Vector.ofFn (preparePhysicalDiagram t)

set_option maxRecDepth 12000 in
theorem tabia_prepared_physical_balanced_entry (d : TabiaDiagram) (r t : Fin 716) :
    (tabiaPreparePhysicalBalancedColumn t).get d r =
      (tabiaCoreDiagram d (tabiaBalancedCore r) (tabiaBalancedCore t) : ℤ) := by
  change ((Vector.ofFn (preparePhysicalDiagram t))[d.val]'(d.isLt)) r = _
  rw [Vector.getElem_ofFn]
  unfold preparePhysicalDiagram
  by_cases hc : d=24
  · subst d
    simp only [eq_self, ite_true]
    exact_mod_cast (tabia_identity_or_completion_entry_eq true
      (tabiaBalancedCore r) (tabiaBalancedCore t)).symm
  · by_cases hi : d=397
    · subst d
      simp only [hc, ite_false, eq_self, ite_true]
      exact_mod_cast (tabia_identity_or_completion_entry_eq false
        (tabiaBalancedCore r) (tabiaBalancedCore t)).symm
    · simp only [hc,hi,ite_false]
      change tabiaEvaluateScatteredColumn d [(tabiaBalancedCore t,1)] (tabiaBalancedCore r) = _
      rw [tabia_scattered_column_eq_physical d _ _ (singleton_balanced r)]
      let A := (tabiaCoreDiagram d).map (fun x : ℕ => (x : ℤ))
      change (∑ i, ∑ j, occupationSparseColumn [(tabiaBalancedCore r,1)] i * A i j *
        occupationSparseColumn [(tabiaBalancedCore t,1)] j) = _
      rw [sparse_matrix_contraction]
      simp only [A, Matrix.map_apply, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, one_mul, add_zero]

private def physicalBalancedWeight (test : Fin 3) (f g : Bool) (d : TabiaDiagram) : ℤ :=
  match f,g with
  | false,false => tabiaAssemblyScaledDiagonal test d
  | false,true => tabiaAssemblyScaledCross test d
  | true,false => tabiaAssemblyScaledCross test (tabiaAssemblyAdjoint d)
  | true,true => tabiaAssemblyScaledDiagonal test (tabiaAssemblyOutputSwap d)

/-- Reuse one set of physical count columns across tests and both matched flags. -/
@[noinline] def tabiaPhysicalBalancedNumeratorOfPrepared (test : Fin 3) (flag : Bool)
    (column : Vector (Fin 716 → ℤ) 398) (r : Bool × Fin 716) : ℤ :=
  ∑ d : TabiaDiagram, physicalBalancedWeight test r.1 flag d * column.get d r.2

/-- Compute a column of one assembled integer test on the canonical
physical balanced sector. -/
def tabiaPhysicalBalancedNumeratorColumn
    (test : Fin 3) (t : Bool × Fin 716) : (Bool × Fin 716) → ℤ :=
  tabiaPhysicalBalancedNumeratorOfPrepared test t.1 (tabiaPreparePhysicalBalancedColumn t.2)

set_option maxRecDepth 12000 in
/-- The executable balanced entries are the corresponding entries
of the actual matched integer matrix. -/
theorem tabia_physical_balanced_numerator_entry (test : Fin 3) (r t : Bool × Fin 716) :
    tabiaPhysicalBalancedNumeratorColumn test t r =
      tabiaMatchedAssemblyMatrix test (r.1,tabiaBalancedCore r.2) (t.1,tabiaBalancedCore t.2) := by
  rcases r with ⟨f,r⟩
  rcases t with ⟨g,t⟩
  simp only [tabiaPhysicalBalancedNumeratorColumn, tabiaPhysicalBalancedNumeratorOfPrepared, Prod.fst, Prod.snd,
    tabia_prepared_physical_balanced_entry]
  cases f <;> cases g
  · rfl
  · rfl
  · exact (tabia_weighted_adjoint_of_checks tabia_adjoint_counts_verified
      (tabiaAssemblyScaledCross test) (tabiaBalancedCore r) (tabiaBalancedCore t)).symm
  · rfl

/-- Store the concrete diagram-count map so a lookup can never
re-evaluate the scattering function by applying an expanded closure. -/
inductive TabiaCachedPhysicalDiagram where
  | completion
  | identity
  | counts (data : Std.HashMap (Array ℕ) ℤ)

private def cachePhysicalDiagram (t : Fin 716) (d : TabiaDiagram) : TabiaCachedPhysicalDiagram :=
  if d=24 then .completion
  else if d=397 then .identity
  else .counts (tabiaScatteredColumnMeasure d [(tabiaBalancedCore t,1)])

private def getCachedPhysicalDiagram (t : Fin 716)
    (datum : TabiaCachedPhysicalDiagram) (r : Fin 716) : ℤ :=
  match datum with
  | .completion => (tabiaIdentityOrCompletionEntry true (tabiaBalancedCore r) (tabiaBalancedCore t) : ℤ)
  | .identity => (tabiaIdentityOrCompletionEntry false (tabiaBalancedCore r) (tabiaBalancedCore t) : ℤ)
  | .counts data => tabiaScatteredColumnValue data (tabiaBalancedCore r)

@[noinline] def tabiaStorePhysicalColumn (t : Fin 716) : Vector TabiaCachedPhysicalDiagram 398 :=
  Vector.ofFn (cachePhysicalDiagram t)

@[noinline] def tabiaReadStoredPhysicalColumn (t : Fin 716) (data : Vector TabiaCachedPhysicalDiagram 398) :
    Vector (Fin 716 → ℤ) 398 :=
  Vector.ofFn fun d => getCachedPhysicalDiagram t (data.get d)

/-- Storing the concrete maps preserves every physical diagram entry. -/
theorem tabia_read_stored_physical_column_eq (t : Fin 716) :
    tabiaReadStoredPhysicalColumn t (tabiaStorePhysicalColumn t) =
      tabiaPreparePhysicalBalancedColumn t := by
  unfold tabiaReadStoredPhysicalColumn tabiaPreparePhysicalBalancedColumn
  apply congrArg Vector.ofFn
  funext d r
  have h : (tabiaStorePhysicalColumn t).get d = cachePhysicalDiagram t d := by
    change (Vector.ofFn (cachePhysicalDiagram t))[d.val]'(d.isLt) = _
    rw [Vector.getElem_ofFn]
  rw [h]
  have h397 : (397 : TabiaDiagram) ≠ 24 := by decide
  by_cases hc : d=24 <;> by_cases hi : d=397 <;>
    simp only [cachePhysicalDiagram,preparePhysicalDiagram,hc,hi,h397,ite_true,ite_false,getCachedPhysicalDiagram]

/-- Materialize the fixed diagram coefficients once for each
readout flag before traversing a physical column. -/
@[noinline] def tabiaPreparePhysicalWeights (q : Fin 3) (f g : Bool) : Vector ℤ 398 :=
  Vector.ofFn (physicalBalancedWeight q f g)

@[noinline] def tabiaPreparedWeightedNumerator
    (weights : Vector ℤ 398) (counts : Vector (Fin 716 → ℤ) 398) (i : Fin 716) : ℤ :=
  ((List.finRange 398).map fun d => weights.get d * counts.get d i).sum

theorem tabia_prepared_weighted_entry_eq (q : Fin 3) (f g : Bool)
    (counts : Vector (Fin 716 → ℤ) 398) (i : Fin 716) :
    tabiaPreparedWeightedNumerator (tabiaPreparePhysicalWeights q f g) counts i =
      tabiaPhysicalBalancedNumeratorOfPrepared q g counts (f,i) := by
  have hGet (d : TabiaDiagram) :
      (tabiaPreparePhysicalWeights q f g).get d = physicalBalancedWeight q f g d := by
    change (Vector.ofFn (physicalBalancedWeight q f g))[d.val]'(d.isLt) = _
    rw [Vector.getElem_ofFn]
  unfold tabiaPreparedWeightedNumerator tabiaPhysicalBalancedNumeratorOfPrepared
  rw [← List.sum_toFinset _ (List.nodup_finRange 398),List.toFinset_finRange]
  simp only [hGet,Prod.fst,Prod.snd]

private theorem get_prepared_vec {k : ℕ} {α : Type*} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt)=f i
  rw [Vector.getElem_ofFn]

private def cachePhysicalDiagramAcross {k : ℕ} (sources : Fin k → Fin 716) (d : TabiaDiagram) :
    Vector TabiaCachedPhysicalDiagram k :=
  if d=24 then Vector.ofFn (fun _ => .completion)
  else if d=397 then Vector.ofFn (fun _ => .identity)
  else
    let prepared := tabiaPrepareSingletonDiagram d
    Vector.ofFn fun i => .counts (tabiaReadSingletonColumn prepared (tabiaBalancedCore (sources i)))

/-- Share the diagram's left and right measures and feasible crossing
tables across the different source occupations in a column batch. -/
@[noinline] def tabiaCachePhysicalColumnsAcross {k : ℕ} (sources : Fin k → Fin 716) :
    Vector (Vector TabiaCachedPhysicalDiagram k) 398 :=
  Vector.ofFn (cachePhysicalDiagramAcross sources)

@[noinline] def tabiaLookupPhysicalColumnAcross {k : ℕ} (sources : Fin k → Fin 716)
    (data : Vector (Vector TabiaCachedPhysicalDiagram k) 398) (i : Fin k) :
    Vector (Fin 716 → ℤ) 398 :=
  tabiaReadStoredPhysicalColumn (sources i) (Vector.ofFn fun d => (data.get d).get i)

private theorem cache_physical_across_entry {k : ℕ} (sources : Fin k → Fin 716)
    (i : Fin k) (d : TabiaDiagram) :
    ((tabiaCachePhysicalColumnsAcross sources).get d).get i = cachePhysicalDiagram (sources i) d := by
  simp only [tabiaCachePhysicalColumnsAcross,get_prepared_vec,cachePhysicalDiagramAcross,cachePhysicalDiagram]
  have h397 : (397 : TabiaDiagram) ≠ 24 := by decide
  by_cases hc : d=24 <;> by_cases hi : d=397 <;>
    simp only [hc,hi,h397,ite_true,ite_false,get_prepared_vec,tabia_read_singleton_column_eq,
      tabia_scattered_singleton_column_eq]

theorem tabia_lookup_physical_across_eq {k : ℕ} (sources : Fin k → Fin 716) (i : Fin k) :
    tabiaLookupPhysicalColumnAcross sources (tabiaCachePhysicalColumnsAcross sources) i =
      tabiaPreparePhysicalBalancedColumn (sources i) := by
  unfold tabiaLookupPhysicalColumnAcross
  rw [← tabia_read_stored_physical_column_eq]
  apply congrArg (tabiaReadStoredPhysicalColumn (sources i))
  unfold tabiaStorePhysicalColumn
  apply congrArg Vector.ofFn
  funext d
  exact cache_physical_across_entry sources i d

private def cachePhysicalDiagramWith {k : ℕ}
    (reader : TabiaDiagram → TabiaCoreBasis → Std.HashMap (Array ℕ) ℤ)
    (sources : Fin k → Fin 716) (d : TabiaDiagram) :
    Vector TabiaCachedPhysicalDiagram k :=
  if d=24 then Vector.ofFn (fun _ => .completion)
  else if d=397 then Vector.ofFn (fun _ => .identity)
  else Vector.ofFn fun i => .counts (reader d (tabiaBalancedCore (sources i)))

/-- Use an already-checked diagram reader while retaining both closed
diagram formulas and the canonical physical source labels. -/
@[noinline] def tabiaCachePhysicalColumnsWith {k : ℕ}
    (reader : TabiaDiagram → TabiaCoreBasis → Std.HashMap (Array ℕ) ℤ)
    (sources : Fin k → Fin 716) : Vector (Vector TabiaCachedPhysicalDiagram k) 398 :=
  Vector.ofFn (cachePhysicalDiagramWith reader sources)

theorem tabia_cache_physical_columns_with_eq {k : ℕ}
    (reader : TabiaDiagram → TabiaCoreBasis → Std.HashMap (Array ℕ) ℤ)
    (h : ∀ d r, reader d r=tabiaReadSingletonColumn (tabiaPrepareSingletonDiagram d) r)
    (sources : Fin k → Fin 716) :
    tabiaCachePhysicalColumnsWith reader sources = tabiaCachePhysicalColumnsAcross sources := by
  unfold tabiaCachePhysicalColumnsWith tabiaCachePhysicalColumnsAcross
  apply congrArg Vector.ofFn
  funext d
  simp only [cachePhysicalDiagramWith,cachePhysicalDiagramAcross,h]


private def getDensePhysicalCount (t r : TabiaCoreBasis) (key : Array ℕ)
    (data : TabiaCachedPhysicalDiagram) : ℤ :=
  match data with
  | .completion => (tabiaIdentityOrCompletionEntry true r t : ℤ)
  | .identity => (tabiaIdentityOrCompletionEntry false r t : ℤ)
  | .counts counts => counts.getD key 0

/-- Cache the exact counts by physical row. Every occupation key and diagram
lookup is computed once and shared across the six tested columns. -/
@[noinline] def tabiaDensePhysicalCounts (t : Fin 716)
    (data : Vector TabiaCachedPhysicalDiagram 398) : Vector (Vector ℤ 398) 716 :=
  let source := tabiaBalancedCore t
  Vector.ofFn fun r =>
    let target := tabiaBalancedCore r
    let key := tabiaScatteredRowKey target
    Vector.ofFn fun d => getDensePhysicalCount source target key (data.get d)

theorem tabia_dense_physical_counts_get (t : Fin 716)
    (data : Vector TabiaCachedPhysicalDiagram 398) (r : Fin 716) (d : TabiaDiagram) :
    ((tabiaDensePhysicalCounts t data).get r).get d =
      (tabiaReadStoredPhysicalColumn t data).get d r := by
  simp only [tabiaDensePhysicalCounts,tabiaReadStoredPhysicalColumn,get_prepared_vec]
  cases data.get d with
  | completion => rfl
  | identity => rfl
  | counts counts =>
    exact (tabia_scattered_column_value_eq_key counts (tabiaBalancedCore r)).symm

end WernerNPT.Tabia
