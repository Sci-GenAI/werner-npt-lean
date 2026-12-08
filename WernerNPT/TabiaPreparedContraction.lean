import WernerNPT.TabiaPositiveCrossEnumeration
import Init.Data.Vector.OfFn
import Std.Data.HashMap.Lemmas
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace WernerNPT.Tabia

private abbrev TabiaPart (size : TabiaEdge → ℕ) (phase : Fin 3) :=
  (z : {z : TabiaEdge // diagramEdgePart z=phase}) → FiniteHistogram (Fin 3) (size z.val)

private def preparedMass {size : TabiaEdge → ℕ} {phase : Fin 3}
    (q : TabiaPart size phase) : ℤ :=
  ∏ z : {z : TabiaEdge // diagramEdgePart z=phase},
    ((size z.val).factorial / ∏ a : Fin 3, ((q z).val a).val.factorial : ℕ)

private def preparedProfile {size : TabiaEdge → ℕ} {phase : Fin 3}
    (q : TabiaPart size phase) (side : Bool) : TabiaProfile :=
  fun g a => ∑ z : {z : TabiaEdge // diagramEdgePart z=phase},
      ((if z.val.1=(side,g) then ((q z).val a).val else 0) +
        (if z.val.2=(side,g) then ((q z).val a).val else 0))

private abbrev profileEquiv : Fin 4 × Fin 3 ≃ Fin 12 := finProdFinEquiv

private def vectorOfProfile (p : TabiaProfile) : Vector ℕ 12 :=
  Vector.ofFn fun i => p (profileEquiv.symm i).1 (profileEquiv.symm i).2

private def profileOfVector (v : Vector ℕ 12) : TabiaProfile :=
  fun g a => v.get (profileEquiv (g,a))

private theorem profile_of_vector_of_profile (p : TabiaProfile) :
    profileOfVector (vectorOfProfile p)=p := by
  funext g a
  change (vectorOfProfile p)[(profileEquiv (g,a)).val]'((profileEquiv (g,a)).isLt) = p g a
  rw [vectorOfProfile,Vector.getElem_ofFn]
  have he : (⟨(profileEquiv (g,a)).val, (profileEquiv (g,a)).isLt⟩ : Fin 12) =
      profileEquiv (g,a) := rfl
  rw [he,profileEquiv.symm_apply_apply]

private def sideMeasure (size : TabiaEdge → ℕ) (phase : Fin 3) (side : Bool) :
    List (Vector ℕ 12 × ℤ) :=
  ((qutritPartHistogramList tabiaEdgeEquiv size (fun z => diagramEdgePart z=phase)).map fun q =>
    (vectorOfProfile (preparedProfile q side),preparedMass q))

private def momentOfMeasure (rows : List (Vector ℕ 12 × ℤ)) (cross : TabiaProfile)
    (test : TabiaProfile → ℤ) : ℤ :=
  (rows.map fun q => q.2*test (cross+profileOfVector q.1)).sum

private theorem prepared_moment_correct (d : TabiaDiagram) (phase : Fin 3) (side : Bool)
    (cross : TabiaProfile) (test : TabiaProfile → ℤ) :
    momentOfMeasure (sideMeasure (diagramGroupSize tabiaInputTransposeSites
        (tabiaDiagramPermutation d) tabiaSiteGroup) phase side) cross test =
      tabiaMomentAt d phase side cross test := by
  unfold momentOfMeasure sideMeasure tabiaMomentAt
  rw [List.map_map]
  simp_rw [Function.comp_def,profile_of_vector_of_profile]
  rfl

def tabiaEdgeSizeVector (d : TabiaDiagram) : Vector ℕ 64 :=
  Vector.ofFn fun i => diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
    tabiaSiteGroup (tabiaEdgeEquiv i)

private theorem tabia_edge_size_of_vector (d : TabiaDiagram) :
    (fun z => (tabiaEdgeSizeVector d).get (tabiaEdgeEquiv.symm z)) =
      diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup := by
  funext z
  change (tabiaEdgeSizeVector d)[(tabiaEdgeEquiv.symm z).val]'((tabiaEdgeEquiv.symm z).isLt) =
    diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup z
  rw [tabiaEdgeSizeVector,Vector.getElem_ofFn]
  have he : (⟨(tabiaEdgeEquiv.symm z).val, (tabiaEdgeEquiv.symm z).isLt⟩ : Fin 64) =
      tabiaEdgeEquiv.symm z := rfl
  rw [he,tabiaEdgeEquiv.apply_symm_apply]

private def preparedSparseTest (u : List (TabiaCoreBasis × ℤ)) :
    TabiaProfile → ℤ :=
  let keys := u.map fun t => (vectorOfProfile (tabiaCoreOccupation t.1),t.2)
  fun q =>
    let key := vectorOfProfile q
    (keys.map fun t => if t.1=key then t.2 else 0).sum

private theorem prepared_sparse_test_eq (u : List (TabiaCoreBasis × ℤ)) :
    preparedSparseTest u=occupationSparseMoment tabiaCoreOccupation u := by
  funext q
  unfold preparedSparseTest occupationSparseMoment
  simp only [List.map_map,Function.comp_def]
  have he (p q : TabiaProfile) : vectorOfProfile p=vectorOfProfile q ↔ p=q := by
    constructor
    · intro h
      simpa only [profile_of_vector_of_profile] using congrArg profileOfVector h
    · exact congrArg vectorOfProfile
  simp only [he]

def tabiaPreparedContractionFromSizes (size : TabiaEdge → ℕ)
    (u v : List (TabiaCoreBasis × ℤ)) : ℤ :=
  let left := sideMeasure size 1 false
  let right := sideMeasure size 2 true
  let testLeft := preparedSparseTest u
  let testRight := preparedSparseTest v
  ((qutritPartHistogramList tabiaEdgeEquiv size (fun z => diagramEdgePart z=0)).map fun x =>
    let crossLeft := vectorOfProfile (preparedProfile x false)
    let crossRight := vectorOfProfile (preparedProfile x true)
    preparedMass x *
      momentOfMeasure left (profileOfVector crossLeft) testLeft *
      momentOfMeasure right (profileOfVector crossRight) testRight).sum

/-- Cache the physical edge sizes and both same-side measures before
traversing crossing histograms. The certificate remains exact. -/
def tabiaEvaluatePrepared (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) : ℤ :=
  let sizes := tabiaEdgeSizeVector d
  tabiaPreparedContractionFromSizes (fun z => sizes.get (tabiaEdgeEquiv.symm z)) u v

theorem tabia_evaluate_prepared_eq (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) :
    tabiaEvaluatePrepared d u v=tabiaEvaluateContraction d u v := by
  dsimp only [tabiaEvaluatePrepared]
  rw [tabia_edge_size_of_vector]
  unfold tabiaPreparedContractionFromSizes tabiaEvaluateContraction
  simp only [profile_of_vector_of_profile,prepared_sparse_test_eq,prepared_moment_correct]
  rfl

/-- An independently checked table of group sizes is sufficient
to evaluate the sparse bilinear form without reconstructing site
permutations inside the evaluator. -/
theorem tabia_contraction_from_sizes_eq_physical (d : TabiaDiagram)
    (size : TabiaEdge → ℕ)
    (hsize : size=diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d) tabiaSiteGroup)
    (u v : List (TabiaCoreBasis × ℤ)) :
    tabiaPreparedContractionFromSizes size u v =
      diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn u) (occupationSparseColumn v) := by
  rw [← tabia_evaluate_contraction_eq_physical,← tabia_evaluate_prepared_eq]
  dsimp only [tabiaEvaluatePrepared]
  rw [tabia_edge_size_of_vector,hsize]

/-- Reuse the two side measures and enumerate only positive
crossings. Infeasible dual histograms contribute zero. -/
def tabiaEvaluateFastContraction (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) : ℤ :=
  let sizes := tabiaEdgeSizeVector d
  let size (z : TabiaEdge) := sizes.get (tabiaEdgeEquiv.symm z)
  let left := sideMeasure size 1 false
  let right := sideMeasure size 2 true
  let testLeft := preparedSparseTest u
  let testRight := preparedSparseTest v
  ((tabiaPositiveTableList d).map fun p =>
    (inferNegativeCross (tabiaPositiveColors d p)
      (fun a => (tabiaBalancedCharge a).toNat)
      (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaNegativeCrossEdge)).elim 0 fun n =>
        let x := tabiaJoinCrossTables d p n
        let crossLeft := vectorOfProfile (tabiaPartProfile d 0 x false)
        let crossRight := vectorOfProfile (tabiaPartProfile d 0 x true)
        tabiaPartMass d 0 x *
          momentOfMeasure left (profileOfVector crossLeft) testLeft *
          momentOfMeasure right (profileOfVector crossRight) testRight).sum

theorem tabia_evaluate_fast_eq (d : TabiaDiagram) (u v : List (TabiaCoreBasis × ℤ)) :
    tabiaEvaluateFastContraction d u v=tabiaEvaluatePositiveCross d u v := by
  dsimp only [tabiaEvaluateFastContraction]
  rw [tabia_edge_size_of_vector]
  simp only [profile_of_vector_of_profile,prepared_sparse_test_eq,prepared_moment_correct]
  rfl

/-- Fast integer evaluation is equal to the physical contraction
on the balanced sparse columns used by the certificate. -/
theorem tabia_fast_contraction_eq_physical (d : TabiaDiagram)
    (u v : List (TabiaCoreBasis × ℤ)) (hu : TabiaBalancedColumn u) :
    tabiaEvaluateFastContraction d u v =
      diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn u) (occupationSparseColumn v) := by
  rw [tabia_evaluate_fast_eq,tabia_evaluate_positive_cross_eq,tabia_evaluate_balanced_contraction_eq d u v hu,
    tabia_evaluate_contraction_eq_physical]

private theorem vector_get_ofFn_fin {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = f i
  rw [Vector.getElem_ofFn]

/-- Compute each left and right moment once per crossing table. The two
column families can have different sizes. -/
def tabiaEvaluateFastRectangularBatch {k l : ℕ} (d : TabiaDiagram)
    (u : Fin k → List (TabiaCoreBasis × ℤ))
    (v : Fin l → List (TabiaCoreBasis × ℤ)) : Vector (Vector ℤ l) k :=
  let sizes := tabiaEdgeSizeVector d
  let size (z : TabiaEdge) := sizes.get (tabiaEdgeEquiv.symm z)
  let left := sideMeasure size 1 false
  let right := sideMeasure size 2 true
  let testLeft := Vector.ofFn fun i => preparedSparseTest (u i)
  let testRight := Vector.ofFn fun j => preparedSparseTest (v j)
  let rows := (tabiaPositiveTableList d).map fun p =>
    (inferNegativeCross (tabiaPositiveColors d p)
      (fun a => (tabiaBalancedCharge a).toNat)
      (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaNegativeCrossEdge)).map fun n =>
      let x := tabiaJoinCrossTables d p n
      let crossLeft := vectorOfProfile (tabiaPartProfile d 0 x false)
      let crossRight := vectorOfProfile (tabiaPartProfile d 0 x true)
      (tabiaPartMass d 0 x,
        Vector.ofFn (fun i => momentOfMeasure left (profileOfVector crossLeft) (testLeft.get i)),
        Vector.ofFn (fun j => momentOfMeasure right (profileOfVector crossRight) (testRight.get j)))
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (rows.map fun row => row.elim 0 fun q => q.1 * q.2.1.get i * q.2.2.get j).sum

/-- The batch evaluator has the same entries as evaluating each
pair of columns separately. -/
theorem tabia_evaluate_fast_rectangular_batch_entry {k l : ℕ} (d : TabiaDiagram)
    (u : Fin k → List (TabiaCoreBasis × ℤ))
    (v : Fin l → List (TabiaCoreBasis × ℤ)) (i : Fin k) (j : Fin l) :
    ((tabiaEvaluateFastRectangularBatch d u v).get i).get j =
      tabiaEvaluateFastContraction d (u i) (v j) := by
  dsimp only [tabiaEvaluateFastRectangularBatch,tabiaEvaluateFastContraction]
  rw [vector_get_ofFn_fin,vector_get_ofFn_fin,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  cases h : inferNegativeCross (tabiaPositiveColors d p)
    (fun a => (tabiaBalancedCharge a).toNat)
    (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
      tabiaSiteGroup tabiaNegativeCrossEdge) <;>
    dsimp only [Option.map,Option.elim] <;>
    simp only [vector_get_ofFn_fin]

theorem tabia_fast_rectangular_batch_eq_physical {k l : ℕ} (d : TabiaDiagram)
    (u : Fin k → List (TabiaCoreBasis × ℤ)) (v : Fin l → List (TabiaCoreBasis × ℤ))
    (hu : ∀ i, TabiaBalancedColumn (u i)) (i : Fin k) (j : Fin l) :
    ((tabiaEvaluateFastRectangularBatch d u v).get i).get j =
      diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn (u i)) (occupationSparseColumn (v j)) := by
  rw [tabia_evaluate_fast_rectangular_batch_entry,tabia_fast_contraction_eq_physical d _ _ (hu i)]

/-- The square case is used for the compressed PSD tests. -/
def tabiaEvaluateFastBatch {k : ℕ} (d : TabiaDiagram)
    (u v : Fin k → List (TabiaCoreBasis × ℤ)) : Vector (Vector ℤ k) k :=
  tabiaEvaluateFastRectangularBatch d u v

theorem tabia_evaluate_fast_batch_entry {k : ℕ} (d : TabiaDiagram)
    (u v : Fin k → List (TabiaCoreBasis × ℤ)) (i j : Fin k) :
    ((tabiaEvaluateFastBatch d u v).get i).get j=tabiaEvaluateFastContraction d (u i) (v j) :=
  tabia_evaluate_fast_rectangular_batch_entry d u v i j

theorem tabia_fast_batch_eq_physical {k : ℕ} (d : TabiaDiagram)
    (u v : Fin k → List (TabiaCoreBasis × ℤ)) (hu : ∀ i, TabiaBalancedColumn (u i))
    (i j : Fin k) :
    ((tabiaEvaluateFastBatch d u v).get i).get j =
      diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn (u i)) (occupationSparseColumn (v j)) := by
  rw [tabia_evaluate_fast_batch_entry,tabia_fast_contraction_eq_physical d _ _ (hu i)]

private abbrev ProfileKey := Array ℕ
private abbrev ProfileMeasure := Std.HashMap ProfileKey ℤ

private def profileKey (p : TabiaProfile) : ProfileKey :=
  (vectorOfProfile p).toArray

private theorem profile_key_injective : Function.Injective profileKey := by
  intro p q h
  have he : vectorOfProfile p = vectorOfProfile q := Vector.toArray_inj.mp h
  simpa only [profile_of_vector_of_profile] using congrArg profileOfVector he

private def addProfileMass (m : ProfileMeasure) (term : ProfileKey × ℤ) : ProfileMeasure :=
  if term.2=0 then m else m.insert term.1 (m.getD term.1 0 + term.2)

private theorem profile_mass_add (m : ProfileMeasure) (term : ProfileKey × ℤ) (key : ProfileKey) :
    (addProfileMass m term).getD key 0 =
      m.getD key 0 + if term.1=key then term.2 else 0 := by
  by_cases hzero : term.2=0
  · simp [addProfileMass,hzero]
  · rw [addProfileMass,if_neg hzero,Std.HashMap.getD_insert]
    by_cases he : term.1=key <;> simp [he]

private theorem profile_mass_fold (terms : List (ProfileKey × ℤ))
    (m : ProfileMeasure) (key : ProfileKey) :
    (terms.foldl addProfileMass m).getD key 0 =
      m.getD key 0 + (terms.map fun term => if term.1=key then term.2 else 0).sum := by
  induction terms generalizing m with
  | nil => simp
  | cons term tail ih =>
    rw [List.foldl_cons,ih,profile_mass_add,List.map_cons,List.sum_cons,add_assoc]

private theorem profile_mass_sum_flatMap {α : Type*} (items : List α)
    (terms : α → List (ProfileKey × ℤ)) (key : ProfileKey) :
    ((items.flatMap terms).map fun term => if term.1=key then term.2 else 0).sum =
      (items.map fun a => ((terms a).map fun term => if term.1=key then term.2 else 0).sum).sum := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private def indexedSparseMeasure (v : List (TabiaCoreBasis × ℤ)) : ProfileMeasure :=
  (v.map fun t => (profileKey (tabiaCoreOccupation t.1),t.2)).foldl addProfileMass ∅

private theorem indexed_sparse_test_eq (v : List (TabiaCoreBasis × ℤ)) :
    (fun p => (indexedSparseMeasure v).getD (profileKey p) 0) = preparedSparseTest v := by
  funext p
  unfold indexedSparseMeasure
  rw [profile_mass_fold,Std.HashMap.getD_empty,zero_add,prepared_sparse_test_eq]
  simp only [occupationSparseMoment,List.map_map,Function.comp_def,profile_key_injective.eq_iff]

private def leftProfileTerms (left : List (Vector ℕ 12 × ℤ)) (cross : TabiaProfile)
    (crossMass right : ℤ) : List (ProfileKey × ℤ) :=
  if right=0 then [] else
    left.map fun t => (profileKey (cross+profileOfVector t.1),crossMass*t.2*right)

private theorem left_profile_terms_sum (left : List (Vector ℕ 12 × ℤ)) (cross : TabiaProfile)
    (crossMass right : ℤ) (r : TabiaCoreBasis) :
    ((leftProfileTerms left cross crossMass right).map fun term =>
      if term.1=profileKey (tabiaCoreOccupation r) then term.2 else 0).sum =
      crossMass * momentOfMeasure left cross (preparedSparseTest [(r,1)]) * right := by
  by_cases hz : right=0
  · simp [leftProfileTerms,hz]
  · rw [leftProfileTerms,if_neg hz]
    unfold momentOfMeasure
    simp only [List.map_map,Function.comp_def,profile_key_injective.eq_iff]
    have he (term : Vector ℕ 12 × ℤ) :
        (if cross+profileOfVector term.1=tabiaCoreOccupation r then crossMass*term.2*right else 0) =
          crossMass*(term.2*preparedSparseTest [(r,1)] (cross+profileOfVector term.1))*right := by
      unfold preparedSparseTest
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      have hi : vectorOfProfile (tabiaCoreOccupation r)=
          vectorOfProfile (cross+profileOfVector term.1) ↔
          tabiaCoreOccupation r=cross+profileOfVector term.1 := by
        constructor
        · intro h
          simpa only [profile_of_vector_of_profile] using congrArg profileOfVector h
        · exact congrArg vectorOfProfile
      simp only [hi]
      by_cases h : cross+profileOfVector term.1=tabiaCoreOccupation r
      · simp only [h,eq_self,ite_true,mul_one]
      · simp only [h,Ne.symm h,ite_false,mul_zero,zero_mul]
    simp only [he]
    induction left with
    | nil => simp
    | cons term rest ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,add_mul,ih]

/-- One physical right column gives all left rows in a single pass
through the feasible crossing tables. Equal occupations are added
in the profile map as their contributions are visited. -/
def tabiaScatteredColumnMeasure (d : TabiaDiagram)
    (v : List (TabiaCoreBasis × ℤ)) : Std.HashMap (Array ℕ) ℤ :=
  let sizes := tabiaEdgeSizeVector d
  let size (z : TabiaEdge) := sizes.get (tabiaEdgeEquiv.symm z)
  let left := sideMeasure size 1 false
  let right := sideMeasure size 2 true
  let test := indexedSparseMeasure v
  let terms := (tabiaPositiveTableList d).flatMap fun p =>
    (inferNegativeCross (tabiaPositiveColors d p)
      (fun a => (tabiaBalancedCharge a).toNat)
      (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaNegativeCrossEdge)).elim [] fun n =>
        let x := tabiaJoinCrossTables d p n
        leftProfileTerms left (tabiaPartProfile d 0 x false) (tabiaPartMass d 0 x)
          (momentOfMeasure right (tabiaPartProfile d 0 x true) (fun p => test.getD (profileKey p) 0))
  terms.foldl addProfileMass ∅

/-- Read a row from a previously accumulated physical column. -/
def tabiaScatteredColumnValue (rows : Std.HashMap (Array ℕ) ℤ) (r : TabiaCoreBasis) : ℤ :=
  rows.getD (profileKey (tabiaCoreOccupation r)) 0

def tabiaEvaluateScatteredColumn (d : TabiaDiagram)
    (v : List (TabiaCoreBasis × ℤ)) (r : TabiaCoreBasis) : ℤ :=
  tabiaScatteredColumnValue (tabiaScatteredColumnMeasure d v) r

theorem tabia_scattered_column_eq_fast (d : TabiaDiagram) (v : List (TabiaCoreBasis × ℤ))
    (r : TabiaCoreBasis) :
    tabiaEvaluateScatteredColumn d v r = tabiaEvaluateFastContraction d [(r,1)] v := by
  unfold tabiaEvaluateScatteredColumn tabiaScatteredColumnValue tabiaScatteredColumnMeasure
    tabiaEvaluateFastContraction
  dsimp only
  rw [indexed_sparse_test_eq,profile_mass_fold,Std.HashMap.getD_empty,zero_add,profile_mass_sum_flatMap]
  simp only [profile_of_vector_of_profile]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  cases inferNegativeCross (tabiaPositiveColors d p)
    (fun a => (tabiaBalancedCharge a).toNat)
    (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
      tabiaSiteGroup tabiaNegativeCrossEdge) <;>
    simp only [Option.elim,List.map_nil,List.sum_nil,left_profile_terms_sum]

theorem tabia_scattered_column_eq_physical (d : TabiaDiagram) (v : List (TabiaCoreBasis × ℤ))
    (r : TabiaCoreBasis) (hr : TabiaBalancedColumn [(r,1)]) :
    tabiaEvaluateScatteredColumn d v r =
      diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn [(r,1)])
        (occupationSparseColumn v) := by
  rw [tabia_scattered_column_eq_fast,tabia_fast_contraction_eq_physical d _ _ hr]

private def indexedRightMeasure (rows : List (Vector ℕ 12 × ℤ)) : ProfileMeasure :=
  (rows.map fun row => (profileKey (profileOfVector row.1),row.2)).foldl addProfileMass ∅

private def residualRightMass (right : ProfileMeasure)
    (cross target : TabiaProfile) : ℤ :=
  if ∀ g a, cross g a ≤ target g a then
    right.getD (profileKey (fun g a => target g a - cross g a)) 0
  else 0

private theorem profile_add_iff_residual (cross target x : TabiaProfile)
    (h : ∀ g a, cross g a ≤ target g a) :
    target=cross+x ↔ x=(fun g a => target g a - cross g a) := by
  constructor
  · intro he
    funext g a
    have e := congrFun (congrFun he g) a
    change target g a = cross g a + x g a at e
    omega
  · intro he
    rw [he]
    funext g a
    change target g a=cross g a+(target g a-cross g a)
    have hga := h g a
    omega

private theorem moment_singleton_eq_residual (rows : List (Vector ℕ 12 × ℤ))
    (cross : TabiaProfile) (r : TabiaCoreBasis) :
    momentOfMeasure rows cross (fun p => (indexedSparseMeasure [(r,1)]).getD (profileKey p) 0) =
      residualRightMass (indexedRightMeasure rows) cross (tabiaCoreOccupation r) := by
  rw [indexed_sparse_test_eq,prepared_sparse_test_eq]
  unfold momentOfMeasure occupationSparseMoment
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mul_ite,mul_one,mul_zero]
  let target := tabiaCoreOccupation r
  change ((rows.map fun q => if target=cross+profileOfVector q.1 then q.2 else 0).sum) =
    residualRightMass (indexedRightMeasure rows) cross target
  by_cases h : ∀ g a, cross g a ≤ target g a
  · simp only [residualRightMass,if_pos h,indexedRightMeasure,profile_mass_fold,
      Std.HashMap.getD_empty,zero_add,List.map_map,Function.comp_def,profile_key_injective.eq_iff,
      profile_add_iff_residual cross target _ h]
  · simp only [residualRightMass,if_neg h]
    have hn (x : TabiaProfile) : target ≠ cross+x := by
      intro he
      apply h
      intro g a
      have e := congrFun (congrFun he g) a
      change target g a = cross g a + x g a at e
      omega
    simp [hn]

/-- Read a single right occupation by looking up its residual
profile rather than traversing all right-side histograms for every
crossing table. -/
@[noinline] def tabiaScatteredSingletonColumnMeasure (d : TabiaDiagram)
    (r : TabiaCoreBasis) : Std.HashMap (Array ℕ) ℤ :=
  let sizes := tabiaEdgeSizeVector d
  let size (z : TabiaEdge) := sizes.get (tabiaEdgeEquiv.symm z)
  let left := sideMeasure size 1 false
  let right := indexedRightMeasure (sideMeasure size 2 true)
  let target := tabiaCoreOccupation r
  let terms := (tabiaPositiveTableList d).flatMap fun p =>
    (inferNegativeCross (tabiaPositiveColors d p)
      (fun a => (tabiaBalancedCharge a).toNat)
      (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
        tabiaSiteGroup tabiaNegativeCrossEdge)).elim [] fun n =>
        let x := tabiaJoinCrossTables d p n
        leftProfileTerms left (tabiaPartProfile d 0 x false) (tabiaPartMass d 0 x)
          (residualRightMass right (tabiaPartProfile d 0 x true) target)
  terms.foldl addProfileMass ∅

theorem tabia_scattered_singleton_column_eq (d : TabiaDiagram) (r : TabiaCoreBasis) :
    tabiaScatteredSingletonColumnMeasure d r = tabiaScatteredColumnMeasure d [(r,1)] := by
  simp only [tabiaScatteredSingletonColumnMeasure,tabiaScatteredColumnMeasure,
    moment_singleton_eq_residual]

private structure CrossingSummary where
  left : TabiaProfile
  right : TabiaProfile
  mass : ℤ

private def crossingSummary (d : TabiaDiagram) (p : TabiaPositiveTable d) :
    Option CrossingSummary :=
  (inferNegativeCross (tabiaPositiveColors d p)
    (fun a => (tabiaBalancedCharge a).toNat)
    (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
      tabiaSiteGroup tabiaNegativeCrossEdge)).map fun n =>
        let x := tabiaJoinCrossTables d p n
        ⟨tabiaPartProfile d 0 x false,tabiaPartProfile d 0 x true,tabiaPartMass d 0 x⟩

/-- Fixed histogram data for one occupation diagram, reusable across
different singleton input columns of the certificate. -/
structure TabiaPreparedSingletonDiagram where
  leftProfiles : List (Vector ℕ 12 × ℤ)
  rightProfiles : Std.HashMap (Array ℕ) ℤ
  crossings : List CrossingSummary

@[noinline] def tabiaPrepareSingletonDiagram (d : TabiaDiagram) : TabiaPreparedSingletonDiagram :=
  let sizes := tabiaEdgeSizeVector d
  let size (z : TabiaEdge) := sizes.get (tabiaEdgeEquiv.symm z)
  ⟨sideMeasure size 1 false,indexedRightMeasure (sideMeasure size 2 true),
    (tabiaPositiveTableList d).filterMap (crossingSummary d)⟩

@[noinline] def tabiaReadSingletonColumn (data : TabiaPreparedSingletonDiagram)
    (r : TabiaCoreBasis) : Std.HashMap (Array ℕ) ℤ :=
  let target := tabiaCoreOccupation r
  let terms := data.crossings.flatMap fun x =>
    leftProfileTerms data.leftProfiles x.left x.mass
      (residualRightMass data.rightProfiles x.right target)
  terms.foldl addProfileMass ∅

private theorem flat_map_filter_map {α β γ : Type*} (xs : List α)
    (f : α → Option β) (g : β → List γ) :
    (xs.filterMap f).flatMap g = xs.flatMap (fun x => (f x).elim [] g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [List.filterMap,h,ih]

/-- Sharing prepared crossing tables across columns keeps the exact
physical count map unchanged. -/
theorem tabia_read_singleton_column_eq (d : TabiaDiagram) (r : TabiaCoreBasis) :
    tabiaReadSingletonColumn (tabiaPrepareSingletonDiagram d) r =
      tabiaScatteredSingletonColumnMeasure d r := by
  unfold tabiaReadSingletonColumn tabiaPrepareSingletonDiagram tabiaScatteredSingletonColumnMeasure
  simp only [flat_map_filter_map]
  apply congrArg (fun f => ((tabiaPositiveTableList d).flatMap f).foldl addProfileMass ∅)
  funext p
  unfold crossingSummary
  cases inferNegativeCross (tabiaPositiveColors d p)
    (fun a => (tabiaBalancedCharge a).toNat)
    (diagramGroupSize tabiaInputTransposeSites (tabiaDiagramPermutation d)
      tabiaSiteGroup tabiaNegativeCrossEdge) <;> rfl

/-- A finite array representation of the occupation counts and
crossing shifts. Its equality can be decided before the data are
reused by other certificate jobs. -/
structure TabiaPackedCrossing where
  left : Vector ℕ 12
  right : Vector ℕ 12
  mass : ℤ
  deriving DecidableEq

structure TabiaPackedSingletonDiagram where
  left : List (Vector ℕ 12 × ℤ)
  right : List (Vector ℕ 12 × ℤ)
  crossings : List TabiaPackedCrossing
  deriving DecidableEq

private def packCrossing (x : CrossingSummary) : TabiaPackedCrossing :=
  ⟨vectorOfProfile x.left, vectorOfProfile x.right, x.mass⟩

private def unpackCrossing (x : TabiaPackedCrossing) : CrossingSummary :=
  ⟨profileOfVector x.left, profileOfVector x.right, x.mass⟩

private theorem unpack_crossing_pack (x : CrossingSummary) :
    unpackCrossing (packCrossing x) = x := by
  cases x
  simp only [unpackCrossing,packCrossing,profile_of_vector_of_profile]

@[noinline] def tabiaPackSingletonDiagram (d : TabiaDiagram) : TabiaPackedSingletonDiagram :=
  let sizes := tabiaEdgeSizeVector d
  let size (z : TabiaEdge) := sizes.get (tabiaEdgeEquiv.symm z)
  ⟨sideMeasure size 1 false, sideMeasure size 2 true,
    ((tabiaPositiveTableList d).filterMap (crossingSummary d)).map packCrossing⟩

@[noinline] def tabiaUnpackSingletonDiagram (x : TabiaPackedSingletonDiagram) :
    TabiaPreparedSingletonDiagram :=
  ⟨x.left, indexedRightMeasure x.right, x.crossings.map unpackCrossing⟩

private theorem unpack_crossings_pack (xs : List CrossingSummary) :
    (xs.map packCrossing).map unpackCrossing=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,unpack_crossing_pack,ih]

/-- The serialized finite data decode to exactly the prepared
physical diagram used in the verified column checker. -/
theorem tabia_unpack_packed_singleton_eq (d : TabiaDiagram) :
    tabiaUnpackSingletonDiagram (tabiaPackSingletonDiagram d) = tabiaPrepareSingletonDiagram d := by
  unfold tabiaUnpackSingletonDiagram tabiaPackSingletonDiagram tabiaPrepareSingletonDiagram
  simp only [unpack_crossings_pack]

private theorem packed_profile_get (p : TabiaProfile) (i : Fin 12) :
    (vectorOfProfile p).get i=p (profileEquiv.symm i).1 (profileEquiv.symm i).2 := by
  change (Vector.ofFn _)[i.val]'(i.isLt) = _
  rw [Vector.getElem_ofFn]

private theorem vector_of_profile_of_vector (v : Vector ℕ 12) :
    vectorOfProfile (profileOfVector v)=v := by
  apply Vector.ext
  intro i hi
  let j : Fin 12 := ⟨i,hi⟩
  change (vectorOfProfile (profileOfVector v)).get j=v.get j
  rw [packed_profile_get]
  change v.get (profileEquiv ((profileEquiv.symm j).1,(profileEquiv.symm j).2))=v.get j
  rw [Prod.eta,profileEquiv.apply_symm_apply]

private theorem zip_profiles {f : ℕ → ℕ → ℕ} (p q : TabiaProfile) :
    Vector.zipWith f (vectorOfProfile p) (vectorOfProfile q) =
      vectorOfProfile (fun g a => f (p g a) (q g a)) := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_zipWith, vectorOfProfile, Vector.getElem_ofFn]

private theorem compare_packed_profiles (p q : TabiaProfile) :
    (∀ i, (vectorOfProfile p).get i ≤ (vectorOfProfile q).get i) ↔
    ∀ g a, p g a ≤ q g a := by
  simp only [packed_profile_get]
  constructor
  · intro h g a
    simpa only [profileEquiv.symm_apply_apply] using h (profileEquiv (g,a))
  · intro h i
    exact h (profileEquiv.symm i).1 (profileEquiv.symm i).2

private def packedResidualMass (right : ProfileMeasure) (cross target : Vector ℕ 12) : ℤ :=
  if ∀ i, cross.get i ≤ target.get i then
    right.getD (Vector.zipWith Nat.sub target cross).toArray 0
  else 0

private theorem packed_residual_eq (right : ProfileMeasure) (cross target : Vector ℕ 12) :
    packedResidualMass right cross target =
      residualRightMass right (profileOfVector cross) (profileOfVector target) := by
  let p := profileOfVector cross
  let q := profileOfVector target
  have hp : vectorOfProfile p = cross := vector_of_profile_of_vector cross
  have hq : vectorOfProfile q = target := vector_of_profile_of_vector target
  rw [← hp,← hq]
  by_cases h : ∀ g a, p g a ≤ q g a
  · have hv := (compare_packed_profiles p q).mpr h
    simp only [packedResidualMass,residualRightMass,profile_of_vector_of_profile,
      if_pos h,if_pos hv,zip_profiles,profileKey]
    rfl
  · have hn (hv : ∀ i, (vectorOfProfile p).get i ≤ (vectorOfProfile q).get i) : False :=
      h ((compare_packed_profiles p q).mp hv)
    simp only [packedResidualMass,residualRightMass,profile_of_vector_of_profile,if_neg h,if_neg hn]

private def packedLeftProfileTerms (left : List (Vector ℕ 12 × ℤ)) (cross : Vector ℕ 12)
    (crossMass right : ℤ) : List (ProfileKey × ℤ) :=
  if right=0 then [] else
    left.map fun t => ((Vector.zipWith Nat.add cross t.1).toArray,crossMass*t.2*right)

private theorem packed_left_terms_eq (left : List (Vector ℕ 12 × ℤ)) (cross : Vector ℕ 12)
    (crossMass right : ℤ) :
    packedLeftProfileTerms left cross crossMass right =
      leftProfileTerms left (profileOfVector cross) crossMass right := by
  unfold packedLeftProfileTerms leftProfileTerms
  by_cases h : right=0
  · simp only [h,ite_true]
  · rw [if_neg h,if_neg h]
    apply List.map_congr_left
    intro t _
    have hAdd : (Vector.zipWith Nat.add cross t.1).toArray =
        profileKey (profileOfVector cross + profileOfVector t.1) := by
      change (Vector.zipWith Nat.add cross t.1).toArray =
        (vectorOfProfile (profileOfVector cross + profileOfVector t.1)).toArray
      apply congrArg Vector.toArray
      rw [← vector_of_profile_of_vector cross,← vector_of_profile_of_vector t.1,
        zip_profiles,profile_of_vector_of_profile,profile_of_vector_of_profile]
      rfl
    rw [hAdd]

/-- Read the exact column from array-encoded crossing shifts, without
converting individual coordinates back into dependent functions on
each histogram lookup. -/
@[noinline] def tabiaReadPackedSingletonColumn (data : TabiaPackedSingletonDiagram)
    (r : TabiaCoreBasis) : Std.HashMap (Array ℕ) ℤ :=
  let right := indexedRightMeasure data.right
  let target := vectorOfProfile (tabiaCoreOccupation r)
  let terms := data.crossings.flatMap fun x =>
    packedLeftProfileTerms data.left x.left x.mass (packedResidualMass right x.right target)
  terms.foldl addProfileMass ∅

theorem tabia_read_packed_singleton_eq (data : TabiaPackedSingletonDiagram) (r : TabiaCoreBasis) :
    tabiaReadPackedSingletonColumn data r =
      tabiaReadSingletonColumn (tabiaUnpackSingletonDiagram data) r := by
  unfold tabiaReadPackedSingletonColumn tabiaReadSingletonColumn
  simp only [tabiaUnpackSingletonDiagram,List.flatMap_map,Function.comp_def,unpackCrossing,
    packed_left_terms_eq,packed_residual_eq,profile_of_vector_of_profile]


/-- The row key can be shared across all diagrams at the same occupation. -/
def tabiaScatteredRowKey (r : TabiaCoreBasis) : Array ℕ :=
  profileKey (tabiaCoreOccupation r)

theorem tabia_scattered_column_value_eq_key (data : Std.HashMap (Array ℕ) ℤ)
    (r : TabiaCoreBasis) :
    tabiaScatteredColumnValue data r = data.getD (tabiaScatteredRowKey r) 0 := rfl

end WernerNPT.Tabia
