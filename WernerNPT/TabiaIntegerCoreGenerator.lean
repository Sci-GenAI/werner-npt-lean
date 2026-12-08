import WernerNPT.TabiaCoreRaisingGenerator
import WernerNPT.TabiaSparseColorMove
import WernerNPT.TabiaSparseMatrixContraction

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

private def colorInt (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun x y => if x=i ∧ y=j then 1 else 0

private abbrev WordOccupation := FiniteHistogram (Fin 3) (Fintype.card (Fin 12))

private def occupationIntWord (i j : Fin 3) : Matrix WordOccupation WordOccupation ℤ :=
  Matrix.of fun target source =>
    if ∀ a : Fin 3, (target.val a).val+(if j=a then 1 else 0) =
        (source.val a).val+(if i=a then 1 else 0)
    then ((target.val i).val : ℤ) else 0

private def occupationInt (i j : Fin 3) : Matrix TabiaSymmetricInput TabiaSymmetricInput ℤ :=
  occupationIntWord i j

/-- The exact signed raising generator in the unnormalized core
occupation basis. Its entries can be evaluated as integers. -/
def tabiaCoreGeneratorInt (i j : Fin 3) : Matrix TabiaCoreBasis TabiaCoreBasis ℤ :=
  ((((1 : Matrix TabiaSymmetricInput TabiaSymmetricInput ℤ) ⊗ₖ occupationInt i j) -
      (occupationInt j i ⊗ₖ (1 : Matrix TabiaSymmetricInput TabiaSymmetricInput ℤ))) ⊗ₖ
      (1 : Matrix TabiaOutputColors TabiaOutputColors ℤ)) +
    ((1 : Matrix (TabiaSymmetricInput × TabiaSymmetricInput)
        (TabiaSymmetricInput × TabiaSymmetricInput) ℤ) ⊗ₖ
      ((colorInt i j ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)) +
        ((1 : Matrix (Fin 3) (Fin 3) ℤ) ⊗ₖ colorInt i j)))

private theorem cast_kronecker {m n p q : Type*} (A : Matrix m n ℤ) (B : Matrix p q ℤ) :
    (A ⊗ₖ B).map (Int.castRingHom ℂ) =
      (A.map (Int.castRingHom ℂ)) ⊗ₖ (B.map (Int.castRingHom ℂ)) := by
  apply Matrix.ext
  intro r t
  change (Int.castRingHom ℂ) (A r.1 t.1 * B r.2 t.2) =
    (Int.castRingHom ℂ) (A r.1 t.1) * (Int.castRingHom ℂ) (B r.2 t.2)
  exact map_mul _ _ _

private theorem cast_add {m n : Type*} (A B : Matrix m n ℤ) :
    (A + B).map (Int.castRingHom ℂ) = A.map (Int.castRingHom ℂ) + B.map (Int.castRingHom ℂ) := by
  apply Matrix.ext
  intro r t
  exact map_add (Int.castRingHom ℂ) (A r t) (B r t)

private theorem cast_sub {m n : Type*} (A B : Matrix m n ℤ) :
    (A - B).map (Int.castRingHom ℂ) = A.map (Int.castRingHom ℂ) - B.map (Int.castRingHom ℂ) := by
  apply Matrix.ext
  intro r t
  exact map_sub (Int.castRingHom ℂ) (A r t) (B r t)

private theorem cast_identity {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℤ).map (Int.castRingHom ℂ) = 1 :=
  Matrix.map_one (Int.castRingHom ℂ) (map_zero _) (map_one _)

private theorem cast_color (i j : Fin 3) :
    (colorInt i j).map (Int.castRingHom ℂ) = tabiaColorGenerator i j := by
  apply Matrix.ext
  intro r t
  simp only [colorInt,tabiaColorGenerator,Matrix.map_apply,Matrix.of_apply]
  split_ifs <;> simp only [map_one,map_zero]

private theorem cast_occupation_word (i j : Fin 3) :
    (occupationIntWord i j).map (Int.castRingHom ℂ) = tabiaOccupationGenerator (ι := Fin 12) i j := by
  apply Matrix.ext
  intro r t
  rw [Matrix.map_apply]
  unfold occupationIntWord tabiaOccupationGenerator
  simp only [Matrix.of_apply]
  split_ifs <;> simp only [Int.coe_castRingHom,Int.cast_natCast,map_zero]

private theorem cast_occupation (i j : Fin 3) :
    (occupationInt i j).map (Int.castRingHom ℂ) = tabiaOccupationGenerator (ι := Fin 12) i j :=
  cast_occupation_word i j

/-- Promotion of the integer generator agrees with the generator
intertwined with the physical word action. -/
theorem tabia_core_generator_int_eq (i j : Fin 3) :
    (tabiaCoreGeneratorInt i j).map (Int.castRingHom ℂ) = tabiaCoreOccupationGenerator i j := by
  simp only [tabiaCoreGeneratorInt,cast_add,cast_sub,cast_kronecker,
    cast_identity,cast_occupation,cast_color]
  rfl

/-- The signed occupation change for a color generator. -/
def tabiaColorChargeStep (i j : Fin 3) : TabiaWeight :=
  fun a => (if i = a then 1 else 0) - (if j = a then 1 else 0)

private theorem delta_eq_of_ne_zero {A : Type*} [DecidableEq A] (a b : A)
    (h : (if a = b then (1 : ℤ) else 0) ≠ 0) : a = b := by
  by_contra hn
  exact h (if_neg hn)

private theorem color_eq_of_ne_zero (i j a b : Fin 3)
    (h : colorInt i j a b ≠ 0) : a = i ∧ b = j := by
  by_contra hn
  exact h (if_neg hn)

private theorem occupation_eq_of_ne_zero (i j : Fin 3) (a b : TabiaSymmetricInput)
    (h : occupationInt i j a b ≠ 0) (k : Fin 3) :
    (a.val k).val + (if j = k then 1 else 0) =
      (b.val k).val + (if i = k then 1 else 0) := by
  by_contra hn
  apply h
  have hn' : ¬ ∀ l : Fin 3, (a.val l).val + (if j = l then 1 else 0) =
      (b.val l).val + (if i = l then 1 else 0) := fun h => hn (h k)
  change (if ∀ l : Fin 3, (a.val l).val + (if j = l then 1 else 0) =
    (b.val l).val + (if i = l then 1 else 0) then ((a.val i).val : ℤ) else 0) = 0
  exact if_neg hn'

/-- Every nonzero entry of the physical generator shifts the signed
occupation by the same root, including on the dual Alice input. -/
theorem tabia_integer_core_generator_weight_shift (i j : Fin 3) (target source : TabiaCoreBasis)
    (h : tabiaCoreGeneratorInt i j target source ≠ 0) :
    tabiaCoreWeight target = tabiaCoreWeight source + tabiaColorChargeStep i j := by
  rcases target with ⟨⟨a,b⟩,x,y⟩
  rcases source with ⟨⟨c,d⟩,u,v⟩
  simp only [tabiaCoreGeneratorInt, Matrix.kroneckerMap_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, Prod.fst, Prod.snd, sub_mul, mul_add] at h
  let bob := (if a=c then (1 : ℤ) else 0) * occupationInt i j b d *
    (if (x,y)=(u,v) then 1 else 0)
  let alice := occupationInt j i a c * (if b=d then (1 : ℤ) else 0) *
    (if (x,y)=(u,v) then 1 else 0)
  let first := (if (a,b)=(c,d) then (1 : ℤ) else 0) *
    (colorInt i j x u * (if y=v then 1 else 0))
  let second := (if (a,b)=(c,d) then (1 : ℤ) else 0) *
    ((if x=u then 1 else 0) * colorInt i j y v)
  change bob - alice + (first + second) ≠ 0 at h
  have hCase : bob ≠ 0 ∨ alice ≠ 0 ∨ first ≠ 0 ∨ second ≠ 0 := by
    by_contra! hz
    simp only [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, sub_zero, add_zero, ne_eq, not_true_eq_false] at h
  rcases hCase with hb | ha | hx | hy
  · obtain ⟨hb',h₃⟩ := mul_ne_zero_iff.mp hb
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hb'
    have hac := delta_eq_of_ne_zero a c h₁
    have hxy := delta_eq_of_ne_zero (x,y) (u,v) h₃
    funext k
    have hm := occupation_eq_of_ne_zero i j b d h₂ k
    simp only [Pi.add_apply, tabiaColorChargeStep, tabia_core_weight_entry, Prod.fst, Prod.snd,
      hac, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]
    by_cases hi : i=k <;> by_cases hj : j=k <;>
      simp only [hi, hj, ite_true, ite_false] at hm ⊢ <;> omega
  · obtain ⟨ha',h₃⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha'
    have hbd := delta_eq_of_ne_zero b d h₂
    have hxy := delta_eq_of_ne_zero (x,y) (u,v) h₃
    funext k
    have hm := occupation_eq_of_ne_zero j i a c h₁ k
    simp only [Pi.add_apply, tabiaColorChargeStep, tabia_core_weight_entry, Prod.fst, Prod.snd,
      hbd, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]
    by_cases hi : i=k <;> by_cases hj : j=k <;>
      simp only [hi, hj, ite_true, ite_false] at hm ⊢ <;> omega
  · obtain ⟨h₁,hx'⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp hx'
    have hInput := delta_eq_of_ne_zero (a,b) (c,d) h₁
    obtain ⟨hxi,huj⟩ := color_eq_of_ne_zero i j x u h₂
    have hyv := delta_eq_of_ne_zero y v h₃
    funext k
    simp only [Pi.add_apply, tabiaColorChargeStep, tabia_core_weight_entry, Prod.fst, Prod.snd,
      (Prod.mk.inj hInput).1, (Prod.mk.inj hInput).2, hxi, huj, hyv]
    omega
  · obtain ⟨h₁,hy'⟩ := mul_ne_zero_iff.mp hy
    obtain ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp hy'
    have hInput := delta_eq_of_ne_zero (a,b) (c,d) h₁
    have hxu := delta_eq_of_ne_zero x u h₂
    obtain ⟨hyi,hvj⟩ := color_eq_of_ne_zero i j y v h₃
    funext k
    simp only [Pi.add_apply, tabiaColorChargeStep, tabia_core_weight_entry, Prod.fst, Prod.snd,
      (Prod.mk.inj hInput).1, (Prod.mk.inj hInput).2, hxu, hyi, hvj]
    omega


private def inputMoveList (put : TabiaSymmetricInput → TabiaCoreBasis)
    (s : TabiaSymmetricInput) (i j : Fin 3) (sign : ℤ) : List (TabiaCoreBasis × ℤ) :=
  if hj : 0 < (s.val j).val then
    [(put (tabiaMoveHistogram s i j hj), sign * ((s.val i).val+1 : ℕ))]
  else []

private theorem occupation_int_single (s t : TabiaSymmetricInput) (i j : Fin 3) (hij : i ≠ j) :
    occupationInt i j t s =
      if hj : 0 < (s.val j).val then
        if tabiaMoveHistogram s i j hj = t then (((s.val i).val + 1 : ℕ) : ℤ) else 0
      else 0 := by
  change (if ∀ k : Fin 3, (t.val k).val + (if j=k then 1 else 0) =
    (s.val k).val + (if i=k then 1 else 0) then ((t.val i).val : ℤ) else 0) = _
  by_cases hj : 0 < (s.val j).val
  · rw [dif_pos hj]
    by_cases he : tabiaMoveHistogram s i j hj = t
    · have ht := (tabia_move_histogram_unique s t i j hj).mpr he.symm
      have hm := ht i
      simp [hij.symm] at hm
      rw [if_pos ht, if_pos he, hm]
    · rw [if_neg, if_neg he]
      exact fun h => he ((tabia_move_histogram_unique s t i j hj).mp h).symm
  · rw [dif_neg hj, if_neg]
    exact fun h => hj (tabia_move_histogram_source_pos s t i j hij h)

private theorem input_move_list_eval (put : TabiaSymmetricInput → TabiaCoreBasis)
    (s t : TabiaSymmetricInput) (i j : Fin 3) (hij : i≠j) (sign : ℤ)
    (r : TabiaCoreBasis) (ok : Prop) [Decidable ok]
    (hPut : ∀ a, put a = r ↔ ok ∧ a=t) :
    occupationSparseColumn (inputMoveList put s i j sign) r =
      if ok then sign * occupationInt i j t s else 0 := by
  rw [occupation_int_single s t i j hij]
  unfold inputMoveList
  by_cases hj : 0 < (s.val j).val
  · rw [dif_pos hj, dif_pos hj]
    simp only [occupationSparseColumn, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hPut, Prod.fst, Prod.snd, ite_and, mul_ite, mul_zero]
  · rw [dif_neg hj, dif_neg hj]
    simp [occupationSparseColumn]

private def outputMoveList (r : TabiaCoreBasis) (old expected : Fin 3) :
    List (TabiaCoreBasis × ℤ) :=
  if old=expected then [(r,1)] else []

private theorem output_move_list_eval (r t : TabiaCoreBasis) (old expected : Fin 3) :
    occupationSparseColumn (outputMoveList r old expected) t =
      if old=expected ∧ r=t then 1 else 0 := by
  by_cases h : old=expected <;> simp [outputMoveList, occupationSparseColumn,h]

/-- The actual integer generator has four sparse contributions per
input occupation, one for each physical register. -/
def tabiaSparseGeneratorColumn (i j : Fin 3) (s : TabiaCoreBasis) : List (TabiaCoreBasis × ℤ) :=
  inputMoveList (fun b => ((s.1.1,b),s.2)) s.1.2 i j 1 ++
  inputMoveList (fun a => ((a,s.1.2),s.2)) s.1.1 j i (-1) ++
  outputMoveList (s.1,(i,s.2.2)) s.2.1 j ++
  outputMoveList (s.1,(s.2.1,i)) s.2.2 j

set_option maxHeartbeats 1200000 in
/-- The sparse column is exactly the physical generator, including
the dual sign on Alice's input. -/
theorem tabia_sparse_generator_column_eq (i j : Fin 3) (hij : i≠j)
    (r s : TabiaCoreBasis) :
    occupationSparseColumn (tabiaSparseGeneratorColumn i j s) r = tabiaCoreGeneratorInt i j r s := by
  rcases r with ⟨⟨a,b⟩,x,y⟩
  rcases s with ⟨⟨c,d⟩,u,v⟩
  let r : TabiaCoreBasis := ((a,b),(x,y))
  have hp (k : TabiaSymmetricInput) : ((c,k),(u,v))=r ↔ (a=c ∧ (x,y)=(u,v)) ∧ k=b := by
    simp only [r, Prod.mk.injEq]
    aesop
  have hn (k : TabiaSymmetricInput) : ((k,d),(u,v))=r ↔ (b=d ∧ (x,y)=(u,v)) ∧ k=a := by
    simp only [r, Prod.mk.injEq]
    aesop
  have hBob := input_move_list_eval (fun k => ((c,k),(u,v))) d b i j hij 1 r _ hp
  have hAlice := input_move_list_eval (fun k => ((k,d),(u,v))) c a j i hij.symm (-1) r _ hn
  have hAppend (p q : List (TabiaCoreBasis × ℤ)) :
      occupationSparseColumn (p++q) r =
        occupationSparseColumn p r + occupationSparseColumn q r := by
    simp [occupationSparseColumn]
  unfold tabiaSparseGeneratorColumn
  change occupationSparseColumn (_ ++ _ ++ _ ++ _) r = _
  simp only [hAppend, hBob, hAlice, output_move_list_eval, one_mul, neg_one_mul]
  simp only [tabiaCoreGeneratorInt, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.kroneckerMap_apply, Prod.fst, Prod.snd, colorInt, Matrix.of_apply, sub_mul, mul_add]
  have h₁ :
      (if a=c ∧ (x,y)=(u,v) then occupationInt i j b d else 0) =
        (if a=c then (1 : ℤ) else 0) * occupationInt i j b d *
          (if (x,y)=(u,v) then 1 else 0) := by
    by_cases ha : a=c <;> by_cases hy : (x,y)=(u,v) <;> simp [ha, hy]
  have h₂ :
      (if b=d ∧ (x,y)=(u,v) then -occupationInt j i a c else 0) =
        -(occupationInt j i a c * (if b=d then 1 else 0) *
          (if (x,y)=(u,v) then 1 else 0)) := by
    by_cases hb : b=d <;> by_cases hy : (x,y)=(u,v) <;> simp [hb, hy]
  have h₃ :
      (if u=j ∧ ((c,d),(i,v))=r then (1 : ℤ) else 0) =
        (if (a,b)=(c,d) then (1 : ℤ) else 0) *
          ((if x=i ∧ u=j then 1 else 0) * (if y=v then 1 else 0)) := by
    have he : (u=j ∧ ((c,d),(i,v))=r) ↔
        (a,b)=(c,d) ∧ (x=i ∧ u=j) ∧ y=v := by
      simp only [r, Prod.mk.injEq]
      aesop
    simp only [he]
    by_cases hab : (a,b)=(c,d) <;> by_cases hxi : x=i <;>
      by_cases huj : u=j <;> by_cases hyv : y=v <;> simp only [hab, hxi, huj, hyv, and_true, and_false, true_and, false_and,
        ite_true, ite_false, mul_zero, zero_mul, one_mul, mul_one]
  have h₄ :
      (if v=j ∧ ((c,d),(u,i))=r then (1 : ℤ) else 0) =
        (if (a,b)=(c,d) then (1 : ℤ) else 0) *
          ((if x=u then 1 else 0) * (if y=i ∧ v=j then 1 else 0)) := by
    have he : (v=j ∧ ((c,d),(u,i))=r) ↔
        (a,b)=(c,d) ∧ x=u ∧ (y=i ∧ v=j) := by
      simp only [r, Prod.mk.injEq]
      aesop
    simp only [he]
    by_cases hab : (a,b)=(c,d) <;> by_cases hxu : x=u <;>
      by_cases hyi : y=i <;> by_cases hvj : v=j <;> simp only [hab, hxu, hyi, hvj, and_true, and_false, true_and, false_and,
        ite_true, ite_false, mul_zero, zero_mul, one_mul, mul_one]
  simp only [h₁, h₂, h₃, h₄, sub_eq_add_neg]
  abel

/-- Apply a root generator to a sparse vector by distributing its
coefficients over the four physical transitions. -/
def tabiaSparseGeneratorApply (i j : Fin 3) (v : List (TabiaCoreBasis × ℤ)) :
    List (TabiaCoreBasis × ℤ) :=
  v.flatMap fun p => (tabiaSparseGeneratorColumn i j p.1).map fun t => (t.1,t.2*p.2)

theorem tabia_sparse_generator_apply_eq (i j : Fin 3) (hij : i≠j)
    (v : List (TabiaCoreBasis × ℤ)) :
    tabiaCoreGeneratorInt i j *ᵥ occupationSparseColumn v =
      occupationSparseColumn (tabiaSparseGeneratorApply i j v) := by
  funext r
  let A := tabiaCoreGeneratorInt i j
  have h := sparse_matrix_contraction A [(r,1)] v
  rw [sparse_matrix_single_row] at h
  change (∑ k, A r k * occupationSparseColumn v k) =
    occupationSparseColumn (tabiaSparseGeneratorApply i j v) r
  rw [h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  have scaleEval (l : List (TabiaCoreBasis × ℤ)) (c : ℤ) :
      occupationSparseColumn (l.map fun t => (t.1,t.2*c)) r =
        occupationSparseColumn l r * c := by
    simp only [occupationSparseColumn, List.map_map]
    rw [← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    by_cases ht : t.1=r <;> simp [ht]
  clear h
  induction v with
  | nil => simp [occupationSparseColumn, tabiaSparseGeneratorApply]
  | cons p tail ih =>
    have ha := tabia_sparse_generator_column_eq i j hij r p.1
    change p.2*A r p.1 + (tail.map fun t => t.2*A r t.1).sum =
      occupationSparseColumn ((tabiaSparseGeneratorColumn i j p.1).map (fun t => (t.1,t.2*p.2)) ++
        tabiaSparseGeneratorApply i j tail) r
    have happ (l k : List (TabiaCoreBasis × ℤ)) :
        occupationSparseColumn (l++k) r =
          occupationSparseColumn l r + occupationSparseColumn k r := by
      simp [occupationSparseColumn]
    rw [happ, scaleEval, ha, ← ih, mul_comm (A r p.1) p.2]

end WernerNPT.Tabia
