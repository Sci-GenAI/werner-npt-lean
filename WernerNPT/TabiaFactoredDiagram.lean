import WernerNPT.TabiaHistogramPartition
import WernerNPT.TabiaOccupationDiagram
import Mathlib.Tactic.NormNum

open Matrix
open scoped BigOperators

namespace WernerNPT.Tabia

section WeightedHistograms

variable {G R : Type*} [Fintype G] [DecidableEq G] [CommSemiring R]

private theorem sum_grouped_count_fibers_smul
    (C H : G → Type*) [∀ g, Fintype (C g)] [∀ g, Fintype (H g)] [∀ g, DecidableEq (H g)]
    (hist : ∀ g, C g → H g) (f : (∀ g, H g) → R) :
    (∑ c : (∀ g, C g), f (fun g => hist g (c g))) =
      ∑ h : (∀ g, H g), ((∏ g, Fintype.card {c : C g // hist g c=h g}) : ℕ) • f h := by
  classical
  let classify (c : ∀ g, C g) (g : G) := hist g (c g)
  let split (h : ∀ g, H g) :
      {c : ∀ g, C g // classify c=h} ≃ (∀ g, {c : C g // hist g c=h g}) :=
    { toFun := fun c g => ⟨c.val g,congrFun c.property g⟩
      invFun := fun c => ⟨fun g => (c g).val,funext fun g => (c g).property⟩
      left_inv := fun c => Subtype.ext rfl
      right_inv := fun c => funext fun g => Subtype.ext rfl }
  calc
    _ = ∑ p : (Σ h : (∀ g, H g), {c : ∀ g, C g // classify c=h}), f p.1 := by
      apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv classify).symm
      intro c
      rfl
    _ = ∑ h : (∀ g, H g), ∑ _ : {c : ∀ g, C g // classify c=h}, f h :=
      Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr (split h),Fintype.card_pi]

end WeightedHistograms

section DiagramContraction

variable {ι χ G R : Type*} [Fintype ι] [Fintype χ] [Fintype G]
  [DecidableEq ι] [DecidableEq χ] [DecidableEq G] [CommRing R]

abbrev DiagramEdge (G : Type*) := (Bool × G) × (Bool × G)

variable (S : Finset ι) (π : Equiv.Perm ι) (label : ι → G)

def diagramGroupSize (z : DiagramEdge G) : ℕ :=
  Fintype.card {i : ι // diagramEdgeGroups S π (fun t => (t.1,label t.2)) i=z}

abbrev DiagramGroupHistogram (z : DiagramEdge G) :=
  FiniteHistogram χ (diagramGroupSize S π label z)

/-- Crossing edges connect the two matrix sides. Each other edge
contributes to just one of the two occupation vectors. -/
def diagramEdgePart (z : DiagramEdge G) : Fin 3 :=
  if z.1.1≠z.2.1 then 0 else if z.1.1 then 2 else 1

def histogramColorAt (z : DiagramEdge G) (h : DiagramGroupHistogram (χ := χ) S π label z)
    (side : Bool) (g : G) (a : χ) : ℕ :=
  (if z.1=(side,g) then (h.val a).val else 0) +
  (if z.2=(side,g) then (h.val a).val else 0)

def histogramMass (z : DiagramEdge G) (h : DiagramGroupHistogram (χ := χ) S π label z) : ℕ :=
  (diagramGroupSize S π label z).factorial / ∏ a, (h.val a).val.factorial

abbrev DiagramPartHistograms (p : Fin 3) :=
  PartitionHistogram (diagramEdgePart (G := G)) (DiagramGroupHistogram (χ := χ) S π label) p

def diagramPartOccupation (p : Fin 3) (h : DiagramPartHistograms (χ := χ) S π label p)
    (side : Bool) : G → χ → ℕ :=
  fun g a => ∑ z : {z : DiagramEdge G // diagramEdgePart z=p},
    histogramColorAt S π label z.val (h z) side g a

private theorem diagram_part_wrong_side (p : Fin 3) (side : Bool)
    (hWrong : p=(if side then 1 else 2))
    (h : DiagramPartHistograms (χ := χ) S π label p) :
    diagramPartOccupation S π label p h side=0 := by
  funext g a
  change (∑ z : {z : DiagramEdge G // diagramEdgePart z=p},
    histogramColorAt S π label z.val (h z) side g a)=0
  apply Finset.sum_eq_zero
  intro z _
  rcases z with ⟨⟨⟨u,g₁⟩,⟨v,g₂⟩⟩,hz⟩
  subst p
  cases side <;> cases u <;> cases v <;>
    norm_num [diagramEdgePart] at hz <;> simp [histogramColorAt]

/-- Splitting all edge tables gives the sum of the crossing
occupation and the matching side's occupation. -/
theorem diagram_histogram_split_occupation
    (h : ∀ z, DiagramGroupHistogram (χ := χ) S π label z) (side : Bool) :
    let q := histogramPartitionEquiv diagramEdgePart
      (DiagramGroupHistogram (χ := χ) S π label) h
    (fun g a => ∑ z, histogramColorAt S π label z (h z) side g a) =
      diagramPartOccupation S π label 0 q.1 side +
        (if side then diagramPartOccupation S π label 2 q.2.2 true
         else diagramPartOccupation S π label 1 q.2.1 false) := by
  classical
  dsimp only
  have hg (g : G) (a : χ) : (∑ z, histogramColorAt S π label z (h z) side g a) =
      ∑ p : Fin 3, ∑ z : {z : DiagramEdge G // diagramEdgePart z=p},
          histogramColorAt S π label z.val (h z.val) side g a := by
    calc
      _ = ∑ z : (Σ p : Fin 3, {z : DiagramEdge G // diagramEdgePart z=p}),
          histogramColorAt S π label z.2.val (h z.2.val) side g a := by
        apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv diagramEdgePart).symm
        intro z
        rfl
      _ = _ := Fintype.sum_sigma _
  cases side
  · have hh := diagram_part_wrong_side S π label 2 false rfl
      (fun z => h z.val)
    funext g a
    have hz := congrFun (congrFun hh g) a
    change _=0 at hz
    rw [hg,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change _ = diagramPartOccupation S π label 0 (fun z => h z.val) false g a +
      diagramPartOccupation S π label 1 (fun z => h z.val) false g a
    change (_ : ℕ) + (_ + diagramPartOccupation S π label 2 (fun z => h z.val) false g a) = _
    rw [hz,add_zero] <;> rfl
  · have hh := diagram_part_wrong_side S π label 1 true rfl
      (fun z => h z.val)
    funext g a
    have hz := congrFun (congrFun hh g) a
    change _=0 at hz
    rw [hg,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change _ = diagramPartOccupation S π label 0 (fun z => h z.val) true g a +
      diagramPartOccupation S π label 2 (fun z => h z.val) true g a
    change (_ : ℕ) + (diagramPartOccupation S π label 1 (fun z => h z.val) true g a + _) = _
    rw [hz,zero_add] <;> rfl

private def restrictColors (e : ι → DiagramEdge G) :
    (ι → χ) ≃ (∀ z : DiagramEdge G, {i : ι // e i=z} → χ) where
  toFun c _ i := c i.val
  invFun f i := f (e i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext z i
    obtain ⟨i,hi⟩ := i
    subst z
    rfl

/-- Grouped crossing, left, and right histograms evaluate the
two occupation moments without listing the words. -/
def diagramFactorizedMoment (left right : (G → χ → ℕ) → R) : R :=
    ∑ cross : DiagramPartHistograms (χ := χ) S π label 0,
      (∏ z : {z : DiagramEdge G // diagramEdgePart z=0},
        (histogramMass S π label z.val (cross z) : R)) *
      (∑ l : DiagramPartHistograms (χ := χ) S π label 1,
        (∏ z : {z : DiagramEdge G // diagramEdgePart z=1},
          (histogramMass S π label z.val (l z) : R)) *
        left (diagramPartOccupation S π label 0 cross false +
          diagramPartOccupation S π label 1 l false)) *
      (∑ r : DiagramPartHistograms (χ := χ) S π label 2,
        (∏ z : {z : DiagramEdge G // diagramEdgePart z=2},
          (histogramMass S π label z.val (r z) : R)) *
        right (diagramPartOccupation S π label 0 cross true +
          diagramPartOccupation S π label 2 r true))

/-- The factorized contraction handles signed coefficients. The
left and right moments, with their cross-side counts fixed, can
be calculated independently. -/
theorem diagram_factored_bilinear
    (left right : (G → χ → ℕ) → R) :
    (∑ c : ι → χ, let p := diagramSwapSites S (c,c ∘ π)
      left (groupedWordOccupation label p.1) * right (groupedWordOccupation label p.2)) =
    diagramFactorizedMoment S π label left right := by
  unfold diagramFactorizedMoment
  classical
  let e := diagramEdgeGroups S π (fun t => (t.1,label t.2))
  let H := DiagramGroupHistogram (χ := χ) S π label
  let E (z : DiagramEdge G) := {i : ι // e i=z}
  let hist (z : DiagramEdge G) (c : E z → χ) : H z := diagramHistogram c
  let occ (h : ∀ z, H z) (side : Bool) (g : G) (a : χ) :=
    ∑ z, histogramColorAt S π label z (h z) side g a
  let f (h : ∀ z, H z) := left (occ h false)*right (occ h true)
  calc
    _ = ∑ colors : (∀ z, E z → χ), f (fun z => hist z (colors z)) := by
      apply Fintype.sum_equiv (restrictColors e)
      intro c
      let p := diagramSwapSites S (c,c ∘ π)
      have he (side : Bool) :
          groupedWordOccupation label (if side then p.2 else p.1) =
            occ (fun z => hist z (fun i => c i.val)) side := by
        funext g a
        rw [← endpoint_occupation_side label p side g a,
          endpoint_occupation_grouped_histogram]
        rfl
      change left (groupedWordOccupation label p.1) * right (groupedWordOccupation label p.2) = _
      have hl := he false
      have hr := he true
      change groupedWordOccupation label p.1 = _ at hl
      change groupedWordOccupation label p.2 = _ at hr
      rw [hl,hr] <;> rfl
    _ = ∑ h : (∀ z, H z), (∏ z, (histogramMass S π label z (h z) : R))*f h := by
      rw [sum_grouped_count_fibers_smul (fun z => E z → χ) H hist f]
      apply Finset.sum_congr rfl
      intro h _
      rw [nsmul_eq_mul,Nat.cast_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro z _
      exact congrArg (Nat.cast : ℕ → R) (diagram_histogram_fiber_card (h z))
    _ = _ := by
      simp only [f,occ,diagram_histogram_split_occupation]
      simpa only [mul_one,mul_assoc, Bool.false_eq_true,ite_false,ite_true] using factorized_histogram_contraction diagramEdgePart H
        (fun z h => (histogramMass S π label z h : R)) (fun _ => (1 : R))
        (fun cross l => left (diagramPartOccupation S π label 0 cross false +
          diagramPartOccupation S π label 1 l false))
        (fun cross r => right (diagramPartOccupation S π label 0 cross true +
          diagramPartOccupation S π label 2 r true))

end DiagramContraction

end WernerNPT.Tabia
