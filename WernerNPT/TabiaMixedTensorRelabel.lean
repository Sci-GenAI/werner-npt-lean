import WernerNPT.TabiaMixedTensorAction
import WernerNPT.TabiaQutritDiagrams
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

open Matrix
open scoped BigOperators Kronecker

namespace WernerNPT.Tabia

/-- Relabel the sites and the transposition set together. Each
physical row and column is transported by the same equivalence. -/
theorem diagram_word_matrix_relabel_sites
    {ι κ χ : Type*} [Fintype ι] [Fintype κ] [Fintype χ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq χ]
    (e : κ ≃ ι) (S : Finset ι) (T : Finset κ)
    (hST : ∀ k, e k∈S ↔ k∈T) (π : Equiv.Perm ι)
    (x y : κ → χ) :
    diagramWordMatrix S π (x ∘ e.symm) (y ∘ e.symm) =
      diagramWordMatrix T (e.trans (π.trans e.symm)) x y := by
  classical
  let p := diagramSwapSites S (x ∘ e.symm,y ∘ e.symm)
  let q := diagramSwapSites T (x,y)
  have h₁ (k : κ) : p.1 (e k)=q.1 k := by
    by_cases hk : k∈T <;> simp [p,q,diagramSwapSites,hST,hk,Function.comp_apply]
  have h₂ (k : κ) : p.2 (e k)=q.2 k := by
    by_cases hk : k∈T <;> simp [p,q,diagramSwapSites,hST,hk,Function.comp_apply]
  have he : p.2=p.1 ∘ π ↔ q.2=q.1 ∘ (e.trans (π.trans e.symm)) := by
    constructor
    · intro h
      funext k
      have hk := congrFun h (e k)
      have hj := h₁ (e.symm (π (e k)))
      simp only [Function.comp_apply,Equiv.apply_symm_apply] at hk hj
      simp only [Equiv.trans_apply,Function.comp_apply]
      exact (h₂ k).symm.trans (hk.trans hj)
    · intro h
      funext k
      have hk := congrFun h (e.symm k)
      have hj := h₂ (e.symm k)
      have hi := h₁ (e.symm (π k))
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply,Function.comp_apply] at hk hj hi ⊢
      exact hj.trans (hk.trans hi.symm)
  change (if p.2=p.1 ∘ π then 1 else 0)=
    (if q.2=q.1 ∘ (e.trans (π.trans e.symm)) then 1 else 0)
  by_cases h : p.2=p.1 ∘ π
  · simp [h,he.mp h]
  · rw [if_neg h,if_neg (fun h' => h (he.mpr h'))]

abbrev TabiaSplitSite := Fin 12 ⊕ Fin 14

abbrev tabiaSiteJoin : TabiaSplitSite ≃ TabiaSite := finSumFinEquiv

def tabiaSplitPermutation (d : TabiaDiagram) : Equiv.Perm TabiaSplitSite :=
  tabiaSiteJoin.trans ((tabiaDiagramPermutation d).trans tabiaSiteJoin.symm)

theorem tabia_site_join_transposed (k : TabiaSplitSite) :
    tabiaSiteJoin k∈tabiaInputTransposeSites ↔ k∈diagramLeftSites := by
  cases k with
  | inl j =>
    simp [tabiaSiteJoin,tabiaInputTransposeSites,diagramLeftSites]
    exact j.isLt
  | inr j =>
    simp [tabiaSiteJoin,tabiaInputTransposeSites,diagramLeftSites]
    change 12 ≤ 12 + j.val
    omega

/-- The concrete typed qutrit diagrams have the same entries in the
mixed tensor basis used by the infinitesimal commutation theorem. -/
theorem tabia_split_word_diagram (d : TabiaDiagram) (x y : TabiaSplitSite → Fin 3) :
    diagramWordMatrix tabiaInputTransposeSites (tabiaDiagramPermutation d)
      (x ∘ tabiaSiteJoin.symm) (y ∘ tabiaSiteJoin.symm) =
    diagramWordMatrix diagramLeftSites (tabiaSplitPermutation d) x y :=
  diagram_word_matrix_relabel_sites tabiaSiteJoin tabiaInputTransposeSites diagramLeftSites
    tabia_site_join_transposed (tabiaDiagramPermutation d) x y

abbrev TabiaSplitWord := (Fin 12 → Fin 3) × (Fin 14 → Fin 3)

private abbrev tabiaSplitWords := Equiv.sumArrowEquivProdArrow (Fin 12) (Fin 14) (Fin 3)

/-- The physical word kernel in mixed input and output coordinates. -/
def tabiaSplitRawDiagram {R : Type*} [CommRing R] (d : TabiaDiagram) :
    Matrix TabiaSplitWord TabiaSplitWord R :=
  Matrix.of fun x y =>
    (diagramWordMatrix tabiaInputTransposeSites (tabiaDiagramPermutation d)
      (tabiaSplitWords.symm x ∘ tabiaSiteJoin.symm)
      (tabiaSplitWords.symm y ∘ tabiaSiteJoin.symm) : R)

/-- The first twelve sites transform by the dual generator. The
other fourteen sites transform by the ordinary generator. -/
def tabiaSplitGenerator {R : Type*} [CommRing R] (E : Matrix (Fin 3) (Fin 3) R) :
    Matrix TabiaSplitWord TabiaSplitWord R :=
  ((1 : Matrix (Fin 12 → Fin 3) (Fin 12 → Fin 3) R) ⊗ₖ diagramOneBodySum (ι := Fin 14) E) -
    ((diagramOneBodySum (ι := Fin 12) E)ᵀ ⊗ₖ
      (1 : Matrix (Fin 14 → Fin 3) (Fin 14 → Fin 3) R))

/-- All 398 concrete qutrit pairings commute with the physical
mixed generator. -/
theorem tabia_split_raw_diagram_commutes {R : Type*} [CommRing R]
    (d : TabiaDiagram) (E : Matrix (Fin 3) (Fin 3) R) :
    tabiaSplitGenerator E * tabiaSplitRawDiagram d =
      tabiaSplitRawDiagram d * tabiaSplitGenerator E := by
  have h := diagram_word_matrix_mixed_commutes (tabiaSplitPermutation d) E
  have hd : tabiaSplitRawDiagram (R := R) d =
      Matrix.reindex tabiaSplitWords tabiaSplitWords
        ((diagramWordMatrix diagramLeftSites (tabiaSplitPermutation d)).map (Nat.castRingHom R)) := by
    ext x y
    exact congrArg (Nat.cast : ℕ → R)
      (tabia_split_word_diagram d (tabiaSplitWords.symm x) (tabiaSplitWords.symm y))
  unfold tabiaSplitGenerator
  rw [hd]
  exact h

end WernerNPT.Tabia
