import WernerNPT.TabiaProductRawDiagrams
import WernerNPT.TabiaSymmetricLocalChoi

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerNPT.Tabia

abbrev TabiaRawPartyWord := TabiaPartySite → Fin 3

private def tabiaSpectatorSite (i : Fin 11) : TabiaPartySite :=
  ⟨i.val,by omega⟩

private def tabiaSpectators (x : TabiaRawPartyWord) : Fin 11 → Fin 3 :=
  x ∘ tabiaSpectatorSite

private theorem tabia_party_swap_left :
    tabiaPartyPermutation true (11 : TabiaPartySite) = 12 := by
  exact Equiv.swap_apply_left 11 12

private theorem tabia_party_swap_right :
    tabiaPartyPermutation true (12 : TabiaPartySite) = 11 := by
  exact Equiv.swap_apply_right 11 12

private theorem tabia_party_swap_spectator (i : Fin 11) :
    tabiaPartyPermutation true (tabiaSpectatorSite i) = tabiaSpectatorSite i := by
  have ha : tabiaSpectatorSite i ≠ 11 := by
    intro h
    have hi : i.val=11 := congrArg Fin.val h
    omega
  have hb : tabiaSpectatorSite i ≠ 12 := by
    intro h
    have hi : i.val=12 := congrArg Fin.val h
    omega
  exact Equiv.swap_apply_of_ne_of_ne ha hb

private theorem tabia_alice_transpose_spectator (i : Fin 11) :
    tabiaSpectatorSite i ∈ tabiaAlicePartyTransposeSites := by
  simp only [tabiaAlicePartyTransposeSites,Finset.mem_filter,Finset.mem_univ,true_and]
  change i.val<12
  omega

/-- The Alice local swap, after transposing its input sites, tests
equality of head and output color and preserves every spectator. -/
theorem tabia_alice_swap_word_entry (x y : TabiaRawPartyWord) :
    diagramWordMatrix tabiaAlicePartyTransposeSites (tabiaPartyPermutation true) x y =
      if tabiaSpectators x=tabiaSpectators y ∧ x 11=x 12 ∧ y 11=y 12 then 1 else 0 := by
  let p := diagramSwapSites tabiaAlicePartyTransposeSites (x,y)
  have h11 : (11 : TabiaPartySite) ∈ tabiaAlicePartyTransposeSites := by decide
  have h12 : (12 : TabiaPartySite) ∉ tabiaAlicePartyTransposeSites := by decide
  have hHead : p.2 11=x 11 ∧ p.1 11=y 11 := by simp [p,diagramSwapSites,h11]
  have hOut : p.2 12=y 12 ∧ p.1 12=x 12 := by simp [p,diagramSwapSites,h12]
  have hSpectator (i : Fin 11) :
      p.2 (tabiaSpectatorSite i)=x (tabiaSpectatorSite i) ∧
        p.1 (tabiaSpectatorSite i)=y (tabiaSpectatorSite i) := by
    simp [p,diagramSwapSites,tabia_alice_transpose_spectator i]
  have hAt11 : (p.2 11=(p.1 ∘ tabiaPartyPermutation true) 11) ↔ x 11=x 12 := by
    simp only [Function.comp_apply,tabia_party_swap_left,hHead.1,hOut.2]
  have hAt12 : (p.2 12=(p.1 ∘ tabiaPartyPermutation true) 12) ↔ y 12=y 11 := by
    simp only [Function.comp_apply,tabia_party_swap_right,hOut.1,hHead.2]
  have hAtSpectator (i : Fin 11) :
      (p.2 (tabiaSpectatorSite i)=(p.1 ∘ tabiaPartyPermutation true) (tabiaSpectatorSite i)) ↔
        tabiaSpectators x i=tabiaSpectators y i := by
    simp only [Function.comp_apply,tabia_party_swap_spectator i,(hSpectator i).1,(hSpectator i).2]
    rfl
  have h : p.2=p.1 ∘ tabiaPartyPermutation true ↔
      tabiaSpectators x=tabiaSpectators y ∧ x 11=x 12 ∧ y 11=y 12 := by
    constructor
    · intro hp
      exact ⟨funext fun i => (hAtSpectator i).mp (congrFun hp (tabiaSpectatorSite i)),
        hAt11.mp (congrFun hp 11),(hAt12.mp (congrFun hp 12)).symm⟩
    · rintro ⟨hs,hx,hy⟩
      funext i
      by_cases hi : i=11
      · simpa only [hi] using hAt11.mpr hx
      by_cases hj : i=12
      · simpa only [hj] using hAt12.mpr hy.symm
      have hi' : i.val≠11 := fun h => hi (Fin.ext h)
      have hj' : i.val≠12 := fun h => hj (Fin.ext h)
      let j : Fin 11 := ⟨i.val,by have hlt := i.isLt; omega⟩
      exact (hAtSpectator j).mpr (congrFun hs j)
  change (if p.2=p.1 ∘ tabiaPartyPermutation true then (1 : ℕ) else 0) = _
  simp only [h]

private theorem tabia_identity_diagram_word (S : Finset TabiaPartySite) :
    diagramWordMatrix (χ := Fin 3) S (tabiaPartyPermutation false) =
      (1 : Matrix TabiaRawPartyWord TabiaRawPartyWord ℕ) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.one_apply]
  let p := diagramSwapSites S (x,y)
  have h : p.2=p.1 ∘ tabiaPartyPermutation false ↔ x=y := by
    change p.2=p.1 ↔ x=y
    constructor
    · intro hp
      funext i
      have hi := congrFun hp i
      by_cases hs : i∈S
      · simpa [p,diagramSwapSites,hs] using hi
      · simpa [p,diagramSwapSites,hs] using hi.symm
    · rintro rfl
      rfl
  change (if p.2=p.1 ∘ tabiaPartyPermutation false then (1 : ℕ) else 0) = _
  simp only [h]

private def tabiaPartySwapWords : Equiv.Perm TabiaRawPartyWord :=
  Equiv.arrowCongr (tabiaPartyPermutation true) (Equiv.refl _)

private theorem tabia_party_swap_words_involutive :
    Function.Involutive tabiaPartySwapWords := by
  intro x
  funext i
  change x ((Equiv.swap (11 : TabiaPartySite) 12) ((Equiv.swap 11 12) i)) = x i
  rw [Equiv.swap_apply_self]

private theorem indicator_gram_entry {X W : Type*} [Fintype W] [DecidableEq W]
    (w : X → W) (P : X → Prop) [DecidablePred P] (x y : X) :
    occupationGram (fun _ : W => 1) (fun s z => if w z=s ∧ P z then 1 else 0) x y =
      if w x=w y ∧ P x ∧ P y then 1 else 0 := by
  rw [occupationGram,Matrix.sum_apply]
  by_cases hx : P x
  · by_cases hy : P y
    · by_cases hxy : w x=w y
      · rw [if_pos ⟨hxy,hx,hy⟩,Finset.sum_eq_single (w x)]
        · simp [Matrix.vecMulVec_apply,hx,hy,hxy.symm]
        · intro s _ hs
          simp [Matrix.vecMulVec_apply,Ne.symm hs,hx]
        · simp
      · rw [if_neg (fun h => hxy h.1)]
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : w x=s
        · have ht : w y≠s := fun hh => hxy (hs.trans hh.symm)
          simp [Matrix.vecMulVec_apply,hx,hy,hs,ht]
        · simp [Matrix.vecMulVec_apply,hx,hs]
    · simp [hx,hy,Matrix.vecMulVec_apply]
  · simp [hx,Matrix.vecMulVec_apply]

/-- Alice's transposed raw swap is a Gram matrix over the eleven
spectator sites. -/
theorem tabia_alice_swap_word_psd :
    ((diagramWordMatrix (χ := Fin 3) tabiaAlicePartyTransposeSites
      (tabiaPartyPermutation true)).map (fun n : ℕ => (n : ℂ))).PosSemidef := by
  let v (s : Fin 11 → Fin 3) (x : TabiaRawPartyWord) : ℂ :=
    if tabiaSpectators x=s ∧ x 11=x 12 then 1 else 0
  have hEq : (diagramWordMatrix (χ := Fin 3) tabiaAlicePartyTransposeSites
      (tabiaPartyPermutation true)).map (fun n : ℕ => (n : ℂ)) =
        occupationGram (fun _ : Fin 11 → Fin 3 => 1) v := by
    apply Matrix.ext
    intro x y
    rw [Matrix.map_apply,tabia_alice_swap_word_entry]
    have h := indicator_gram_entry tabiaSpectators (fun z => z 11=z 12) x y
    by_cases hxy : tabiaSpectators x=tabiaSpectators y ∧ x 11=x 12 ∧ y 11=y 12
    · simpa only [v,if_pos hxy,Nat.cast_one] using h.symm
    · simpa only [v,if_neg hxy,Nat.cast_zero] using h.symm
  rw [hEq]
  exact occupation_gram_psd _ _ (fun _ => zero_le_one)

noncomputable def tabiaAliceRawChoi (c : ℝ) : Matrix TabiaRawPartyWord TabiaRawPartyWord ℂ :=
  (diagramWordMatrix (χ := Fin 3) tabiaAlicePartyTransposeSites (tabiaPartyPermutation false)).map
      (fun n : ℕ => (n : ℂ)) +
    c • (diagramWordMatrix (χ := Fin 3) tabiaAlicePartyTransposeSites (tabiaPartyPermutation true)).map
      (fun n : ℕ => (n : ℂ))

noncomputable def tabiaBobRawChoi (b : ℝ) : Matrix TabiaRawPartyWord TabiaRawPartyWord ℂ :=
  (diagramWordMatrix (χ := Fin 3) ∅ (tabiaPartyPermutation false)).map (fun n : ℕ => (n : ℂ)) +
    b • (diagramWordMatrix (χ := Fin 3) ∅ (tabiaPartyPermutation true)).map (fun n : ℕ => (n : ℂ))

/-- Both local Choi factors, in the physical party word coordinates,
admit the same scalar floor. -/
theorem tabia_raw_party_choi_floors (b c : ℝ) (hb : b ≤ 0) (hc : 0 ≤ c) :
    (tabiaAliceRawChoi c-(1+b) • 1).PosSemidef ∧
      (tabiaBobRawChoi b-(1+b) • 1).PosSemidef := by
  have hI (S : Finset TabiaPartySite) :
      ((diagramWordMatrix (χ := Fin 3) S (tabiaPartyPermutation false)).map
        (fun n : ℕ => (n : ℂ))) = 1 := by
    rw [tabia_identity_diagram_word]
    exact map_one (Nat.castRingHom ℂ).mapMatrix
  constructor
  · unfold tabiaAliceRawChoi
    rw [hI]
    have h := (tabia_alice_swap_word_psd.smul hc).add
      ((Matrix.PosSemidef.one : (1 : Matrix TabiaRawPartyWord TabiaRawPartyWord ℂ).PosSemidef).smul
        (neg_nonneg.mpr hb))
    convert h using 1
    module
  · unfold tabiaBobRawChoi
    rw [hI]
    have eqSwap :
        (diagramWordMatrix (χ := Fin 3) ∅ (tabiaPartyPermutation true)).map (fun n : ℕ => (n : ℂ)) =
          Matrix.of (fun x y => if x=tabiaPartySwapWords y then 1 else 0) := by
      apply Matrix.ext
      intro x y
      have h (z : TabiaRawPartyWord) : tabiaPartySwapWords z = z ∘ tabiaPartyPermutation true := by
        rfl
      have he : y=tabiaPartySwapWords x ↔ x=tabiaPartySwapWords y :=
        ⟨fun hp => by rw [hp,tabia_party_swap_words_involutive],
          fun hp => by rw [hp,tabia_party_swap_words_involutive]⟩
      simp [diagramWordMatrix,diagramSwapSites,← h,he]
    rw [eqSwap]
    exact one_plus_negative_swap_floor tabiaPartySwapWords tabia_party_swap_words_involutive b hb

end WernerNPT.Tabia
