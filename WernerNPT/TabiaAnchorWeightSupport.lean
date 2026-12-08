import WernerNPT.TabiaBalancedContractionFilter

namespace WernerNPT.Tabia

/-- A singleton row outside the balanced sector has zero contraction
against a column supported in that sector. -/
theorem tabia_unbalanced_row_against_balanced_column (d : TabiaDiagram)
    (r : TabiaCoreBasis) (v : List (TabiaCoreBasis × ℤ)) (hv : TabiaBalancedColumn v)
    (a : Fin 3)
    (hr : tabiaOccupationCharge (tabiaCoreOccupation r) a ≠ tabiaBalancedCharge a) :
    diagramOccupationBilinear tabiaInputTransposeSites (tabiaDiagramPermutation d)
      tabiaSiteGroup tabiaCoreOccupation (occupationSparseColumn [(r,1)])
      (occupationSparseColumn v) = 0 := by
  rw [← tabia_evaluate_contraction_eq_physical]
  unfold tabiaEvaluateContraction
  let filler (phase : Fin 3) : TabiaHistograms d phase :=
    fun z => qutritHistogramFromPair ⟨(0,0),by simp⟩
  calc
    _ = ((tabiaPartHistogramList d 0).map fun _ => (0 : ℤ)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      by_cases hx : tabiaCrossingIsBalanced d x
      · have hleft : tabiaMomentAt d 1 false (tabiaPartProfile d 0 x false)
            (occupationSparseMoment tabiaCoreOccupation [(r,1)]) = 0 := by
          unfold tabiaMomentAt
          rw [tabia_part_histogram_list_sum]
          apply Finset.sum_eq_zero
          intro l _
          have hl := tabia_charge_of_part_profiles d x l (filler 2) false a
          change tabiaOccupationCharge
            (tabiaPartProfile d 0 x false+tabiaPartProfile d 1 l false) a =
            tabiaCrossingCharge d x a at hl
          have hn : tabiaCoreOccupation r ≠
              tabiaPartProfile d 0 x false+tabiaPartProfile d 1 l false := by
            intro h
            exact hr ((congrArg (fun p => tabiaOccupationCharge p a) h).trans
              (hl.trans (hx a)))
          simp [occupationSparseMoment,hn]
        simp only [hleft,mul_zero,zero_mul]
      · have hd : ¬ ∀ b, tabiaCrossingCharge d x b=tabiaBalancedCharge b := hx
        obtain ⟨b,hb⟩ := not_forall.mp hd
        have hright : tabiaMomentAt d 2 true (tabiaPartProfile d 0 x true)
            (occupationSparseMoment tabiaCoreOccupation v) = 0 := by
          unfold tabiaMomentAt
          rw [tabia_part_histogram_list_sum]
          apply Finset.sum_eq_zero
          intro y _
          have hy := tabia_charge_of_part_profiles d x (filler 1) y true b
          change tabiaOccupationCharge
            (tabiaPartProfile d 0 x true+tabiaPartProfile d 2 y true) b =
            tabiaCrossingCharge d x b at hy
          have hq : tabiaOccupationCharge
              (tabiaPartProfile d 0 x true+tabiaPartProfile d 2 y true) b ≠
              tabiaBalancedCharge b := hy ▸ hb
          rw [tabia_sparse_moment_off_balance v hv _ b hq,mul_zero]
        simp only [hright,mul_zero]
    _ = 0 := by simp

end WernerNPT.Tabia
