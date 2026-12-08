import WernerNPT.TabiaClosedDiagramContraction
import WernerNPT.TabiaScaledKernelAnchor
import WernerNPT.TabiaAnchorRowTable

namespace WernerNPT.Tabia

private def probeOccupation : TabiaSymmetricInput :=
  ⟨fun a => if a=0 then 12 else 0,by decide +kernel⟩

private def probeCoordinate : TabiaCoreBasis :=
  ((probeOccupation,probeOccupation),(0,1))

private theorem probe_coordinate_eq : tabiaBalancedCore 0 = probeCoordinate := by
  decide +kernel

/-- The scaled anchor column has one term for every input occupation. -/
def tabiaProbeAnchorColumn (c : Fin 2) : List (TabiaCoreBasis × ℤ) :=
  tabiaInputOccupations.map fun a =>
    let r : TabiaCoreBasis := ((a,a),tabiaBalancedAnchorOutput c)
    (r,tabiaScaledKernelAnchorEntry c r)

private def tabiaProbeTableEntry (completion : Bool) (c : Fin 2) : ℤ :=
  (((tabiaAnchorRowEntries c 0).find? fun p =>
    p.1==(tabiaIdentityOrCompletion completion).val).map Prod.snd).getD 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tabia_probe_closed_entries :
    ∀ (completion : Bool) (c : Fin 2),
      ([(probeCoordinate,(1 : ℤ))].map fun p =>
        p.2 * ((tabiaProbeAnchorColumn c).map fun q =>
          q.2 * (tabiaIdentityOrCompletionEntry completion p.1 q.1 : ℤ)).sum).sum =
        tabiaProbeTableEntry completion c := by
  decide +kernel

/-- The two closed-form physical diagrams reproduce the indexed
certificate entries on the first balanced row and both anchor columns. -/
theorem tabia_physical_anchor_probe_eq_table (completion : Bool) (c : Fin 2) :
    diagramOccupationBilinear tabiaInputTransposeSites
      (tabiaDiagramPermutation (tabiaIdentityOrCompletion completion))
      tabiaSiteGroup tabiaCoreOccupation
      (occupationSparseColumn [(tabiaBalancedCore 0,1)])
      (occupationSparseColumn (tabiaProbeAnchorColumn c)) =
      tabiaProbeTableEntry completion c := by
  rw [probe_coordinate_eq,tabia_identity_or_completion_sparse_contraction]
  exact tabia_probe_closed_entries completion c

end WernerNPT.Tabia
