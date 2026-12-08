import WernerNPT.TabiaAssemblyCoefficients

namespace WernerNPT.Tabia

set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem tabiaAssemblyOutputSwap_involutive :
    ∀ i : TabiaDiagram, tabiaAssemblyOutputSwap (tabiaAssemblyOutputSwap i)=i := by
  decide +kernel

theorem tabiaAssemblyFastDiag0_eq : ∀ i : TabiaDiagram, 
    tabiaAssemblyFastDiag0 i.val = tabiaAssemblyScaledDiagonal 0 i := by decide +kernel

theorem tabiaAssemblyFastCross0_eq : ∀ i : TabiaDiagram, 
    tabiaAssemblyFastCross0 i.val = tabiaAssemblyScaledCross 0 i := by decide +kernel

theorem tabiaAssemblyFastDiag1_eq : ∀ i : TabiaDiagram, 
    tabiaAssemblyFastDiag1 i.val = tabiaAssemblyScaledDiagonal 1 i := by decide +kernel

theorem tabiaAssemblyFastCross1_eq : ∀ i : TabiaDiagram, 
    tabiaAssemblyFastCross1 i.val = tabiaAssemblyScaledCross 1 i := by decide +kernel

theorem tabiaAssemblyFastDiag2_eq : ∀ i : TabiaDiagram, 
    tabiaAssemblyFastDiag2 i.val = tabiaAssemblyScaledDiagonal 2 i := by decide +kernel

theorem tabiaAssemblyFastCross2_eq : ∀ i : TabiaDiagram, 
    tabiaAssemblyFastCross2 i.val = tabiaAssemblyScaledCross 2 i := by decide +kernel

end WernerNPT.Tabia
