import NPT.Basic

namespace WernerNPT

/-- The endpoint inequality for every number of copies of the qutrit Werner state. -/
abbrev AllCopyEndpoint : Prop :=
  ∀ k : ℕ, NPT.EP (Fin k) 3 (1 / 2)

/-- The open four-copy endpoint inequality for the qutrit Werner state. -/
abbrev FourCopyEndpoint : Prop :=
  NPT.EP (Fin 4) 3 (1 / 2)

abbrev Copies := Fin 4
abbrev QutritIndex := NPT.Idx Copies 3

/-- The copy on which the two computational-basis vectors differ. -/
def activeCopy : Copies := 0

def zeroIndex : QutritIndex := fun _ => 0

def oneIndex : QutritIndex := fun i => if i = activeCopy then 1 else 0

def witnessIndex : Fin 2 → QutritIndex := ![zeroIndex, oneIndex]

noncomputable def witnessColumns : Matrix QutritIndex (Fin 2) ℂ :=
  fun x j => if x = witnessIndex j then 1 else 0

/-- The projection onto the span of the two computational-basis vectors. -/
noncomputable def boundaryWitness : NPT.Op Copies 3 :=
  witnessColumns * witnessColumns.conjTranspose

theorem boundaryWitness_rankLE2 : NPT.RankLE2 boundaryWitness := by
  exact ⟨witnessColumns, witnessColumns, rfl⟩

end WernerNPT
