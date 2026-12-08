import WernerNPT.TabiaFixedCandidateFromVerifiedMargins
import WernerNPT.TabiaPackedPhysicalColumnsComplete

open Matrix

namespace WernerNPT.Tabia

/-- The fixed Werner parameter satisfies the rank-two inequality at
every copy number. -/
theorem fixedWernerAllCopyPackedCertified : AllCopyFixedCandidate :=
  fixedWernerAllCopyOfVerifiedPhysicalColumns tabia_verified_packed_shared_replay_columns

/-- The same fixed state satisfies the physical Alice–Bob
Schmidt-rank-two inequality and is strictly NPT. -/
theorem fixedWernerPhysicalNPTPackedCertified :
    AllCopyFixedPhysical ∧
      ∃ eigenvalue : ℝ, eigenvalue < 0 ∧
        qutritWernerOmega (0,0) = 1 ∧
        ∀ a, (qutritWernerPartialTranspose (qutritWernerState fixedWernerParameter)).mulVec
          qutritWernerOmega a = eigenvalue*qutritWernerOmega a :=
  tabia_fixed_physical_and_npt_of_candidate fixedWernerAllCopyPackedCertified

end WernerNPT.Tabia
