import WernerNPT.TabiaNormalizedCovariance
import WernerNPT.TabiaAnchorOutputSpan

open Matrix

namespace WernerNPT.Tabia

/-- In unnormalized occupation coordinates a compressed coefficient form
intertwines the adjoint occupation action and the raw action. Applying
it to the projected anchor transfers the output action to its image. -/
theorem tabia_compressed_anchor_image_intertwines {m n o : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (D T : Matrix m m ℂ) (R S GInv : Matrix n n ℂ)
    (E : Matrix m o ℂ) (B : Matrix o o ℂ) [Fintype o]
    (hLeft : GInv*(Cᴴ*C) = 1) (hRight : (Cᴴ*C)*GInv = 1)
    (hTD : T*D = D*T) (hT : T*C = C*R) (hTstar : Tᴴ*C = C*S)
    (hAnchor : T*E = E*B) :
    let W := (Cᴴ*D*C)*(GInv*Cᴴ*E)
    Sᴴ*W = W*B := by
  dsimp only
  have hDual : Cᴴ*T = Sᴴ*Cᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hTstar
  have hGram : (Cᴴ*C)*R = Sᴴ*(Cᴴ*C) := by
    calc
      _ = Cᴴ*(T*C) := by simp only [hT, Matrix.mul_assoc]
      _ = (Cᴴ*T)*C := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDual, Matrix.mul_assoc]
  have hInv : R*GInv = GInv*Sᴴ := by
    calc
      _ = (GInv*(Cᴴ*C))*R*GInv := by rw [hLeft, Matrix.one_mul]
      _ = GInv*((Cᴴ*C)*R)*GInv := by simp only [Matrix.mul_assoc]
      _ = GInv*(Sᴴ*(Cᴴ*C))*GInv := by rw [hGram]
      _ = (GInv*Sᴴ)*((Cᴴ*C)*GInv) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRight, Matrix.mul_one]
  have hCompress : Sᴴ*(Cᴴ*D*C) = (Cᴴ*D*C)*R := by
    calc
      _ = (Sᴴ*Cᴴ)*(D*C) := by simp only [Matrix.mul_assoc]
      _ = Cᴴ*((T*D)*C) := by rw [← hDual]; simp only [Matrix.mul_assoc]
      _ = Cᴴ*((D*T)*C) := by rw [hTD]
      _ = (Cᴴ*D)*(T*C) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT]; simp only [Matrix.mul_assoc]
  have hProjected : R*(GInv*Cᴴ*E) = (GInv*Cᴴ*E)*B := by
    calc
      _ = (R*GInv)*(Cᴴ*E) := by simp only [Matrix.mul_assoc]
      _ = GInv*((Sᴴ*Cᴴ)*E) := by rw [hInv]; simp only [Matrix.mul_assoc]
      _ = GInv*(Cᴴ*(T*E)) := by rw [← hDual]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAnchor]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, hCompress, Matrix.mul_assoc, hProjected, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

/-- Checking the two balanced physical columns suffices for the
full compressed kernel equation once the raw action intertwinings hold. -/
theorem tabia_compressed_anchor_kernel_of_balanced_columns {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (D : Matrix m m ℂ) (GInv : Matrix n n ℂ)
    (T : Fin 3 → Fin 3 → Matrix m m ℂ) (R S : Fin 3 → Fin 3 → Matrix n n ℂ)
    (E : Matrix m (Fin 3 × Fin 3) ℂ)
    (hLeft : GInv*(Cᴴ*C) = 1) (hRight : (Cᴴ*C)*GInv = 1)
    (hTD : ∀ i j, T i j * D = D * T i j)
    (hT : ∀ i j, T i j * C = C * R i j)
    (hTstar : ∀ i j, (T i j)ᴴ * C = C * S i j)
    (hAnchor : ∀ i j, T i j * E = E * tabiaOutputPairGenerator i j)
    (h01 : ∀ r, ((Cᴴ*D*C)*(GInv*Cᴴ*E)) r (0,1) = 0)
    (h10 : ∀ r, ((Cᴴ*D*C)*(GInv*Cᴴ*E)) r (1,0) = 0) :
    (Cᴴ*D*C)*(GInv*Cᴴ*E) = 0 := by
  refine tabia_zero_on_anchor_output_span _ (fun i j => (S i j)ᴴ) ?_ h01 h10
  intro i j
  exact tabia_compressed_anchor_image_intertwines C D (T i j) (R i j) (S i j) GInv E
    (tabiaOutputPairGenerator i j) hLeft hRight (hTD i j) (hT i j) (hTstar i j) (hAnchor i j)

end WernerNPT.Tabia
