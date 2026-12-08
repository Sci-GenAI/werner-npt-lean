import WernerNPT.TabiaQutritDiagrams
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WernerNPT.Tabia

def tabiaProductScale : ℕ := 837265057 * tabiaDiagramDenominator

private theorem scaled_product_expansion {R : Type*} [CommRing R]
    (s b c a₀ a₁ b₀ b₁ : R) :
    s * ((a₀+c*a₁)*(b₀+b*b₁)) =
      s*(a₀*b₀)+(s*c)*(a₁*b₀)+(s*b)*(a₀*b₁)+(s*c*b)*(a₁*b₁) := by
  ring

/-- Separate numerical normalization from the four abstract matrix
entries in the product Choi identity. -/
theorem tabia_product_scalar_identity (a₀ a₁ b₀ b₁ : ℂ) :
    3017168359405200000000000 * (a₀*b₀) +
      44899468614000000000000000 * (a₁*b₀) -
      2938270359024000000000000 * (a₀*b₁) -
      43725361680000000000000000 * (a₁*b₁) =
      (tabiaProductScale : ℂ) *
        ((a₀+(11235000/754973 : ℝ) • a₁)*(b₀+(-1080/1109 : ℝ) • b₁)) := by
  let s := (tabiaProductScale : ℂ)
  let b : ℂ := (-1080/1109 : ℝ)
  let c : ℂ := (11235000/754973 : ℝ)
  have hs : s=3017168359405200000000000 := by
    norm_num [s,tabiaProductScale,tabiaDiagramDenominator]
  have hc : s*c=44899468614000000000000000 := by
    norm_num [s,c,tabiaProductScale,tabiaDiagramDenominator,Complex.ofReal_div]
  have hb : s*b= -2938270359024000000000000 := by
    norm_num [s,b,tabiaProductScale,tabiaDiagramDenominator,Complex.ofReal_div,Complex.ofReal_neg]
  have hcb : s*c*b= -43725361680000000000000000 := by
    norm_num [s,c,b,tabiaProductScale,tabiaDiagramDenominator,Complex.ofReal_div,Complex.ofReal_neg]
  change _ = s*((a₀+c*a₁)*(b₀+b*b₁))
  rw [scaled_product_expansion s b c a₀ a₁ b₀ b₁,hcb,hc,hb,hs]
  simp only [neg_mul,sub_eq_add_neg]

/-- Substitute the four natural counts and promote their signed
weighted sum to the complex scalar field. -/
theorem tabia_product_count_identity
    (d₀₀ d₁₀ d₀₁ d₁₁ a₀ a₁ b₀ b₁ : ℕ)
    (h₀₀ : d₀₀=a₀*b₀) (h₁₀ : d₁₀=a₁*b₀) (h₀₁ : d₀₁=a₀*b₁) (h₁₁ : d₁₁=a₁*b₁) :
    ((3017168359405200000000000 * (d₀₀ : ℤ) + 44899468614000000000000000 * (d₁₀ : ℤ) -
      2938270359024000000000000 * (d₀₁ : ℤ) - 43725361680000000000000000 * (d₁₁ : ℤ) : ℤ) : ℂ) =
    (tabiaProductScale : ℂ) *
      (((a₀ : ℂ)+(11235000/754973 : ℝ) • (a₁ : ℂ))*((b₀ : ℂ)+(-1080/1109 : ℝ) • (b₁ : ℂ))) := by
  rw [h₀₀,h₁₀,h₀₁,h₁₁]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul]
  exact tabia_product_scalar_identity _ _ _ _

end WernerNPT.Tabia
