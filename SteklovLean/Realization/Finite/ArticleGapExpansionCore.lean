module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-! # Half-gap leading-order cancellation

The exact first-order angular correction in the article's half-centre gap
formula cancels the horizontal drift of the logarithmic neck profile. This
module proves that local identity only; the scaled `C^{4,alpha}` remainder
estimate of Lemma `lem:gapexpansion` remains open. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.ArticleGapExpansionCore

def correction (a x y : ℝ) : ℝ := -a * (x + y * Real.arctan (y / x))


/-- The polar profile of the half-centre first-order correction from the
article. -/
def angularCorrection (a r φ : ℝ) : ℝ := a * r * (-Real.cos φ - φ * Real.sin φ)

/-- On a polar chart where `φ` is the actual angle and `r` is the actual
radius, the article's angular correction is exactly its Cartesian formula. -/
theorem angularCorrection_eq_cartesian (a r φ x y : ℝ)
    (hφ : φ = Real.arctan (y / x))
    (hcos : r * Real.cos φ = x) (hsin : r * Real.sin φ = y) :
    angularCorrection a r φ = correction a x y := by
  unfold angularCorrection correction
  rw [hφ]
  calc
    a * r * (-Real.cos (Real.arctan (y / x)) - Real.arctan (y / x) * Real.sin (Real.arctan (y / x))) =
        -a * (r * Real.cos (Real.arctan (y / x)) + Real.arctan (y / x) * (r * Real.sin (Real.arctan (y / x)))) := by ring
    _ = -a * (x + y * Real.arctan (y / x)) := by
      have hcos' : r * Real.cos (Real.arctan (y / x)) = x := by simpa [hφ] using hcos
      have hsin' : r * Real.sin (Real.arctan (y / x)) = y := by simpa [hφ] using hsin
      rw [hcos', hsin']
      ring

/-- In the actual right-half-plane polar coordinates, the correction has
exactly the Cartesian expression used in the derivative calculation. -/
theorem angularCorrection_eq_cartesian_polar (a x y : ℝ) (hx : 0 < x) :
    angularCorrection a (Real.sqrt (x^2+y^2)) (Real.arctan (y/x)) =
      correction a x y := by
  have hden : 0 < x^2+y^2 := by positivity
  have hratio : 1+(y/x)^2 = (x^2+y^2)/x^2 := by
    field_simp
    <;> ring
  have hroot : Real.sqrt (1+(y/x)^2) = Real.sqrt (x^2+y^2)/x := by
    rw [hratio, Real.sqrt_div' (x^2+y^2) (sq_nonneg x), Real.sqrt_sq (le_of_lt hx)]
  have hcos : Real.sqrt (x^2+y^2) * Real.cos (Real.arctan (y/x)) = x := by
    rw [Real.cos_arctan, hroot]
    field_simp [ne_of_gt hx, ne_of_gt hden]
  have hsin : Real.sqrt (x^2+y^2) * Real.sin (Real.arctan (y/x)) = y := by
    rw [Real.sin_arctan, hroot]
    field_simp [ne_of_gt hx, ne_of_gt hden]
  exact angularCorrection_eq_cartesian a _ _ _ _ rfl hcos hsin


end ArticleGapExpansionCore


