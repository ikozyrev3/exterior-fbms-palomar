module

public import SteklovLean.Realization.Analytic.FilledClassicalStripSchauder
public import SteklovLean.Realization.Analytic.Holder.ClassicalRestrictionNorm

@[expose] public section

/-! Interior estimate on a unit strip for the flat Laplacian, for lem:lift. In the coordinates
`x = -log |z|`, `φ = arg z` around a cut, the annuli `{r ≤ |z| ≤ e r}` are unit strips and
`r² Δ` is `∂ₓ² + ∂_φ²`; the constant does not depend on the position of the strip, that is on `r`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

/-- `U_tt + U_θθ` as a Hölder source. -/
def filledJetFlatSource {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) : FilledCylinderSource a α :=
  U.val 3 + U.val 5


/-- The unit `C^{2,α}` size at height `t ≥ a + 2` is bounded by the `C^{0,α}` norms of the flat
Laplacian and of the function on the strip `[t - 5, t + 6]`, with one constant for all strips. -/
theorem filledInterior_flat_strip_schauder {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ} (t : Ici a), a + 2 ≤ t.val → ∀ (U : FilledC2HolderJet a α) (θ : ℝ),
      filledUnitC2Size U t θ ≤
        C * (‖sourceRestriction (filledRadialStrip a (t.val - 5) (t.val + 6)) (filledJetFlatSource U)‖ +
          ‖sourceRestriction (filledRadialStrip a (t.val - 5) (t.val + 6)) (U.val 0)‖) := by
  obtain ⟨C, hC, h⟩ := filledInterior_classical_strip_schauder hα hα1
  refine ⟨C * 17, by positivity, fun {a} t ht U θ => ?_⟩
  set D := filledRadialStrip a (t.val - 5) (t.val + 6) with hD
  set F := sourceRestriction D (filledJetFlatSource U)
  set W := sourceRestriction D (U.val 0) with hW
  set V := sourceRestriction D (filledCylinderPotentialSource a hα1.le)
  have hv : ∀ p : FilledCylinder a, p.1.val ∈ Icc (t.val - 2) (t.val + 3) →
      |values (U.val 0) p| ≤ ‖W‖ := by
    intro p hp
    have hpD : p ∈ D := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact abs_values_le_norm W ⟨p, hpD⟩
  have hJ : sourceRestriction D (filledJetJacobiSource hα1.le U) = F + sourceProduct V W := by
    apply source_ext
    intro p
    rfl
  have hV : ‖V‖ ≤ 4 :=
    (norm_nonexpandingSourcePullback_le _ _ _).trans (norm_filledCylinderPotentialSource_le a hα1.le)
  have hs : filledStripClassicalSourceNorm (t.val - 5) (t.val + 6) (filledJetJacobiSource hα1.le U) ≤
      2 * (‖F‖ + 8 * ‖W‖) := by
    refine (classicalRestrictionNorm_le_twice D _).trans ?_
    rw [hJ]
    have h2 := norm_sourceProduct_le V W
    have h3 : 2 * ‖V‖ * ‖W‖ ≤ 8 * ‖W‖ := by nlinarith [norm_nonneg W]
    linarith [norm_add_le F (sourceProduct V W)]
  refine (h t ht U (norm_nonneg W) hv θ).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linarith [norm_nonneg F, norm_nonneg W]


end Steklov.Realization.Analytic
