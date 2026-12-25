module

public import SteklovLean.Realization.Finite.BoundaryCubicSixthMode
public import SteklovLean.Realization.Finite.BoundaryPowerPhysicalHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The actual centered inverse-power cosine has zero within-derivative at the pole. -/
theorem boundaryPowerCenteredCosine_center_hasFDerivWithinAt {m : ℕ} (hm : 2 ≤ m) :
    HasFDerivWithinAt (boundaryPowerCenteredCosine m) (0 : (ℝ × ℝ) →L[ℝ] ℝ)
      {q | 0 ≤ q.1} 0 := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let F : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
  let L : (ℝ × ℝ) →L[ℝ] ℝ := fderivWithin ℝ F H 0
  have hF : ContDiffOn ℝ 2 F H := ((boundaryDampedPowerSeries_closed_finite_regularity m).1).of_le (by exact_mod_cast hm)
  have hd : HasFDerivWithinAt F L H 0 :=
    ((hF 0 (by simp [H])).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hh := hd.sub ((hasFDerivWithinAt_const (𝕜 := ℝ) (F 0) 0 H).add L.hasFDerivAt.hasFDerivWithinAt)
  convert hh using 1
  · funext x
    rfl
  · simp


/-- The actual fifth- and sixth-order Robin coefficients are smooth radial
functions for every fixed parameter. -/
theorem boundaryCubicFifthSixthPrincipalCoefficient_contDiff (c : ℝ) :
    ContDiff ℝ ∞ (boundaryCubicFifthPrincipalCoefficient c) ∧
    ContDiff ℝ ∞ (boundaryCubicSixthPrincipalCoefficient c) := by
  have hp : ContDiff ℝ ∞ (boundaryCubicPrincipalCoefficient c) := by
    unfold boundaryCubicPrincipalCoefficient
    exact contDiff_const.sub (contDiff_const.mul radialW_contDiff)
  have h4 : ContDiff ℝ ∞ (boundaryCubicFourthCoefficient c) := by
    unfold boundaryCubicFourthCoefficient
    exact (contDiff_const.mul (contDiff_const.sub radialW_contDiff)).add (contDiff_const.mul hp)
  have h5 : ContDiff ℝ ∞ (boundaryCubicFifthPrincipalCoefficient c) := by
    unfold boundaryCubicFifthPrincipalCoefficient
    exact (contDiff_const.neg.mul hp).sub (contDiff_const.mul h4)
  have h6 : ContDiff ℝ ∞ (boundaryCubicSixthPrincipalCoefficient c) := by
    unfold boundaryCubicSixthPrincipalCoefficient
    exact (contDiff_const.mul h4).sub (contDiff_const.mul h5)
  exact ⟨h5,h6⟩


end SteklovLean.Realization.Finite
