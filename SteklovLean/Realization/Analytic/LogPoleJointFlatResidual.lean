module

public import SteklovLean.Realization.Analytic.HalfExteriorLinearSourceExtension
public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm
public import SteklovLean.Realization.Analytic.LogPoleExteriorDirection
public import SteklovLean.Realization.Analytic.LogPoleJointGeometricCoefficients
public import SteklovLean.Realization.Analytic.LogPoleJointRadialSources

@[expose] public section

/-! Joint Holder continuation of the actual flat physical logarithmic residual.
The singular seed is unchanged. Only its external residual is continued. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def logPoleExteriorFlatResidualSource {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k)
    (hR : 0 < R) (hR1 : R ≤ 1) : Source (halfClosedExterior R) α :=
  (sourceRestriction (halfClosedExterior R) (logPoleJointFlatResidualSource hα1 hR hR1) +
    sourceProduct (sourceRestriction (halfClosedExterior R) (logPoleJointFirstSource hα1 hR hR1))
      (sourceProduct (sourceRestriction (halfClosedExterior R) (logPolePhysicalDriftSource hd0 hd hα1 t0 hk))
        (logPoleExteriorDirectionSource hα1 hR))) +
    sourceProduct (sourceRestriction (halfClosedExterior R) (logPoleJointValueSource hα1 hR hR1))
      (sourceRestriction (halfClosedExterior R) (logPolePhysicalPotentialSource hd0 hd hα1 t0 hk))

theorem logPoleExteriorFlatResidualSource_values {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k)
    (hR : 0 < R) (hR1 : R ≤ 1) (ht0 : filledDoublingA d ≤ t0)
    (z : halfClosedExterior R) :
    values (logPoleExteriorFlatResidualSource hd0 hd hα1 t0 hk hR hR1) z =
      logPoleRadialFlatResidual ‖z.val‖ +
      logPoleRadialFirst ‖z.val‖ *
        ((filledDoublingGlobalDrift d (t0+z.val.re/k)/k)*(z.val.re/‖z.val‖)) +
      logPoleRadialSeed ‖z.val‖ * (filledDoublingGlobalPotential d (t0+z.val.re/k)/k^2) := by
  have hend : filledDoublingA d ≤ t0+z.val.re/k :=
    ht0.trans (le_add_of_nonneg_right (div_nonneg z.property.1 hk.le))
  rcases logPoleJointRadialSources_values hα1 hR hR1 z.property.2 with ⟨h0,h1,h2⟩
  change values (logPoleJointFlatResidualSource hα1 hR hR1) z.val +
    values (logPoleJointFirstSource hα1 hR hR1) z.val *
      (values (logPolePhysicalDriftSource hd0 hd hα1 t0 hk) z.val * (z.val.re/‖z.val‖)) +
    values (logPoleJointValueSource hα1 hR hR1) z.val *
      values (logPolePhysicalPotentialSource hd0 hd hα1 t0 hk) z.val = _
  rw [h0,h1,h2,logPolePhysicalDriftSource_values hd0 hd hα1 t0 hk z.val hend,
    logPolePhysicalPotentialSource_values hd0 hd hα1 t0 hk z.val hend]

theorem logPoleExteriorFlatResidualSource_zero_outer {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k)
    (hR : 0 < R) (hR1 : R ≤ 1) (z : halfClosedExterior R) (hz : 2 ≤ ‖z.val‖) :
    values (logPoleExteriorFlatResidualSource hd0 hd hα1 t0 hk hR hR1) z = 0 := by
  rcases logPoleJointRadialSources_zero_outer hα1 hR hR1 hz with ⟨h0,h1,h2⟩
  change values (logPoleJointFlatResidualSource hα1 hR hR1) z.val +
    values (logPoleJointFirstSource hα1 hR hR1) z.val *
      (values (logPolePhysicalDriftSource hd0 hd hα1 t0 hk) z.val * (z.val.re/‖z.val‖)) +
    values (logPoleJointValueSource hα1 hR hR1) z.val *
      values (logPolePhysicalPotentialSource hd0 hd hα1 t0 hk) z.val = _
  rw [h0,h1,h2,zero_mul,zero_mul,zero_add,add_zero]

def logPoleContinuedFlatResidualSource {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k)
    (hR : 0 < R) (hR1 : R ≤ 1) : Source ℂ α :=
  halfExteriorSourceExtensionCLM hR α
    (logPoleExteriorFlatResidualSource hd0 hd hα1 t0 hk hR hR1)

theorem logPoleContinuedFlatResidualSource_on_exterior {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k)
    (hR : 0 < R) (hR1 : R ≤ 1) (z : halfClosedExterior R) :
    values (logPoleContinuedFlatResidualSource hd0 hd hα1 t0 hk hR hR1) z.val =
      values (logPoleExteriorFlatResidualSource hd0 hd hα1 t0 hk hR hR1) z :=
  halfExteriorSourceExtension_on_exterior hR _ z

theorem logPoleContinuedFlatResidualSource_zero_outer {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k)
    (hR : 0 < R) (hR1 : R ≤ 1) (z : ℂ) (hz : 2 ≤ ‖z‖) :
    values (logPoleContinuedFlatResidualSource hd0 hd hα1 t0 hk hR hR1) z = 0 :=
  halfExteriorSourceExtension_zero_far hR (hR1.trans (by norm_num)) _
    (logPoleExteriorFlatResidualSource_zero_outer hd0 hd hα1 t0 hk hR hR1) z hz


end Steklov.Realization.Analytic
