module

public import SteklovLean.Realization.Analytic.FilledCompatibleLocalC2
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedUniqueness
public import SteklovLean.Realization.Analytic.FilledDoublingNativeJacobi

@[expose] public section

/-! Exact native Jacobi reading of the actual compatible weighted end. -/
noncomputable section
open Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace Bundle NNReal
namespace Steklov.Realization.Analytic
open SteklovLean SteklovLean.ImmersionPullbackMetric SteklovLean.ImmersionLeviCivita
open Holder Neck
local instance localInstance_7a12c086_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledDoublingJetNativeJacobi {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) {α : ℝ≥0}
    (U : FilledC2HolderJet (filledDoublingA d) α) (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let F := filledDoublingNativeImmersion hd0 hd
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    ⟨g.toRiemannianMetric⟩
  CovariantHessian.laplacian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F)
    (filledUnitCoordinateLift U θ 0) p+
      filledDoublingNativeSecondFundamentalNormSq hd0 hd p*filledUnitCoordinateLift U θ 0 p

theorem filledDoublingJetNativeJacobi_formula {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (U : FilledC2HolderJet (filledDoublingA d) α) (θ : ℝ)
    {p : ℝ × ℝ} (hp : filledDoublingA d<p.1) :
    (filledDoublingScale d p.1)^2*filledDoublingJetNativeJacobi hd0 hd U θ p=
      filledUnitCoordinateLift U θ 3 p+filledUnitCoordinateLift U θ 5 p+
        2*neckPotential p.1*filledUnitCoordinateLift U θ 0 p := by
  have h := filledDoublingNativeImmersion_scaled_jacobi_at hd0 hd p
    (contDiffAt_filledUnitHeight U θ hp)
  change (filledDoublingScale d p.1)^2*filledDoublingJetNativeJacobi hd0 hd U θ p=_ at h
  rw [h,filledUnitHeight_second_fderiv_apply U θ hp,
    filledUnitHeight_second_fderiv_apply U θ hp]
  ring

theorem filledWeightedEnd_nativeJacobi_eq {d δ : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (θ : ℝ)
    {p : ℝ × ℝ} (hp : filledDoublingA d<p.1) :
    (filledDoublingScale d p.1)^2*filledDoublingJetNativeJacobi hd0 hd
      (filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U) θ p=
        filledWeightedEndJacobi δ C U
          (halfLineRetraction (filledDoublingA d) p.1,((θ+p.2 : ℝ) : AddCircle (2*Real.pi))) := by
  rw [filledDoublingJetNativeJacobi_formula hd0 hd _ θ hp]
  have h := filledCylinderEndC2Jet_jacobi hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U
    (halfLineRetraction (filledDoublingA d) p.1,((θ+p.2 : ℝ) : AddCircle (2*Real.pi)))
  simpa only [filledUnitCoordinateLift,halfLineRetraction_eq hp.le] using h


end Steklov.Realization.Analytic
