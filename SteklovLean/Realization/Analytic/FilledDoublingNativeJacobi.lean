module

public import SteklovLean.Realization.Analytic.FilledDoublingNativeHessian

@[expose] public section

/-! The actual translated immersion's second fundamental form and Jacobi operator. -/
noncomputable section
open Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace Bundle
namespace Steklov.Realization.Analytic
open Neck SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionGaussFormula SteklovLean.ImmersionPointwiseSecondFundamentalForm
open SteklovLean.ImmersionPullbackMetric SteklovLean.ImmersionLeviCivita

theorem immersion_pointwiseSecondFundamentalForm_congr
    (F G : C2Immersion 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ))
    (h : ∀ p, ambientDifferential F p=ambientDifferential G p) (p v w : ℝ × ℝ) :
    (pointwiseSecondFundamentalForm F p v w : Ambient3)=
      (pointwiseSecondFundamentalForm G p v w : Ambient3) := by
  change (pointwiseSecondFundamentalFormNormalRaw F p v w : Ambient3)=
    (pointwiseSecondFundamentalFormNormalRaw G p v w : Ambient3)
  erw [pointwiseSecondFundamentalFormNormalRaw_coe,pointwiseSecondFundamentalFormNormalRaw_coe]
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
  erw [immersion_pushforwardDifferential_congr F G h]
  unfold normalComponent tangentImage
  simp only [h p]

def filledDoublingNativeScalarSecondFundamental {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p v w : ℝ × ℝ) : ℝ :=
  ⟪euclideanCatenoidNormal p,
    (pointwiseSecondFundamentalForm (filledDoublingNativeImmersion hd0 hd) p v w : Ambient3)⟫

theorem filledDoublingNativeScalarSecondFundamental_eq {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p v w : ℝ × ℝ) :
    filledDoublingNativeScalarSecondFundamental hd0 hd p v w=
      catenoidNativeScalarSecondFundamental (filledDoublingWaist_pos hd0 hd) p v w := by
  unfold filledDoublingNativeScalarSecondFundamental catenoidNativeScalarSecondFundamental
  rw [immersion_pointwiseSecondFundamentalForm_congr _ _
    (filledDoublingNativeImmersion_ambientDifferential hd0 hd)]

def filledDoublingNativeSecondFundamentalNormSq {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p : ℝ × ℝ) : ℝ :=
  ((filledDoublingScale d p.1)^2)⁻¹^2 *
    ((filledDoublingNativeScalarSecondFundamental hd0 hd p (1,0) (1,0))^2+
      2*(filledDoublingNativeScalarSecondFundamental hd0 hd p (1,0) (0,1))^2+
      (filledDoublingNativeScalarSecondFundamental hd0 hd p (0,1) (0,1))^2)

theorem filledDoublingNativeSecondFundamentalNormSq_eq {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p : ℝ × ℝ) :
    filledDoublingNativeSecondFundamentalNormSq hd0 hd p=
      catenoidNativeSecondFundamentalNormSq (filledDoublingWaist_pos hd0 hd) p := by
  unfold filledDoublingNativeSecondFundamentalNormSq catenoidNativeSecondFundamentalNormSq
  rw [← filledDoubling_metric_eq_scale]
  simp only [filledDoublingNativeScalarSecondFundamental_eq]

theorem filledDoublingNative_scaled_curvature_eq {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p : ℝ × ℝ) :
    (filledDoublingScale d p.1)^2*filledDoublingNativeSecondFundamentalNormSq hd0 hd p=
      2*neckPotential p.1 := by
  rw [filledDoublingNativeSecondFundamentalNormSq_eq]
  exact catenoidNative_scaled_curvature_eq (filledDoublingWaist_pos hd0 hd) p

theorem filledDoublingNativeImmersion_scaled_jacobi_at {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {f : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ) (hf : ContDiffAt ℝ 2 f p) :
    let F := filledDoublingNativeImmersion hd0 hd
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
      ⟨g.toRiemannianMetric⟩
    (filledDoublingScale d p.1)^2 *
      (CovariantHessian.laplacian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F) f p+
        filledDoublingNativeSecondFundamentalNormSq hd0 hd p*f p)=
      fderiv ℝ (fun q => fderiv ℝ f q (1,0)) p (1,0)+
      fderiv ℝ (fun q => fderiv ℝ f q (0,1)) p (0,1)+2*neckPotential p.1*f p := by
  dsimp only
  rw [filledDoublingNativeImmersion_laplacian_at hd0 hd p hf]
  have hscale : (filledDoublingScale d p.1)^2≠0 := by
    rw [← filledDoubling_metric_eq_scale]
    exact (scaledCatenoidMetricCoefficient_pos (filledDoublingWaist_pos hd0 hd) p.1).ne'
  have hcancel : (filledDoublingScale d p.1)^2*((filledDoublingScale d p.1)^2)⁻¹=1 :=
    mul_inv_cancel₀ hscale
  calc
    _ = ((filledDoublingScale d p.1)^2*((filledDoublingScale d p.1)^2)⁻¹)*
        (fderiv ℝ (fun q => fderiv ℝ f q (1,0)) p (1,0)+
          fderiv ℝ (fun q => fderiv ℝ f q (0,1)) p (0,1))+
        ((filledDoublingScale d p.1)^2*filledDoublingNativeSecondFundamentalNormSq hd0 hd p)*f p := by ring
    _ = _ := by rw [hcancel,filledDoublingNative_scaled_curvature_eq]; ring

end Steklov.Realization.Analytic
