module

public import SteklovLean.CovariantHessian
public import SteklovLean.Realization.Analytic.FilledDoublingNativeImmersion
public import SteklovLean.Realization.Analytic.NeckCatenoidNativeHessian
public import SteklovLean.Realization.Analytic.NeckLocalSmoothExtension
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

@[expose] public section

/-! Native scalar covariant Hessian of the literal translated doubling
annulus on its real covering plane. Only local C2 regularity is required.
No surface-image Holder norm equivalence is asserted here. -/
noncomputable section
open Manifold Bundle Filter
open scoped ContDiff Manifold RealInnerProductSpace Bundle Topology NNReal
namespace Steklov.Realization.Analytic
open SteklovLean.ImmersionPullbackMetric SteklovLean.ImmersionLeviCivita
open SteklovLean Neck

theorem filledDoublingNativeImmersion_hessian_at {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {f : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ) (hf : ContDiffAt ℝ 2 f p) (v w : ℝ × ℝ) :
    let F := filledDoublingNativeImmersion hd0 hd
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
      ⟨g.toRiemannianMetric⟩
    pullbackInner F p (CovariantHessian.hessian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F) f p w) v =
      fderiv ℝ (fun q => fderiv ℝ f q v) p w -
      fderiv ℝ f p
        (Real.tanh p.1*(v.1*w.1-v.2*w.2),Real.tanh p.1*(v.1*w.2+v.2*w.1)) := by
  let F := filledDoublingNativeImmersion hd0 hd
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × ℝ)
      (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ => rfl⟩
  let G := ContGrad.grad 𝓘(ℝ, ℝ × ℝ) f
  obtain ⟨fext,hfext,hext⟩ := exists_globalC2_eventuallyEq hf
  have hdf : ContGrad.grad 𝓘(ℝ, ℝ × ℝ) f =ᶠ[𝓝 p]
      ContGrad.grad 𝓘(ℝ, ℝ × ℝ) fext := by
    filter_upwards [hext.symm.eventuallyEq_nhds] with q hq
    unfold ContGrad.grad
    congr 1
    unfold mvfderiv
    rw [hq.mfderiv_eq]
    ext z
    rfl
  have hGext := (ContGrad.contMDiff_grad_of_contMDiff_two 𝓘(ℝ, ℝ × ℝ) hfext.contMDiff p).mdifferentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hG := hGext.congr_of_eventuallyEq (hdf.mono (fun q hq => congrArg (fun z =>
    (⟨q,z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) hq))
  have hm := inducedLeviConnection_metric F
  unfold TangentContorsion.TangentMetricCompatible at hm
  rw [CovariantDerivative.isMetricCompatible_iff] at hm
  have hr := hm (mdifferentiableAt_catenoidConstantSection p w) hG
    (mdifferentiableAt_catenoidConstantSection p v)
  have hfun : (fun q => ⟪G q,(show TangentSpace 𝓘(ℝ, ℝ × ℝ) q from v)⟫) =
      (fun q => fderiv ℝ f q v) := by
    funext q
    rw [← ContGrad.mvfderiv_eq_inner_grad]
    unfold mvfderiv
    simp only [mfderiv_eq_fderiv]
    rfl
  change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q => ⟪G q,(show TangentSpace 𝓘(ℝ, ℝ × ℝ) q from v)⟫) p w =
    ⟪inducedLeviConnection F G p w,(show TangentSpace 𝓘(ℝ, ℝ × ℝ) p from v)⟫ +
    ⟪G p,inducedLeviConnection F (fun _ => v) p w⟫ at hr
  rw [hfun,filledDoublingNativeImmersion_connection_const] at hr
  dsimp only [G] at hr
  erw [← ContGrad.mvfderiv_eq_inner_grad] at hr
  unfold mvfderiv at hr
  simp only [mfderiv_eq_fderiv] at hr
  change pullbackInner F p (inducedLeviConnection F G p w) v = _
  change fderiv ℝ (fun q => fderiv ℝ f q v) p w =
    pullbackInner F p (inducedLeviConnection F G p w) v +
      fderiv ℝ f p
        (Real.tanh p.1*(v.1*w.1-v.2*w.2),Real.tanh p.1*(v.1*w.2+v.2*w.1)) at hr
  linarith


theorem filledDoublingNativeImmersion_laplacian_at {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {f : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ) (hf : ContDiffAt ℝ 2 f p) :
    let F := filledDoublingNativeImmersion hd0 hd
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
      ⟨g.toRiemannianMetric⟩
    CovariantHessian.laplacian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F) f p =
      (((filledDoublingScale d p.1)^2))⁻¹ *
        (fderiv ℝ (fun q => fderiv ℝ f q (1,0)) p (1,0) +
         fderiv ℝ (fun q => fderiv ℝ f q (0,1)) p (0,1)) := by
  let F := filledDoublingNativeImmersion hd0 hd
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    ⟨g.toRiemannianMetric⟩
  let H := CovariantHessian.hessian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F) f p
  have h1 := filledDoublingNativeImmersion_hessian_at hd0 hd p hf (1,0) (1,0)
  have h2 := filledDoublingNativeImmersion_hessian_at hd0 hd p hf (0,1) (0,1)
  dsimp only at h1 h2
  erw [pullbackInner_apply] at h1 h2
  change SteklovLean.ImmersionInducedMetric.firstFundamentalForm F p (H (1,0)) (1,0) = _ at h1
  change SteklovLean.ImmersionInducedMetric.firstFundamentalForm F p (H (0,1)) (0,1) = _ at h2
  erw [filledDoublingNativeImmersion_firstFundamentalForm] at h1 h2
  simp only [mul_one,mul_zero,add_zero,zero_add,sub_zero,zero_sub,
    mul_neg_one] at h1 h2
  have hn : fderiv ℝ f p (-Real.tanh p.1,0) = -fderiv ℝ f p (Real.tanh p.1,0) := by
    simpa only [Prod.neg_mk,neg_zero] using (fderiv ℝ f p).map_neg (Real.tanh p.1,0)
  rw [hn] at h2
  have ht : CovariantHessian.laplacian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F) f p =
      (show ℝ × ℝ from H (1,0)).1 + (show ℝ × ℝ from H (0,1)).2 := by
    exact catenoidCoordinate_trace (show (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) from H.toLinearMap)
  change CovariantHessian.laplacian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F) f p = _
  rw [ht]
  have hM : (filledDoublingScale d p.1)^2 ≠ 0 := by
    rw [← filledDoubling_metric_eq_scale]
    exact (scaledCatenoidMetricCoefficient_pos (filledDoublingWaist_pos hd0 hd) p.1).ne'
  calc
    _ = (fderiv ℝ (fun q => fderiv ℝ f q (1,0)) p (1,0) +
          fderiv ℝ (fun q => fderiv ℝ f q (0,1)) p (0,1)) /
        ((filledDoublingScale d p.1)^2) := by
      apply (eq_div_iff hM).2
      nlinarith
    _ = _ := by ring


end Steklov.Realization.Analytic
