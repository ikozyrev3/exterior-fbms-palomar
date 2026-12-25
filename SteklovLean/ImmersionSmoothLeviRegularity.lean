module

public import SteklovLean.ImmersionLeviCivita

@[expose] public section

/-!
# Regularity of the induced Levi--Civita connection of a smooth immersion

The original immersion-induced connection was selected using only the C²
immersion structure, so its initial regularity certificate is C⁰.  For a
smooth immersion its metric is smooth.  Uniqueness of the metric-compatible,
torsion-free connection identifies its action on differentiable sections
with the C¹ connection constructed from that smooth metric.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionSmoothLeviRegularity

open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- On every globally C² tangent section of a smooth immersion, the actual
induced Levi--Civita derivative is a C¹ section of the connection-action
bundle.  This supplies the inner-connection regularity needed to form the
global intrinsic Riemann commutator on the compact core. -/
theorem inducedLeviConnection_action_contMDiff_one
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (σ : ∀ p : M, TangentSpace I p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% σ)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p => (TotalSpace.mk' (E →L[ℝ] E) p
        (inducedLeviConnection F σ p) :
          TotalSpace (E →L[ℝ] E)
            (fun q => TangentSpace I q →L[ℝ] TangentSpace I q))) := by
  let g := pullbackContMDiffRiemannianMetric F
  let gs := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (fun p : M => TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M => TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 2 E
      (fun p : M => TangentSpace I p) :=
    ⟨gs.inner, gs.contMDiff.of_le (by norm_num), fun _ _ _ => rfl⟩
  letI : IsManifold I (1 + 1) M := by norm_num; infer_instance
  letI : IsManifold I (2 + 1) M := by norm_num; infer_instance
  letI : ContMDiffVectorBundle 2 E (TangentSpace I (M := M)) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨cov, hcov, _hmetric, _htorsion, hunique⟩ :=
    GlobalLeviCandidate.exists_metricCompatible_torsionFree_connection_of_smooth
      (E := E) (M := M) I
  have heq (p : M) : inducedLeviConnection F σ p = cov σ p := by
    have hp : MDiffAt (T% σ) p := (hσ p).mdifferentiableAt (by norm_num)
    exact (hunique (inducedLeviConnection F)
      (inducedLeviConnection_metric F)
      (inducedLeviConnection_torsion_eq_zero F) hp).symm
  have hsigma : ContMDiff I (I.prod 𝓘(ℝ, E)) (1 + 1) (T% σ) := by
    convert hσ using 1; norm_num
  have hc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p => (TotalSpace.mk' (E →L[ℝ] E) p (cov σ p) :
        TotalSpace (E →L[ℝ] E)
          (fun q => TangentSpace I q →L[ℝ] TangentSpace I q))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using hsigma)
  convert hc using 1
  funext p
  simp only [Bundle.TotalSpace.mk.injEq]
  exact ⟨trivial, heq_of_eq (heq p)⟩

/-- The inner induced-Levi derivative of a C² tangent field along a C¹
tangent field is C¹ everywhere on the original smooth immersion. -/
theorem inducedLeviConnection_inner_contMDiff_one
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (σ Y : ∀ p : M, TangentSpace I p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% σ))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% fun p => inducedLeviConnection F σ p (Y p)) :=
  (inducedLeviConnection_action_contMDiff_one F hF σ hσ).clm_bundle_apply hY

end SteklovLean.ImmersionSmoothLeviRegularity


