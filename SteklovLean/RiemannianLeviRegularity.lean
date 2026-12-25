module

public import SteklovLean.RiemannianLeviCivita

@[expose] public section

/-! Intrinsic Levi--Civita action regularity without an immersion hypothesis. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RiemannianLeviRegularity
open RiemannianLeviCivita
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- The chosen intrinsic Levi--Civita connection has C¹ action on every
C² tangent section, using uniqueness and the existing smooth-metric construction. -/
theorem connection_action_contMDiff_one
    (σ : ∀ p : M, TangentSpace I p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% σ)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p => (TotalSpace.mk' (E →L[ℝ] E) p
        (connection I σ p) :
          TotalSpace (E →L[ℝ] E)
            (fun q => TangentSpace I q →L[ℝ] TangentSpace I q))) := by
  letI : IsManifold I (1 + 1) M := by norm_num; infer_instance
  letI : IsManifold I (2 + 1) M := by norm_num; infer_instance
  letI : ContMDiffVectorBundle 2 E (TangentSpace I (M := M)) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨cov, hcov, _hmetric, _htorsion, hunique⟩ :=
    GlobalLeviCandidate.exists_metricCompatible_torsionFree_connection_of_smooth
      (E := E) (M := M) I
  have heq (p : M) : connection I σ p = cov σ p := by
    have hp : MDiffAt (T% σ) p := (hσ p).mdifferentiableAt (by norm_num)
    exact (hunique (connection I)
      (connection_metric I)
      (connection_torsion_eq_zero I) hp).symm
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

/-- Intrinsic differentiation of a C² field along a C¹ field is C¹. -/
theorem connection_inner_contMDiff_one
    (σ Y : ∀ p : M, TangentSpace I p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% σ))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% fun p => connection I σ p (Y p)) :=
  (connection_action_contMDiff_one I σ hσ).clm_bundle_apply hY

end SteklovLean.RiemannianLeviRegularity


