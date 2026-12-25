module

public import SteklovLean.Realization.Finite.GraphEquationDivergence

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

theorem compactTest_mul_integrable {a ψ : ℂ → ℝ} {s : Set ℂ}
    (ha : ContinuousOn a s) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ s) : Integrable (fun z ↦ a z * ψ z) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (show Function.support (fun z ↦ a z * ψ z) ⊆ tsupport ψ from
      fun z hz ↦ subset_tsupport ψ (by
        intro he
        exact hz (by simp [he])))).mp
  exact (ha.mono hsupp |>.mul hψ.continuousOn).integrableOn_compact hc

/-- Local smoothness of the coefficient suffices: no extension of the
coefficient across the excluded disk is differentiated. -/
theorem compactTest_integrationByParts {a ψ : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ s) (v : ℂ) :
    (∫ z, a z * fderiv ℝ ψ z v) = -(∫ z, fderiv ℝ a z v * ψ z) := by
  have hda : ContinuousOn (fun z ↦ fderiv ℝ a z v) s :=
    ((ha.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hdψ : Continuous (fun z ↦ fderiv ℝ ψ z v) :=
    ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hdc : HasCompactSupport (fun z ↦ fderiv ℝ ψ z v) := hc.fderiv_apply ℝ v
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (compactTest_mul_integrable hda hψ.continuous hc hsupp)
    (compactTest_mul_integrable ha.continuousOn hdψ hdc
      ((tsupport_fderiv_apply_subset ℝ v).trans hsupp))
    (compactTest_mul_integrable ha.continuousOn hψ.continuous hc hsupp)
  · intro z hz
    exact (ha.contDiffAt (hs.mem_nhds (hsupp hz))).differentiableAt (by simp)
  · intro z _
    exact hψ.differentiable (by simp) z

theorem heightGraphFluxComponent_contDiffOn {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (u : ℂ) :
    ContDiffOn ℝ ∞ (heightGraphFluxComponent f u) s := by
  have hD := hf.fderiv_of_isOpen hs (m := ∞) (by simp)
  have ha := hD.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hb := hD.clm_apply (contDiffOn_const (c := Complex.I))
  have hW : ContDiffOn ℝ ∞ (heightGraphAreaDensity f) s :=
    (((contDiffOn_const.add (ha.pow 2)).add (hb.pow 2)).sqrt (by
      intro z _
      change 1+(fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2 ≠ 0
      positivity))
  exact (hD.clm_apply contDiffOn_const).div hW
    (fun z _ ↦ ne_of_gt (heightGraphAreaDensity_pos f z))

theorem heightGraphFlux_test_integrable {f ψ : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ s) (u v : ℂ) :
    Integrable (fun z ↦ heightGraphFluxComponent f u z * fderiv ℝ ψ z v) := by
  exact compactTest_mul_integrable (heightGraphFluxComponent_contDiffOn hs hf u).continuousOn
    (((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hsupp)

theorem heightGraphFlux_integrationByParts {f ψ : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ s) :
    (∫ z, heightGraphFluxComponent f 1 z * fderiv ℝ ψ z 1 +
      heightGraphFluxComponent f Complex.I z * fderiv ℝ ψ z Complex.I) =
      -(∫ z, heightGraphFluxDivergence f z * ψ z) := by
  have hA := heightGraphFluxComponent_contDiffOn hs hf (1 : ℂ)
  have hB := heightGraphFluxComponent_contDiffOn hs hf Complex.I
  have hiA := compactTest_mul_integrable
    (((hA.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    hψ.continuous hc hsupp (a := fun z ↦ fderiv ℝ (heightGraphFluxComponent f 1) z 1)
  have hiB := compactTest_mul_integrable
    (((hB.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    hψ.continuous hc hsupp (a := fun z ↦ fderiv ℝ (heightGraphFluxComponent f Complex.I) z Complex.I)
  rw [integral_add (heightGraphFlux_test_integrable hs hf hψ hc hsupp 1 1)
    (heightGraphFlux_test_integrable hs hf hψ hc hsupp Complex.I Complex.I),
    compactTest_integrationByParts hs hA hψ hc hsupp 1,
    compactTest_integrationByParts hs hB hψ hc hsupp Complex.I]
  simp only [heightGraphFluxDivergence, add_mul]
  rw [integral_add hiA hiB]
  ring

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Weak equation on the original horizontal plane with its actual Lebesgue
measure, for every smooth compactly supported original-exterior test. -/
theorem ArticleExteriorMinimalSurface.graph_weak_equation
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ {z : ℂ | G.radius < ‖z‖}) :
    (∫ z, heightGraphFluxComponent G.height 1 z * fderiv ℝ ψ z 1 +
      heightGraphFluxComponent G.height Complex.I z * fderiv ℝ ψ z Complex.I) = 0 := by
  rw [heightGraphFlux_integrationByParts (isOpen_complexExterior G.radius)
    G.height_smooth hψ hc hsupp]
  have he : (fun z ↦ heightGraphFluxDivergence G.height z * ψ z) = fun _ ↦ (0 : ℝ) := by
    funext z
    by_cases hz : z ∈ tsupport ψ
    · rw [S.graph_flux_divergence_zero F G ⟨z, hsupp hz⟩, zero_mul]
    · have hzero : ψ z = 0 := by
        by_contra hn
        exact hz (subset_tsupport ψ hn)
      rw [hzero, mul_zero]
  rw [he, integral_zero, neg_zero]

end SteklovLean.Realization.Finite


