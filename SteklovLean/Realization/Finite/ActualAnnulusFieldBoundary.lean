module

public import SteklovLean.Realization.Finite.ActualAnnulusGraphBoundary

@[expose] public section

/-! Transfer of scalar derivatives through the actual annulus graph chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- If a scalar in horizontal coordinates agrees with the native field,
its straight-edge normal derivative is the meridian derivative divided
by the actual horizontal speed. -/
theorem articleActualAnnulusField_boundary_derivative {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (θ φ : ℝ)
    (hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis ≠ 0)
    (g : ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ)
    (he : ∀ᶠ q in 𝓝 (Real.artanh c, φ),
      G (articleHorizontalProjection (articleAnnulusVerticalParam c θ) q) = g q)
    (hG : DifferentiableAt ℝ G
      (articleHorizontalProjection (articleAnnulusVerticalParam c θ) (Real.artanh c, φ)))
    {v : ℝ} (hg : HasDerivAt (fun t => g (t, φ)) v (Real.artanh c)) :
    HasDerivAt
      (fun x => G (x, (articleHorizontalProjection
        (articleAnnulusVerticalParam c θ) (Real.artanh c, φ)).2))
      (v / (c * (4 / ‖(articleAnnulusHalfCenterFrame c θ 0).symm
        (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis‖^2))) 0 := by
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  let d := c * (4 / ‖(articleAnnulusHalfCenterFrame c θ 0).symm
        (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis‖^2)
  have hd : d ≠ 0 := by
    dsimp [d]
    have hn := norm_pos_iff.mpr hX
    positivity
  have h0 : (H (Real.artanh c, φ)).1 = 0 :=
    articleActualAnnulusChart_boundary_axis hc hc1 θ 0 φ
  have hh : HasDerivAt (fun t => H (t, φ)) (d, 0) (Real.artanh c) := by
    have h := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt
      (Real.artanh c) (articleAnnulusVerticalParam_boundary_derivative hc hc1 θ φ hX)
    change HasDerivAt (fun t => (articleAnnulusVerticalParam c θ (t, φ)).1)
      (d, 0) (Real.artanh c) at h
    exact h
  have he' : (G ∘ (fun t => H (t, φ))) =ᶠ[𝓝 (Real.artanh c)]
      (fun t => g (t, φ)) := by
    have hp : ContinuousAt (fun t : ℝ => (t, φ)) (Real.artanh c) := by fun_prop
    exact hp.tendsto.eventually he
  have hc' := hG.hasFDerivAt.comp_hasDerivAt (Real.artanh c) hh
  have hder : (fderiv ℝ G (H (Real.artanh c, φ))) (d, 0) = v :=
    (hc'.congr_of_eventuallyEq he'.symm).unique hg
  have hd' : (fderiv ℝ G (H (Real.artanh c, φ))) (1, 0) = v / d := by
    have hv : ((d, 0) : ℝ × ℝ) = d • (1, 0) := by ext <;> simp
    rw [hv, map_smul, smul_eq_mul] at hder
    exact (eq_div_iff hd).2 (by simpa [mul_comm] using hder)
  have hp : HasDerivAt (fun x : ℝ => (x, (H (Real.artanh c, φ)).2))
      (1, 0) 0 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hG' : HasFDerivAt G (fderiv ℝ G (H (Real.artanh c, φ)))
      ((fun x : ℝ => (x, (H (Real.artanh c, φ)).2)) 0) := by
    have heq : (0, (H (Real.artanh c, φ)).2) = H (Real.artanh c, φ) := by
      exact Prod.ext h0.symm rfl
    simpa only [heq] using hG.hasFDerivAt
  simpa only [Function.comp_def, hd', H, d] using hG'.comp_hasDerivAt 0 hp

/-- The chart conformal denominator has derivative -c in the native
meridian direction at the marked point. -/
theorem articleActualAnnulusChart_denom_time_derivative {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (θ : ℝ) :
    HasDerivAt (fun t => sphereChartDenom (articleActualAnnulusChart c θ 0 t θ))
      (-c) (Real.artanh c) := by
  have hD : HasFDerivAt sphereChartDenom
      (sphereChartDenomDerivative 0) 0 := by
    simpa only [articleActualAnnulusChart_center hc hc1] using
      (show HasFDerivAt sphereChartDenom (sphereChartDenomDerivative 0) 0 from by
        have h := (((hasFDerivAt_const (x := (0 : ExteriorAmbient)) (c := (1 : ℝ))).sub
          sphereChartFirstCoordinateCLM.hasFDerivAt).add
          ((hasStrictFDerivAt_norm_sq (0 : ExteriorAmbient)).hasFDerivAt.const_mul (1/4 : ℝ)))
        apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_fderiv
        · ext v
          simp [sphereChartDenomDerivative, sphereChartFirstCoordinateCLM]
        · intro X
          simp [sphereChartDenom, sphereChartFirstCoordinateCLM]
          ring)
  have hD' : HasFDerivAt sphereChartDenom (sphereChartDenomDerivative 0)
      (articleActualAnnulusChart c θ 0 (Real.artanh c) θ) := by
    rw [articleActualAnnulusChart_center hc hc1]
    exact hD
  have h := hD'.comp_hasDerivAt (Real.artanh c)
    (articleActualAnnulusChart_time_derivative_eq hc hc1 θ 0)
  have hv : sphereChartDenomDerivative 0 (c • sphereChartXAxis) = -c := by
    simp [sphereChartDenomDerivative, sphereChartFirstCoordinateCLM, sphereChartXAxis]
  simpa only [Function.comp_def, hv] using h

/-- The physical Robin condition becomes a straight Neumann condition for
the conformally weighted vertical displacement at the marked point.
The representation and differentiability of the actual graph are explicit. -/
theorem articleActualAnnulusField_robin_to_neumann {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (θ : ℝ) (f : ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ)
    (he : ∀ᶠ q in 𝓝 (Real.artanh c, θ),
      G (articleHorizontalProjection (articleAnnulusVerticalParam c θ) q) =
        sphereChartDenom (articleActualAnnulusChart c θ 0 q.1 q.2) * f q)
    (hG : DifferentiableAt ℝ G
      (articleHorizontalProjection (articleAnnulusVerticalParam c θ) (Real.artanh c, θ)))
    (hf : HasDerivAt (fun t => f (t, θ)) (c * f (Real.artanh c, θ)) (Real.artanh c)) :
    HasDerivAt (fun x => G (x, 0)) 0 0 := by
  have hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) θ) + sphereChartXAxis ≠ 0 := by
    rw [articleAnnulusHalfCenterFrame_symm_center hc hc1]
    intro h
    have hh := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hh
  have h0 : sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c) θ) = 1 := by
    simp [articleActualAnnulusChart_center hc hc1, sphereChartDenom]
  have hv : HasDerivAt
      (fun t => sphereChartDenom (articleActualAnnulusChart c θ 0 t θ) * f (t, θ))
      0 (Real.artanh c) := by
    have h := (articleActualAnnulusChart_denom_time_derivative hc hc1 θ).mul hf
    change HasDerivAt (fun t => sphereChartDenom
      (articleActualAnnulusChart c θ 0 t θ) * f (t, θ)) _ _ at h
    rw [h0] at h
    have heq : -c * f (Real.artanh c, θ) + 1 * (c * f (Real.artanh c, θ)) = 0 := by ring
    rw [heq] at h
    exact h
  have hh := articleActualAnnulusField_boundary_derivative hc hc1 θ θ hX
    (fun q => sphereChartDenom (articleActualAnnulusChart c θ 0 q.1 q.2) * f q)
    G he hG hv
  have h1 : (articleHorizontalProjection (articleAnnulusVerticalParam c θ)
      (Real.artanh c, θ)).2 = 0 := by
    simp [articleHorizontalProjection, articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates, articleActualAnnulusChart_center hc hc1]
  simpa only [h1, zero_div] using hh

end SteklovLean.Realization.Finite


