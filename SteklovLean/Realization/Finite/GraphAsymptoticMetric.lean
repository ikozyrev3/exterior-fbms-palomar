module

public import SteklovLean.Realization.Finite.GraphLogarithmicOscillation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric

theorem complexCartesianVector_norm (i : Fin 2) : ‖complexCartesianVector i‖ = 1 := by
  fin_cases i <;> simp [complexCartesianVector]


theorem complexFunctional_product_bound (D : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    |D v*D w| ≤ ‖D‖^2*‖v‖*‖w‖ := by
  have hh := mul_le_mul (D.le_opNorm v) (D.le_opNorm w) (norm_nonneg _) (by positivity)
  simpa only [Real.norm_eq_abs,← abs_mul] using hh.trans_eq (by ring)


theorem graphAreaMetricMatrix_sub_identity_bound (f : ℂ → ℝ) (z : ℂ) (i j : Fin 2) :
    |graphAreaMetricMatrix f z i j-(if i=j then 1 else 0)| ≤ 2*‖fderiv ℝ f z‖^2 := by
  let d : ℝ := if i=j then 1 else 0
  have hd : |d| ≤ 1 := by dsimp [d]; split_ifs <;> norm_num
  have hW := heightGraphAreaDensity_ge_one f z
  have hp := heightGraphAreaDensity_pos f z
  have hc : |heightGraphAreaDensity f z-1| ≤ ‖fderiv ℝ f z‖^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hW)]
    have hh := heightGraphAreaDensity_sub_one_le_half_derivative_sq f z
    nlinarith [sq_nonneg ‖fderiv ℝ f z‖]
  have hprod : |fderiv ℝ f z (complexCartesianVector j)*heightGraphFluxComponent f (complexCartesianVector i) z| ≤
      ‖fderiv ℝ f z‖^2 := by
    unfold heightGraphFluxComponent
    rw [← mul_div_assoc,abs_div,abs_of_pos hp]
    apply (div_le_self (abs_nonneg _) hW).trans
    simpa only [complexCartesianVector_norm,mul_one] using
      complexFunctional_product_bound (fderiv ℝ f z) (complexCartesianVector j) (complexCartesianVector i)
  have he : graphAreaMetricMatrix f z i j-d = (heightGraphAreaDensity f z-1)*d-
      fderiv ℝ f z (complexCartesianVector j)*heightGraphFluxComponent f (complexCartesianVector i) z := by
    rw [graphAreaMetricMatrix_eq_density_flux]
    dsimp [d]
    ring
  change |graphAreaMetricMatrix f z i j-d| ≤ _
  rw [he]
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul]
  have hm := mul_le_mul hc hd (abs_nonneg _) (sq_nonneg ‖fderiv ℝ f z‖)
  nlinarith

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


