module

public import SteklovLean.Realization.Analytic.ChartContinuity
public import SteklovLean.Realization.Nonlinear.CurvatureMap

@[expose] public section

/-! **prop:projected, continuity in the force: the curvature at one point.** Let the charts `X p` be represented near a point by one function that is three times differentiable in the parameters and the point (`IsLocalChart`). For a fixed
height `u` the normalized mean curvature of the auxiliary graph of `u` over `X p` at the point is continuous in `p`. The normal of the chart enters the graph, hence three derivatives. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open Nonlinear Jets Holder
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jets of order two of the slices depend continuously on the parameter. -/
theorem vjet_slice_continuousAt {Z : V × ℝ × ℝ → ExteriorAmbient} {v₀ : V} {q₀ : ℝ × ℝ} (h : ContDiffAt ℝ 2 Z (v₀, q₀)) (m : Fin 6) : ContinuousAt (fun v => vjet (fun q => Z (v, q)) q₀ m) v₀ := by
  have ct : ContinuousAt (fun v : V => (v, q₀)) v₀ := by fun_prop
  have near : ∀ᶠ v in 𝓝 v₀, ContDiffAt ℝ 2 Z (v, q₀) := ct.eventually (h.eventually (by simp))
  have key (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 2) (w : Fin n → ℝ × ℝ) : ContinuousAt (fun v => iteratedFDeriv ℝ n (fun q => Z (v, q)) q₀ w) v₀ := by
    have c : ContinuousAt (fun v => iteratedFDeriv ℝ n Z (v, q₀) fun i => ((0 : V), w i)) v₀ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V × ℝ × ℝ) ExteriorAmbient fun i => ((0 : V), w i)).continuous.continuousAt.comp (ContinuousAt.comp (f := fun v : V => (v, q₀)) (h.continuousAt_iteratedFDeriv hn) ct)
    refine c.congr (near.mono fun v hv => ?_)
    exact (congrArg (fun T => T w) (iteratedFDeriv_slice (hv.of_le hn))).symm
  have k0 := key 0 (by norm_num) ![]
  have k1 (a : ℝ × ℝ) := key 1 (by norm_num) ![a]
  have k2 (a b : ℝ × ℝ) := key 2 le_rfl ![a, b]
  simp only [iteratedFDeriv_zero_apply] at k0
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at k1
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at k2
  fin_cases m
  · exact k0
  · exact k1 _
  · exact k1 _
  · exact k2 _ _
  · exact k2 _ _
  · exact k2 _ _


theorem slice_fderiv {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {y : V × ℝ × ℝ} (h : DifferentiableAt ℝ 𝒳 y) : fderiv ℝ (fun q => 𝒳 (y.1, q)) y.2 = (fderiv ℝ 𝒳 y).comp (ContinuousLinearMap.inr ℝ V (ℝ × ℝ)) :=
  (HasFDerivAt.comp y.2 (g := 𝒳) (f := fun q => (y.1, q)) h.hasFDerivAt (hasFDerivAt_prodMk_right y.1 y.2)).fderiv


/-- The normalized curvature at a point depends on the germs of the chart and of the height. -/
theorem chartCurvature_congr {β : Phase × ℝ → Phase} {X X' : ℝ × ℝ → ExteriorAmbient} {u u' : ℝ × ℝ → ℝ} {r : ℝ} {p : ℝ × ℝ} (h : X =ᶠ[𝓝 p] X') (hu : u =ᶠ[𝓝 p] u') : chartCurvature β X r u p = chartCurvature β X' r u' p := by
  have n : chartNormal X =ᶠ[𝓝 p] chartNormal X' := (h.fderiv (𝕜 := ℝ)).mono fun q hq => by simp only [chartNormal, hq]
  have e : auxiliaryChartGraph β X (chartNormal X) u =ᶠ[𝓝 p] auxiliaryChartGraph β X' (chartNormal X') u' := by
    filter_upwards [h, n, hu] with q h1 h2 h3
    simp only [auxiliaryChartGraph, h1, h2, h3]
  rw [chartCurvature, chartCurvature, surfaceEntries_congr e, h.self_of_nhds]


end Steklov.Realization.Analytic
