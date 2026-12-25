module

public import SteklovLean.Realization.Analytic.EdgeHeight
public import SteklovLean.Realization.Analytic.RecentredCut

@[expose] public section

/-! **The conormal of a surface in a half tube is radial on the edge.** If the height of the surface over the catenoid satisfies the edge condition, then the surface, read in the marked
coordinate, has on the edge a derivative in the direction normal to the edge that is a positive multiple of the position (`tube_surface_conormal`). -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Collar
open Jets
open SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

/-- The sphere chart carries its first axis, over the edge, to a positive multiple of the position. -/
theorem sphereChart_radial {Z : ExteriorAmbient} (h0 : Z.ofLp 0 = 0) : ‖sphereChart Z‖ = 1 ∧ ∃ m : ℝ, 0 < m ∧ fderiv ℝ sphereChart Z sphereChartXAxis = m • sphereChart Z := by
  have den : 0 < sphereChartDenom Z := by unfold sphereChartDenom; rw [h0]; positivity
  have n2 : ‖sphereChart Z‖ ^ 2 = 1 := by
    have h := sphereChart_norm_sq_sub_one Z den.ne'
    rw [h0] at h
    simp at h
    linarith
  have inv := sphereChartInverse_leftInverse_of_denom_pos Z den
  have ne : sphereChart Z + sphereChartXAxis ≠ 0 := by
    intro e
    have z : Z = 0 := by rw [← inv]; simp [sphereChartInverse, e]
    rw [z, sphereChart_zero] at e
    have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
    simp [sphereChartXAxis] at h
  refine ⟨by nlinarith [norm_nonneg (sphereChart Z)], ‖sphereChart Z + sphereChartXAxis‖ ^ 2 / 4, by have := norm_pos_iff.mpr ne; positivity, ?_⟩
  have rad := sphereChartInverse_fderiv_radial_unit _ n2 ne
  have d1 : HasFDerivAt sphereChartInverse (fderiv ℝ sphereChartInverse (sphereChart Z)) (sphereChart Z) :=
    ((sphereChartInverse_contDiffAt_of_not_southPole _ ne).differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt sphereChart (fderiv ℝ sphereChart Z) (sphereChartInverse (sphereChart Z)) := by
    rw [inv]; exact ((sphereChart_contDiffAt_of_denom_ne Z den.ne').differentiableAt (by simp)).hasFDerivAt
  have d3 : HasFDerivAt (sphereChart ∘ sphereChartInverse) (ContinuousLinearMap.id ℝ ExteriorAmbient) (sphereChart Z) := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    have o : IsOpen {X : ExteriorAmbient | X + sphereChartXAxis ≠ 0} := isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
    filter_upwards [o.mem_nhds ne] with X hX
    exact sphereChart_rightInverse X hX
  have e := DFunLike.congr_fun ((d2.comp _ d1).unique d3) (sphereChart Z)
  change fderiv ℝ sphereChart Z (fderiv ℝ sphereChartInverse (sphereChart Z) (sphereChart Z)) = sphereChart Z at e
  rw [rad, map_smul] at e
  have p : 0 < ‖sphereChart Z + sphereChartXAxis‖ ^ 2 := by have := norm_pos_iff.mpr ne; positivity
  have e' := congrArg (fun X => (‖sphereChart Z + sphereChartXAxis‖ ^ 2 / 4) • X) e
  simp only [smul_smul] at e'
  rwa [div_mul_div_cancel₀ (by norm_num), div_self p.ne', one_smul] at e'

/-- **The conormal of the surface.** -/
theorem tube_surface_conormal {c : ℝ} {θ : Real.Angle} {r : ℝ} {M : ℕ → ℝ} (hT : TubeBounds true (halfTube c θ.toReal) r M) (hr : 0 < r) (hM : 0 ≤ M 2) (small : M 2 * r ≤ 1 / 8)
    (con : ∀ y ∈ tube true r, y.1.re = 0 → ∃ k : ℝ, fderivWithin ℝ (halfTube c θ.toReal) (tube true r) y (1, 0) = k • ((1, 0) : V)) {h : ℂ → ℝ} {x : ℂ} (x0 : x.re = 0) (hh : EdgeFlat h x)
    (ev : ∀ᶠ y in 𝓝[side true] x, (y, h y) ∈ tube true r ∧ (halfTube c θ.toReal (y, h y)).1 ≠ 0) :
    ‖endpoint (halfPhase c θ.toReal x, h x)‖ = 1 ∧ ∃ (D : ℂ →L[ℝ] ExteriorAmbient) (m : ℝ), 0 < m ∧ HasFDerivWithinAt (fun y => endpoint (halfPhase c θ.toReal y, h y)) D (side true) x ∧
      D 1 = m • endpoint (halfPhase c θ.toReal x, h x) := by
  let T := halfTube c θ.toReal
  have hx : x ∈ side true := x0.ge
  obtain ⟨L, d1, d2⟩ := hh
  have hy := (ev.self_of_nhdsWithin hx).1
  obtain ⟨k, hk⟩ := con _ hy x0
  have nA := (tube_deriv hT hr hy).trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy.2).le hM).trans small)
  have k0 : 0 < k := by
    have a := (near_id nA (v := ((1, 0) : V)) (by simp [Prod.norm_def])).1
    rw [hk] at a
    have b := (Complex.abs_re_le_norm _).trans a
    simp at b
    linarith [(abs_le.mp b).1]
  -- the surface through the chart
  have place (y : ℂ) (ne : (T (y, h y)).1 ≠ 0) : endpoint (halfPhase c θ.toReal y, h y) = halfFrame c θ (sphereChart (chartVec (T (y, h y)))) := by
    have := halfTube_space (c := c) (θ := θ) (f := fun _ => (T (y, h y)).2) (w := (T (y, h y)).1) ne rfl
    rw [← this]
    congr 2
  let S := side true ∩ {y | (y, h y) ∈ tube true r}
  have hS : S ∈ 𝓝[side true] x := inter_mem self_mem_nhdsWithin (ev.mono fun _ h => h.1)
  have g1 : HasFDerivWithinAt (fun y => T (y, h y)) ((fderivWithin ℝ T (tube true r) (x, h x)).comp ((ContinuousLinearMap.id ℝ ℂ).prod L)) (side true) x :=
    (HasFDerivWithinAt.comp x (g := T) (f := fun y => (y, h y)) (hT.smooth.differentiableOn (by simp) _ hy).hasFDerivWithinAt (((hasFDerivWithinAt_id x _).prodMk d1).mono inter_subset_left)
      fun y hy => hy.2).mono_of_mem_nhdsWithin hS
  let Z := chartVec (T (x, h x))
  have Z0 : Z.ofLp 0 = 0 := by
    have e := hT.edge rfl _ hy x0
    have e' : (chartSplit Z).1.re = Z.ofLp 0 := rfl
    rw [← e', chartSplit_vec]; exact e
  obtain ⟨n1, m, hm, rad⟩ := sphereChart_radial Z0
  have den : 0 < sphereChartDenom Z := by unfold sphereChartDenom; rw [Z0]; positivity
  have g2 : HasFDerivAt sphereChart (fderiv ℝ sphereChart Z) Z := ((sphereChart_contDiffAt_of_denom_ne Z den.ne').differentiableAt (by simp)).hasFDerivAt
  have g3 : HasFDerivWithinAt (fun y => chartVec (T (y, h y))) (chartVec.comp ((fderivWithin ℝ T (tube true r) (x, h x)).comp ((ContinuousLinearMap.id ℝ ℂ).prod L))) (side true) x :=
    chartVec.hasFDerivAt.comp_hasFDerivWithinAt x g1
  have g4 := (halfFrame c θ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt x (g2.comp_hasFDerivWithinAt x g3)
  have ex := place x (ev.self_of_nhdsWithin hx).2
  refine ⟨by rw [ex, LinearIsometryEquiv.norm_map]; exact n1, _, k * m, mul_pos k0 hm, g4.congr_of_eventuallyEq (ev.mono fun y hy => place y hy.2) ex, ?_⟩
  change halfFrame c θ (fderiv ℝ sphereChart Z (chartVec (fderivWithin ℝ T (tube true r) (x, h x) (1, L 1)))) = _
  have v1 : chartVec (k • ((1, 0) : V)) = k • sphereChartXAxis := by
    ext i; fin_cases i <;> simp [chartVec, sphereChartXAxis]
  rw [d2, hk, v1, map_smul, rad, ex, map_smul, map_smul, smul_smul]

end Steklov.Realization.Analytic.Collar
