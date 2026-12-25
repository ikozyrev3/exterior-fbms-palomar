module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.BridgeJets
public import SteklovLean.Realization.Finite.BridgeMiddleJet

@[expose] public section

/-! **prop:operator, graphs over a ring near a centre.** In the coordinates `r = a cosh σ` of the neck the horizontal part of a graph over a ring is the one
of the catenoid, and the height `a arcosh (r/a)` is `a σ`. Hence a graph whose height differs from the catenoid tail by `O(𝔯²)` is `O(𝔯)`-close to the
catenoid, and the operator comparison of the necks holds for it. This covers the matching region between the bridges and the plateau graphs. At a half
centre the graph is composed with the chart `Ξ`. -/
noncomputable section
open Set Metric
open scoped ContDiff ENNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature

section Bounds
variable {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {D : Set (ℝ × ℝ)} {M M' : ℝ}

theorem C3Bound.mono {f : ℝ × ℝ → G} (h : C3Bound D M f) (hM : M ≤ M') : C3Bound D M' f := ⟨h.smooth, fun j hj p hp => (h.bound j hj p hp).trans hM⟩

theorem C3Bound.congr (hD : IsOpen D) {f g : ℝ × ℝ → G} (h : C3Bound D M f) (e : ∀ p ∈ D, g p = f p) : C3Bound D M g :=
  ⟨h.smooth.congr e, fun j hj p hp => by
    rw [((Filter.eventuallyEq_of_mem (hD.mem_nhds hp) e).iteratedFDeriv ℝ j).eq_of_nhds]; exact h.bound j hj p hp⟩

theorem C3Bound.at (hD : IsOpen D) {f : ℝ × ℝ → G} (h : C3Bound D M f) {j : ℕ} (hj : j ≤ 3) {p : ℝ × ℝ} (hp : p ∈ D) : ContDiffAt ℝ j f p :=
  (h.smooth.contDiffAt (hD.mem_nhds hp)).of_le (by exact_mod_cast hj)

theorem C3Bound.add (hD : IsOpen D) {f g : ℝ × ℝ → G} (hf : C3Bound D M f) (hg : C3Bound D M' g) : C3Bound D (M + M') fun p => f p + g p :=
  ⟨hf.smooth.add hg.smooth, fun j hj p hp => by
    have e : iteratedFDeriv ℝ j (fun p => f p + g p) p = _ := iteratedFDeriv_add_apply (hf.at hD hj hp) (hg.at hD hj hp)
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hf.bound j hj p hp) (hg.bound j hj p hp))⟩

theorem C3Bound.smul (hD : IsOpen D) {f : ℝ × ℝ → G} (hf : C3Bound D M f) {r : ℝ} (hr : 0 ≤ r) : C3Bound D (r * M) fun p => r • f p :=
  ⟨hf.smooth.const_smul r, fun j hj p hp => by
    have e : iteratedFDeriv ℝ j (fun p => r • f p) p = _ := iteratedFDeriv_const_smul_apply (hf.at hD hj hp)
    rw [e, norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hf.bound j hj p hp) hr⟩

theorem C3Bound.clm (hD : IsOpen D) {f : ℝ × ℝ → G} (hf : C3Bound D M f) (L : G →L[ℝ] G') (hL : ‖L‖ ≤ 1) : C3Bound D M fun p => L (f p) :=
  ⟨L.contDiff.comp_contDiffOn hf.smooth, fun j hj p hp =>
    ((L.norm_iteratedFDeriv_comp_left (hf.at hD hj hp) le_rfl).trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans (hf.bound j hj p hp)⟩

theorem C3Bound.of_jet (hD : IsOpen D) {f : ℝ × ℝ → G} (h : JetBound D M f) : C3Bound D M f :=
  ⟨fun p hp => (((h p hp).1.of_le (by simp)) : ContDiffAt ℝ 3 f p).contDiffWithinAt, fun j hj p hp => (h p hp).2 j (by omega)⟩

/-- **Composition with a dilated chart.** If `ρ^j ‖D^j g‖ ≤ B` on `U` for `j ≤ 3` and `z` is bounded by `M ≥ 1` through order three, then `g (ρ z)` is bounded
by `6 B M³`. -/
theorem C3Bound.dilation {g : G → G'} {U : Set G} {z : ℝ × ℝ → G} {ρ B : ℝ} (hD : IsOpen D) (hU : IsOpen U) (hρ : 0 < ρ) (hg : ContDiffOn ℝ 3 g U)
    (hB0 : 0 ≤ B) (hz : C3Bound D M z) (hM : 1 ≤ M) (hzU : ∀ p ∈ D, ρ • z p ∈ U) (hB : ∀ j ≤ 3, ∀ p ∈ D, ρ ^ j * ‖iteratedFDeriv ℝ j g (ρ • z p)‖ ≤ B) :
    C3Bound D (6 * B * M ^ 3) fun p => g (ρ • z p) := by
  let T := (fun y : G => ρ • y) ⁻¹' U
  have hT : IsOpen T := hU.preimage (continuous_const_smul ρ)
  have cg : ContDiffOn ℝ 3 (fun y => g (ρ • y)) T := hg.comp (contDiff_const_smul ρ).contDiffOn fun _ h => h
  refine ⟨cg.comp hz.smooth hzU, fun j hj p hp => ?_⟩
  have h1 := norm_iteratedFDerivWithin_comp_le (n := j) (x := p) (C := B) (D := M) cg hz.smooth (by exact_mod_cast hj) hT.uniqueDiffOn hD.uniqueDiffOn hzU hp
    (fun i hi => by
      have h2 := iteratedFDerivWithin_dilation U hU.uniqueDiffOn g hρ.ne' i (hzU p hp)
      rw [show (fun y => g (ρ • y)) = fun y => g (ρ • y) from rfl, h2, norm_smul, Real.norm_of_nonneg (by positivity), iteratedFDerivWithin_of_isOpen i hU (hzU p hp)]
      exact hB i (hi.trans hj) p hp)
    fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hD hp]
      exact (hz.bound i (hi.trans hj) p hp).trans (le_self_pow₀ hM (by omega))
  rw [iteratedFDerivWithin_of_isOpen j hD hp] at h1
  have h2 : (j.factorial : ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ Nat.factorial 3)
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 hB0) (pow_le_pow_right₀ hM hj) (by positivity) (by positivity))

/-- **A quadratic remainder along a small chart.** -/
theorem C3Bound.quadratic {g : G → G'} {r K ρ : ℝ} {z : ℝ × ℝ → G} (hD : IsOpen D) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hg : ContDiffOn ℝ 3 g (ball 0 r))
    (hK : ∀ j ≤ 3, ∀ x ∈ ball 0 r, ‖iteratedFDeriv ℝ j g x‖ ≤ K) (g0 : g 0 = 0) (g1 : fderiv ℝ g 0 = 0) (hz : C3Bound D M z) (hM : 1 ≤ M) (hr : ρ * M < r) :
    C3Bound D (6 * (K * M ^ 2 * ρ ^ 2) * M ^ 3) fun p => g (ρ • z p) := by
  have r0 : 0 < r := (by positivity : 0 < ρ * M).trans hr
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0 (mem_ball_self r0))
  have cg (x) (hx : x ∈ ball (0 : G) r) : ContDiffAt ℝ 3 g x := hg.contDiffAt (isOpen_ball.mem_nhds hx)
  have sub {x : G} (hx : x ∈ ball (0 : G) r) : closedBall (0 : G) ‖x‖ ⊆ ball 0 r := closedBall_subset_ball (mem_ball_zero_iff.mp hx)
  have b1 (x) (hx : x ∈ ball (0 : G) r) : ‖fderiv ℝ g x‖ ≤ K * ‖x‖ := by
    have h := (convex_ball (0 : G) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ g) (f' := fderiv ℝ (fderiv ℝ g)) (C := K)
      (fun y hy => (((cg y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hK 2 (by norm_num) y hy) (mem_ball_self r0) hx
    rwa [g1, sub_zero, sub_zero] at h
  have b0 (x) (hx : x ∈ ball (0 : G) r) : ‖g x‖ ≤ K * ‖x‖ * ‖x‖ := by
    have h := (convex_closedBall (0 : G) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := g) (f' := fderiv ℝ g) (C := K * ‖x‖)
      (fun y hy => ((cg y (sub hx hy)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => (b1 y (sub hx hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) K0))
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    rwa [g0, sub_zero, sub_zero] at h
  have nz (p) (hp : p ∈ D) : ‖ρ • z p‖ ≤ ρ * M := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := z)]
    exact hz.bound 0 (by norm_num) p hp
  have mb (p) (hp : p ∈ D) : ρ • z p ∈ ball (0 : G) r := mem_ball_zero_iff.mpr ((nz p hp).trans_lt hr)
  refine C3Bound.dilation hD isOpen_ball hρ hg (by positivity) hz hM mb fun j hj p hp => ?_
  have n := nz p hp
  have n0 := norm_nonneg (ρ • z p)
  have M2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
  have hM0 : 0 ≤ M := by linarith
  interval_cases j
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    refine (b0 _ (mb p hp)).trans ?_
    calc K * ‖ρ • z p‖ * ‖ρ • z p‖ ≤ K * (ρ * M) * (ρ * M) := by gcongr
      _ = _ := by ring
  · rw [norm_iteratedFDeriv_one, pow_one]
    calc ρ * ‖fderiv ℝ g (ρ • z p)‖ ≤ ρ * (K * (ρ * M)) := mul_le_mul_of_nonneg_left ((b1 _ (mb p hp)).trans (by gcongr)) hρ.le
      _ = K * M * ρ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hM (by norm_num)
  · calc ρ ^ 2 * _ ≤ ρ ^ 2 * K := mul_le_mul_of_nonneg_left (hK 2 (by norm_num) _ (mb p hp)) (by positivity)
      _ = K * 1 * ρ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · calc ρ ^ 3 * _ ≤ ρ ^ 2 * K := mul_le_mul (pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)) (hK 3 le_rfl _ (mb p hp)) (norm_nonneg _) (by positivity)
      _ = K * 1 * ρ ^ 2 := by ring
      _ ≤ _ := by gcongr
end Bounds

/-- The remainder of the chart `Ξ` after its first order part. -/
def chartRemainder (Z : ExteriorAmbient) : ExteriorAmbient := sphereChart Z - (sphereChartXAxis + Z)

theorem chartRemainder_bounds : ∃ K : ℝ, ContDiffOn ℝ 3 chartRemainder (ball 0 (1 / 2)) ∧
    (∀ j ≤ 3, ∀ x ∈ ball 0 (1 / 2), ‖iteratedFDeriv ℝ j chartRemainder x‖ ≤ K) ∧ chartRemainder 0 = 0 ∧ fderiv ℝ chartRemainder 0 = 0 := by
  have c (x) (hx : x ∈ closedBall (0 : ExteriorAmbient) (1 / 2)) : ContDiffAt ℝ 3 chartRemainder x := by
    have h : ‖x‖ < 1 := (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
    exact ((sphereChart_contDiffAt_of_denom_ne x (sphereChartDenom_pos_of_norm_lt_one x h).ne').of_le le_top).sub (contDiffAt_const.add contDiffAt_id)
  have bd (j : Fin 4) : ∃ B, ∀ x ∈ closedBall (0 : ExteriorAmbient) (1 / 2), ‖iteratedFDeriv ℝ (j : ℕ) chartRemainder x‖ ≤ B :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn fun x hx =>
      ((c x hx).continuousAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.mp j.2)).continuousWithinAt
  choose B hB using bd
  refine ⟨∑ j, |B j|, fun x hx => (c x (ball_subset_closedBall hx)).contDiffWithinAt, fun j hj x hx => ?_, ?_, ?_⟩
  · exact ((hB ⟨j, by omega⟩ x (ball_subset_closedBall hx)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨j, by omega⟩ : Fin 4)))
  · simp [chartRemainder, sphereChart, sphereChartNumerator]
  · have h1 : HasFDerivAt sphereChart (ContinuousLinearMap.id ℝ ExteriorAmbient) 0 := by
      rw [← sphereChart_fderiv_zero]
      exact ((sphereChart_contDiffAt_of_denom_ne 0 (sphereChartDenom_pos_of_norm_lt_one 0 (by simp)).ne').differentiableAt (by simp)).hasFDerivAt
    have h2 := (h1.sub ((hasFDerivAt_id (𝕜 := ℝ) (0 : ExteriorAmbient)).const_add sphereChartXAxis)).fderiv
    rw [sub_self] at h2
    exact h2


/-- A graph in the vertical chart of a bridge, in the neck coordinates: the catenoid plus the vertical displacement `h`, composed with `Ξ` at a half centre. -/
def neckGraph (half : Bool) (a : ℝ) (h : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ExteriorAmbient :=
  let Z := a • cat x.1 x.2 + h x • vec 0 0 1
  if half then sphereChart Z else Z


end Steklov.Realization.Analytic.Jets
