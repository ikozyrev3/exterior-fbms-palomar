module

public import SteklovLean.Realization.Analytic.OuterGraph
public import SteklovLean.Realization.Analytic.RecentredCut

@[expose] public section

/-! **The collar map of a half centre is `C²` up to the edge.** `tube_surface_conormal` gives one derivative at the edge; here the same factorization through the chart of the sphere gives two. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic.Collar
open Set Filter Metric Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale
open Jets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem two_top : (2 : WithTop ℕ∞) ≤ ∞ := by
  have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact this

/-- The collar map `Z` is `C²` within the half plane at the points of the edge of the ring `3R/4 < |y| < 7R/4`. -/
def EdgeSmooth (R : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  ∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → ContDiffWithinAt ℝ 2 Z (side true) y

/-- A graph in the tube over the half plane is `C²` within the half plane at the points of the edge. -/
theorem tube_surface_regular {c : ℝ} {θ : Real.Angle} {r : ℝ} {M : ℕ → ℝ} (hT : TubeBounds true (halfTube c θ.toReal) r M) {h : ℂ → ℝ} {x : ℂ} (x0 : x.re = 0) (hh : ContDiffWithinAt ℝ 2 h (side true) x)
    (ev : ∀ᶠ y in 𝓝[side true] x, (y, h y) ∈ tube true r ∧ (halfTube c θ.toReal (y, h y)).1 ≠ 0) :
    ContDiffWithinAt ℝ 2 (fun y => endpoint (halfPhase c θ.toReal y, h y)) (side true) x := by
  let T := halfTube c θ.toReal
  have hx : x ∈ side true := x0.ge
  have hy := (ev.self_of_nhdsWithin hx).1
  have place (y : ℂ) (ne : (T (y, h y)).1 ≠ 0) : endpoint (halfPhase c θ.toReal y, h y) = halfFrame c θ (sphereChart (chartVec (T (y, h y)))) := by
    have := halfTube_space (c := c) (θ := θ) (f := fun _ => (T (y, h y)).2) (w := (T (y, h y)).1) ne rfl
    rw [← this]
    congr 2
  let S := side true ∩ {y | (y, h y) ∈ tube true r}
  have hS : S ∈ 𝓝[side true] x := inter_mem self_mem_nhdsWithin (ev.mono fun _ h => h.1)
  have g1 : ContDiffWithinAt ℝ 2 (fun y => T (y, h y)) (side true) x :=
    (ContDiffWithinAt.comp x (g := T) (f := fun y => (y, h y)) ((hT.smooth _ hy).of_le two_top) ((contDiffWithinAt_id.prodMk hh).mono inter_subset_left) fun y hy => hy.2).mono_of_mem_nhdsWithin hS
  let Z := chartVec (T (x, h x))
  have Z0 : Z.ofLp 0 = 0 := by
    have e := hT.edge rfl _ hy x0
    have e' : (chartSplit Z).1.re = Z.ofLp 0 := rfl
    rw [← e', chartSplit_vec]; exact e
  have den : 0 < sphereChartDenom Z := by unfold sphereChartDenom; rw [Z0]; positivity
  have g2 : ContDiffAt ℝ 2 sphereChart Z := (sphereChart_contDiffAt_of_denom_ne Z den.ne').of_le le_top
  have g3 : ContDiffWithinAt ℝ 2 (fun y => chartVec (T (y, h y))) (side true) x := chartVec.contDiff.contDiffAt.comp_contDiffWithinAt x g1
  have g3' : ContDiffWithinAt ℝ 2 (fun y => sphereChart (chartVec (T (y, h y)))) (side true) x := ContDiffAt.comp_contDiffWithinAt (g := sphereChart) x g2 g3
  have g4 : ContDiffWithinAt ℝ 2 (fun y => halfFrame c θ (sphereChart (chartVec (T (y, h y))))) (side true) x :=
    ContDiffAt.comp_contDiffWithinAt (g := halfFrame c θ) x (halfFrame c θ).toContinuousLinearEquiv.contDiff.contDiffAt g3'
  exact g4.congr_of_eventuallyEq (ev.mono fun y hy => place y hy.2) (place x (ev.self_of_nhdsWithin hx).2)

/-- **The collar map at the edge.** `Φ` is the change of coordinates at the scale `R` and `H` the height over the tube. -/
theorem collar_edge_regular {c : ℝ} {θ : Real.Angle} {r R : ℝ} {M : ℕ → ℝ} (hT : TubeBounds true (halfTube c θ.toReal) r M) (hR : 0 < R) {Φ : ℂ → ℂ} {H : ℂ → ℝ} (mp : MapsTo Φ (side true) (side true))
    (hΦ : ContDiffOn ℝ 4 (fun w => R⁻¹ • Φ (R • w) - w) (side true)) (hH : ContDiffOn ℝ 4 H (midRing true)) {y : ℂ} (hy : y ∈ side true) (y0 : (Φ y).re = 0) (pm : R⁻¹ • Φ y ∈ midRing true)
    (ev : ∀ᶠ x in 𝓝[side true] (Φ y), (x, H (R⁻¹ • x)) ∈ tube true r ∧ (halfTube c θ.toReal (x, H (R⁻¹ • x))).1 ≠ 0) :
    ContDiffWithinAt ℝ 2 (fun y => endpoint (halfPhase c θ.toReal (Φ y), H (R⁻¹ • Φ y))) (side true) y := by
  have scale (x : ℂ) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have down {x : ℂ} (hx : x ∈ side true) : R⁻¹ • x ∈ side true := by
    change 0 ≤ (R⁻¹ • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hx
  have lin (x : ℂ) : ContDiffWithinAt ℝ 2 (fun z : ℂ => R⁻¹ • z) (side true) x := (contDiff_const_smul R⁻¹).contDiffWithinAt
  have ring : midRing true ∈ 𝓝[side true] (R⁻¹ • Φ y) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds pm.2)] with x x0 x1
    exact ⟨x0, x1⟩
  have cH : ContDiffWithinAt ℝ 2 (fun x => H (R⁻¹ • x)) (side true) (Φ y) :=
    ContDiffWithinAt.comp (Φ y) (g := H) (f := fun z : ℂ => R⁻¹ • z) (((hH _ pm).of_le (by norm_num)).mono_of_mem_nhdsWithin ring) (lin _) fun z hz => down hz
  have c1 : ContDiffWithinAt ℝ 2 (fun z => R • ((R⁻¹ • Φ (R • (R⁻¹ • z)) - R⁻¹ • z) + R⁻¹ • z)) (side true) y :=
    ((ContDiffWithinAt.comp y (g := fun w => R⁻¹ • Φ (R • w) - w) (f := fun z : ℂ => R⁻¹ • z) ((hΦ _ (down hy)).of_le (by norm_num)) (lin _) fun z hz => down hz).add (lin _)).const_smul R
  have c2 : ContDiffWithinAt ℝ 2 Φ (side true) y := by
    have e (z : ℂ) : Φ z = R • ((R⁻¹ • Φ (R • (R⁻¹ • z)) - R⁻¹ • z) + R⁻¹ • z) := by rw [sub_add_cancel, scale, scale]
    exact c1.congr (fun z _ => e z) (e y)
  exact ContDiffWithinAt.comp y (f := Φ) (tube_surface_regular hT y0 cH ev) c2 mp


end Steklov.Realization.Analytic.Collar
