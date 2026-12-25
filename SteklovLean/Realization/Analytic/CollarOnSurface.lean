module

public import SteklovLean.Realization.Analytic.DoublingPieces
public import SteklovLean.Realization.Analytic.HalfCollar

@[expose] public section

/-! **The collar charts parametrize the surface.** `HalfPiece` and `ChartPiece` are estimates for a chart `Z` of a collar at a half centre. `IsHalfCollarChart` says that `Z` is a chart of the
constructed surface: on the whole ring `Z y` is a point of the graph of the construction (plateau, interpolation, outer sheet) at distance at most `C τ` from `y`, and on the cut `|y| = R` it is the
point over `y` itself. One chart `Z` has all these properties and both estimates. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_c6c780f3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **`Z` is a chart of the constructed surface at the half centre `i`**, on the side `sign`. The surface is there the graph of `f` in the chart of the centre: `f` is the plateau for
`(5/4)√τ < |x| ≤ 3√τ`, the interpolation of the construction for `2√τ ≤ |x| < 4√τ`, and for `4√τ ≤ |x| < 5√τ` its graph lies in the outer sheet. -/
def IsHalfCollarChart {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (i : W)
    (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (sign C : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle i)
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (markPoint c θ y), s)
  let X := fun (f : ℝ × ℝ → ℝ) (x : ℂ) => halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))
  ∃ (f : ℝ × ℝ → ℝ) (Ψ : ℂ → ℂ),
    (∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
      interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData i) sign (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x ∈ side true, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - x‖ ≤ R / 10 ∧
      X f x = S y (doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y)))) ∧
    (∀ y ∈ side true, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → Ψ y ∈ side true ∧ ‖Ψ y - y‖ ≤ C * τ ∧ Z y = X f (Ψ y)) ∧
    ∀ x ∈ side true, ‖x‖ = R → Z x = X f x

/-- The cutoff of the collar charts. -/
def cutBump : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- `f` is a profile of the constructed surface at the boundary mark `i`, on the side `sign`: these are the first three clauses of `IsHalfCollarChart`. -/
def IsHalfProfile {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (i : W)
    (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (sign : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle i)
  (∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) (x.re, x.im) = f (x.re, x.im)) ∧
  (∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
    interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData i) sign (x.re, x.im) = f (x.re, x.im)) ∧
  (∀ x ∈ side true, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - x‖ ≤ R / 10 ∧
    halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) =
      endpoint (normalPhase c (markPoint c θ y), doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y))))

/-- **The explicit form of the collar chart at a boundary mark.** As `IsFullCollarGraph`, on the closed half plane: `H y` is the parameter on the normal geodesic `halfPhase` at `y`, `Z y` is the point of the surface on
the normal at `Φ y`, and `Φ y = y + χ(|y|/R) (Φ (R y/|y|) - R y/|y|)`, where `Φ x` for `|x| = R` is the base point of the point of the surface over `x`.
For `|y| ≥ 33R/20` the point `Z y` is the point of the outer sheet at `y`. -/
def IsHalfCollarGraph {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (i : W)
    (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (sign C : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle i)
  let N := fun (y : ℂ) (s : ℝ) => endpoint (halfPhase c θ y, s)
  let X := fun (f : ℝ × ℝ → ℝ) (x : ℂ) => halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))
  ∃ (f : ℝ × ℝ → ℝ) (Φ ξ : ℂ → ℂ) (H : ℂ → ℝ), IsHalfProfile h i B gap sign f ∧
    (∀ y ∈ side true, Z y = N (Φ y) (H (Φ y))) ∧ (∀ y : ℂ, y ≠ 0 → Φ y = y + cutBump (‖y‖ / R) • (Φ (R • dir y) - R • dir y)) ∧ (∀ y ∈ side true, Φ y ∈ side true ∧ ‖Φ y - y‖ ≤ C * τ) ∧
    (∀ x ∈ side true, ‖x‖ = R → X f x = N (Φ x) (H (Φ x))) ∧
    (∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → y + ξ y ∈ side true ∧ ‖ξ y‖ ≤ C * τ ∧ |H y| ≤ C * (τ * |Real.log τ|) ∧ X f (y + ξ y) = N y (H y)) ∧
    ∀ y ∈ side true, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z y = endpoint (normalPhase c (markPoint c θ y), doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y)))

/-- **One chart of the collar is a chart of the surface and satisfies both estimates**,
and it has the explicit form `IsHalfCollarGraph`, for every family of doublings. -/
theorem half_collar_chart_family_explicit {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α₀ K₀ r₃ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        ∃ Z : ℂ → ExteriorAmbient, IsHalfCollarGraph h i B gap sign C Z ∧ IsHalfCollarChart h i B gap sign C Z ∧ HalfPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) c θ R Z ∧
          ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) (Real.artanh c) c (Real.artanh c) θ c R (doublingOuter d τ A (sideSheet sign)) Z := by
  let b := cutBump
  have hs : ∀ r, b r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2 := fun r hr => by
    have h : r ∈ ball (1 : ℝ) (1 / 4) := by
      have := mem_support.mpr hr
      rwa [b.support_eq] at this
    rw [mem_ball, Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have h1 : b 1 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  obtain ⟨C₁, hC₁, collar⟩ := half_collar_operator_family_explicit DF (K₀ := K₀) (r₃ := r₃) b.contDiff hs h1 ha ha1 (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨2 * C₁, by positivity, ?_⟩
  filter_upwards [collar, DF.waist, waist_power DF.pos (show 0 < 1 / (8 * C₁) by positivity) 0 0, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d collar wv small hd hd1 A v₀ hA c τ R h i B gap hdata sign hsg θ
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := by positivity
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have c0 : 0 < c := by linarith
  have sm : C₁ * τ ≤ R / 20 := by
    have h := small v₀ (wv A v₀ hA)
    simp only [pow_zero, mul_one] at h
    change Real.sqrt τ ≤ _ at h
    rw [le_div_iff₀ (by positivity)] at h
    calc C₁ * τ = Real.sqrt τ * (8 * C₁) * (Real.sqrt τ / 8) := by linear_combination (-C₁) * Real.mul_self_sqrt ht.le
      _ ≤ 1 * (Real.sqrt τ / 8) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = R / 20 := by ring
  obtain ⟨Φ, f, ξ, H, ⟨H₁, e1, bΦ, bH⟩, b1, b2, b3, bξ, b4, b5, -, b7, b8, b9, -, -, b12, b13⟩ := collar A v₀ hA h i B gap hdata sign hsg
  have hE : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ 2 * C₁ * (Real.sqrt τ * |Real.log τ|) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have piece : HalfPiece (1 / 20) (2 * C₁ * (Real.sqrt τ * |Real.log τ|)) c θ R fun y => endpoint (normalPhase c (markPoint c θ (Φ y)), H (Φ y)) :=
    ⟨b12, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => (b13 α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono hE⟩
  have two (t : ℝ) (ht : 0 ≤ t) : C₁ * t ≤ 2 * C₁ * t := mul_le_mul_of_nonneg_right (by linarith) ht
  refine ⟨_, ⟨f, Φ, ξ, H₁, ⟨b1, b2, b3⟩, fun y y0 => e1 _ (b5.mapsTo y0), bΦ, fun y y0 => ⟨b5.mapsTo y0, (b8 y y0).trans (two τ ht.le)⟩, fun x x0 x1 => (b9 x x0 x1).trans (e1 _ (b5.mapsTo x0)), fun y y0 y1 y2 =>
    ⟨(bξ y y0 y1 y2).1, (bξ y y0 y1 y2).2.1.trans (two τ ht.le), (bH y y0 y1 y2).trans (two _ (by positivity)), (bξ y y0 y1 y2).2.2.trans (e1 y y0)⟩, fun y y0 y1 y2 => ?_⟩, ⟨f, fun y => Φ y + ξ (Φ y), b1, b2, b3, fun y y0 y1 y2 => ?_, fun x x0 x1 => (b9 x x0 x1).symm⟩, piece, piece.chartPiece c0 fun y y0 y1 y2 => ?_⟩
  · have e : Φ y = y := b7 y fun h => by
      have h2 : ‖y‖ ≤ 3 / 2 * R := h.2
      linarith
    change endpoint (normalPhase c (markPoint c θ (Φ y)), H (Φ y)) = _
    rw [e, b4 y y0 y1 y2]
    rfl
  · have hy := (b8 y y0).trans sm
    have l1 := norm_sub_norm_le y (Φ y)
    have l2 := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at l1
    obtain ⟨q1, q2, q3⟩ := bξ (Φ y) (b5.mapsTo y0) (by linarith only [y1, l1, hy, eR, hR]) (by linarith only [y2, l2, hy, eR, hR])
    refine ⟨q1, ?_, q3.symm⟩
    calc ‖Φ y + ξ (Φ y) - y‖ = ‖(Φ y - y) + ξ (Φ y)‖ := by congr 1; ring
      _ ≤ C₁ * τ + C₁ * τ := (norm_add_le _ _).trans (add_le_add (b8 y y0) q2)
      _ = 2 * C₁ * τ := by ring
  · have e : Φ y = y := b7 y fun h => by
      have h2 : ‖y‖ ≤ 3 / 2 * R := h.2
      linarith
    have hy : Real.artanh c ≤ (markPoint c θ y).1 := le_add_of_nonneg_right (div_nonneg y0 c0.le)
    rw [doublingOuter_eq A _ hy]
    change endpoint (normalPhase c (markPoint c θ (Φ y)), H (Φ y)) = _
    rw [e, b4 y y0 y1 y2]
    rfl

/-- **One chart of the collar is a chart of the surface and satisfies both estimates**, for every family of doublings. -/
theorem half_collar_chart_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α₀ K₀ r₃ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        ∃ Z : ℂ → ExteriorAmbient, IsHalfCollarChart h i B gap sign C Z ∧ HalfPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) c θ R Z ∧
          ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) (Real.artanh c) c (Real.artanh c) θ c R (doublingOuter d τ A (sideSheet sign)) Z := by
  obtain ⟨C, hC, h⟩ := half_collar_chart_family_explicit DF (K₀ := K₀) (r₃ := r₃) ha ha1
  refine ⟨C, hC, h.mono fun d h A v₀ hA => ?_⟩
  intro c τ R g i B gap data sign hsg θ
  obtain ⟨Z, -, h⟩ := h A v₀ hA g i B gap data sign hsg
  exact ⟨Z, h⟩


end Steklov.Realization.Analytic
