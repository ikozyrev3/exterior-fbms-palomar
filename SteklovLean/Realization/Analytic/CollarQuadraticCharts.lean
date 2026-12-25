module

public import SteklovLean.Realization.Analytic.CollarQuadratic
public import SteklovLean.Realization.Analytic.FullCollarOnSurface
public import SteklovLean.Realization.Nonlinear.DoublingPiecesNonlinear
public import SteklovLean.Realization.Nonlinear.StackingSheetNonlinear

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear, charts of the collars of the doubling in explicit form with both estimates.** The charts of `half_collar_chart_family_explicit` and `full_collar_chart_explicit` (explicit form, linear estimate) and those of
`half_collar_chart_quadratic_family` and `full_collar_chart_quadratic` (linear and quadratic estimate) are given by separate existence statements. Here one chart has all the properties, so the surface with explicit cuts that is followed
in the force also carries the remainder of lem:nonlinear. The pieces are estimated for every exponent in `[0, 1]`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Nonlinear
open Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option autoImplicit false
local instance localInstance_940b2bfa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **One chart of the collar of a half centre is a chart of the surface and satisfies the linear and the quadratic estimate**, and it has the explicit form `IsHalfCollarGraph`. -/
theorem half_collar_chart_quadratic_explicit {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α₀ K₀ r₃ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) :
    ∃ C ρ₀ K : ℝ, 0 < C ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        ∃ Z : ℂ → ExteriorAmbient, IsHalfCollarGraph h i B gap sign C Z ∧ IsHalfCollarChart h i B gap sign C Z ∧ HalfPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) c θ R Z ∧
          ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) (Real.artanh c) c (Real.artanh c) θ c R (doublingOuter d τ A (sideSheet sign)) Z ∧ ChartPieceQuadratic flow ρ₀ K (1 / 20) (Real.artanh c) c (Real.artanh c) c R Z ∧ EdgeSmooth R Z := by
  let b := cutBump
  have hs : ∀ r, b r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2 := fun r hr => by
    have h : r ∈ ball (1 : ℝ) (1 / 4) := by
      have := mem_support.mpr hr
      rwa [b.support_eq] at this
    rw [mem_ball, Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have h1 : b 1 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  obtain ⟨C₁, ρ₀, K, hC₁, hρ₀, hK, collar⟩ := half_collar_operator_family_both fl hflow hη hV DF (K₀ := K₀) (r₃ := r₃) b.contDiff hs h1 ha ha1 (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨2 * C₁, ρ₀, K, by positivity, hρ₀, hK, ?_⟩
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
  obtain ⟨Φ, f, ξ, H, ⟨H₁, e1, bΦ, bH⟩, b1, b2, b3, bξ, b4, b5, -, b7, b8, b9, -, -, b12, b13'⟩ := collar A v₀ hA h i B gap hdata sign hsg
  have b13 := fun α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => (b13' α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).1
  have nn (x : ℝ) (h : Real.artanh c ≤ Real.artanh c + x / c) : 0 ≤ x := by
    have := mul_nonneg (show 0 ≤ x / c by linarith) c0.le
    rwa [div_mul_cancel₀ _ c0.ne'] at this
  have pp (x : ℝ) (h : Real.artanh c < Real.artanh c + x / c) : 0 < x := by
    have := mul_pos (show 0 < x / c by linarith) c0
    rwa [div_mul_cancel₀ _ c0.ne'] at this
  have ext : ∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 1 ≤ ‖endpoint (normalPhase c (markPoint c θ y), H y)‖ := fun y y0 y1 y2 => by
    obtain ⟨q1, -, q3⟩ := bξ y y0 y1 y2
    have q3' : halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f ((y + ξ y).re, (y + ξ y).im))) = endpoint (normalPhase c (markPoint c θ y), H y) := q3
    rw [← q3', LinearIsometryEquiv.norm_map]
    exact sphereChart_exterior (by rw [vertical_first]; exact q1)
  have hE : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ 2 * C₁ * (Real.sqrt τ * |Real.log τ|) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have piece : HalfPiece (1 / 20) (2 * C₁ * (Real.sqrt τ * |Real.log τ|)) c θ R fun y => endpoint (normalPhase c (markPoint c θ (Φ y)), H (Φ y)) :=
    ⟨fun y h0 h1 h2 => (b12 y h0 h1 h2).1, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => (b13 α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono hE⟩
  have two (t : ℝ) (ht : 0 ≤ t) : C₁ * t ≤ 2 * C₁ * t := mul_le_mul_of_nonneg_right (by linarith) ht
  refine ⟨_, ⟨f, Φ, ξ, H₁, ⟨b1, b2, b3⟩, fun y y0 => e1 _ (b5.mapsTo y0), bΦ, fun y y0 => ⟨b5.mapsTo y0, (b8 y y0).trans (two τ ht.le)⟩, fun x x0 x1 => (b9 x x0 x1).trans (e1 _ (b5.mapsTo x0)), fun y y0 y1 y2 =>
    ⟨(bξ y y0 y1 y2).1, (bξ y y0 y1 y2).2.1.trans (two τ ht.le), (bH y y0 y1 y2).trans (two _ (by positivity)), (bξ y y0 y1 y2).2.2.trans (e1 y y0)⟩, fun y y0 y1 y2 => ?_⟩, ⟨f, fun y => Φ y + ξ (Φ y), b1, b2, b3, fun y y0 y1 y2 => ?_, fun x x0 x1 => (b9 x x0 x1).symm⟩, piece, piece.chartPiece c0 fun y y0 y1 y2 => ?_,
    fun α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => (b13' α s z₀ D h1 h2 h3 h4 (nn _ h5) h6 h7 h8 (fun v hv => pp _ (h9 v hv)) h10).2 ext, fun y h0 h1 h2 => (b12 y h0 h1 h2).2⟩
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

/-- **One chart of the collar of a full centre is a chart of the surface and satisfies the linear and the quadratic estimate**, and it has the explicit form `IsFullCollarGraph`. -/
theorem full_collar_chart_quadratic_explicit {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) :
    ∃ C ρ₀ K : ℝ, 0 < C ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∃ (hc : 0 < c) (hc1 : c < 1), ∀ (h : fullGraphs A τ d) (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let p := (A.fullPole i).val
        let l := annulusRadius c p.1
        let θ := Real.Angle.toReal p.2
        12 ≤ l ∧ ∃ Z : ℂ → ExteriorAmbient, IsFullCollarGraph hc hc1 h i B gap sign C Z ∧ IsFullCollarChart hc hc1 h i B gap sign C Z ∧ FullPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) c p.1 θ l R Z ∧
          ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c p.1 θ l R (doublingOuter d τ A (sideSheet sign)) Z ∧ ChartPieceQuadratic flow ρ₀ K (1 / 20) (Real.artanh c) c p.1 l R Z := by
  let b₀ := cutBump
  have hs : ∀ r, b₀ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2 := fun r hr => by
    have h : r ∈ ball (1 : ℝ) (1 / 4) := by
      have := mem_support.mpr hr
      rwa [b₀.support_eq] at this
    rw [mem_ball, Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have h1 : b₀ 1 = 1 := b₀.one_of_mem_closedBall (mem_closedBall_self b₀.rIn_pos.le)
  obtain ⟨C₁, ρ₀, K, hC₁, hρ₀, hK, collar⟩ := full_collar_operator_both fl hflow hη hV γ b (K₀ := K₀) b₀.contDiff hs h1 ha ha1 (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨2 * C₁, ρ₀, K, by positivity, hρ₀, hK, ?_⟩
  filter_upwards [collar, win, matched_centres γ b, full_centres_far 1, centres_radius_large, waist_eventually gp (root_log_small (show (0 : ℝ) < 1 by norm_num)),
    waist_power gp (show 0 < 1 / (8 * C₁) by positivity) 0 0, self_mem_nhdsWithin] with d collar win cen far big small sm8 hd F hF z hz c A τ R
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := by positivity
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  obtain ⟨hv, _, _, _, hp, _⟩ := win F hF z hz
  obtain ⟨sm1, _, -⟩ := small _ hv
  change Real.sqrt τ ≤ 1 at sm1
  have sm : C₁ * τ ≤ R / 20 := by
    have h := sm8 _ hv
    simp only [pow_zero, mul_one] at h
    change Real.sqrt τ ≤ _ at h
    rw [le_div_iff₀ (by positivity)] at h
    calc C₁ * τ = Real.sqrt τ * (8 * C₁) * (Real.sqrt τ / 8) := by linear_combination (-C₁) * Real.mul_self_sqrt ht.le
      _ ≤ 1 * (Real.sqrt τ / 8) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = R / 20 := by ring
  obtain ⟨hc, hc1, col⟩ := collar F hF z hz
  refine ⟨hc, hc1, fun h i B gap hdata sign hsg => ?_⟩
  intro p l θ
  have h12 : 12 ≤ l := far _ (cen F hF z hz i)
  have l0 : 0 < l := by linarith
  obtain ⟨Φ, f, ξ, H, b1, b2, b3, bξ, b4, bΦ, bH, -, b7, b8, b9, b10'⟩ := col h i B gap hdata sign hsg
  have b10 := fun α s z₀ D h1 h2 h3 h4 h6 h7 h8 h10 => (b10' α s z₀ D h1 h2 h3 h4 h6 h7 h8 h10).1
  have hE : C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) ≤ 2 * C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have piece : FullPiece (1 / 20) (2 * C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) c p.1 θ l R fun y => endpoint (normalPhase c (centreMark p.1 θ l (Φ y)), H (Φ y)) :=
    fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 => (b10 α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8).mono hE
  have two (t : ℝ) (ht : 0 ≤ t) : C₁ * t ≤ 2 * C₁ * t := mul_le_mul_of_nonneg_right (by linarith) ht
  refine ⟨h12, _, ⟨f, Φ, ξ, H, ⟨b1, b2, b3⟩, fun _ => rfl, bΦ, fun y => (b8 y).trans (two τ ht.le), b9, fun y y1 y2 =>
    ⟨(bξ y y1 y2).1.trans (two τ ht.le), (bH y y1 y2).trans (two _ (by positivity)), (bξ y y1 y2).2⟩, fun y y1 y2 => ?_⟩, ⟨f, fun y => Φ y + ξ (Φ y), b1, b2, b3, fun y y1 y2 => ?_, fun x x1 => (b9 x x1).symm⟩, piece, piece.chartPiece fun y y1 y2 => ?_,
    fun α s z₀ D h1 h2 h3 h4 _ h6 h7 h8 _ h10 => (b10' α s z₀ D h1 h2 h3 h4 h6 h7 h8 h10).2 fun lt => absurd lt (not_lt.mpr (big _ ?_))⟩
  · have e : Φ y = y := b7 y fun h => by
      have h2 : ‖y‖ ≤ 3 / 2 * R := h.2
      linarith
    change endpoint (normalPhase c (centreMark p.1 θ l (Φ y)), H (Φ y)) = _
    rw [e, b4 y y1 y2]
    rfl
  · have hy := (b8 y).trans sm
    have l1 := norm_sub_norm_le y (Φ y)
    have l2 := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at l1
    obtain ⟨q2, q3⟩ := bξ (Φ y) (by linarith only [y1, l1, hy, eR, hR]) (by linarith only [y2, l2, hy, eR, hR])
    refine ⟨?_, q3.symm⟩
    calc ‖Φ y + ξ (Φ y) - y‖ = ‖(Φ y - y) + ξ (Φ y)‖ := by congr 1; ring
      _ ≤ C₁ * τ + C₁ * τ := (norm_add_le _ _).trans (add_le_add (b8 y) q2)
      _ = 2 * C₁ * τ := by ring
  · have e : Φ y = y := b7 y fun h => by
      have h2 : ‖y‖ ≤ 3 / 2 * R := h.2
      linarith
    have hy : Real.artanh c ≤ (centreMark p.1 θ l y).1 := by
      change Real.artanh c ≤ (p.1 : ℝ) + y.re / l
      have : |y.re / l| ≤ 1 := by rw [abs_div, abs_of_pos l0, div_le_one l0]; linarith [Complex.abs_re_le_norm y]
      linarith [hp i, (abs_le.mp this).1]
    rw [doublingOuter_eq A _ hy]
    change endpoint (normalPhase c (centreMark p.1 θ l (Φ y)), H (Φ y)) = _
    rw [e, b4 y y1 y2]
    rfl
  · have h := h10 0 (mem_ball_self one_pos)
    rw [map_zero, smul_zero, add_zero] at h
    have q : |z₀.re / l| ≤ 1 := by
      rw [abs_div, abs_of_pos l0, div_le_one l0]
      linarith [Complex.abs_re_le_norm z₀, h.2]
    have q2 : |p.1 - realizationCriticalHeight d| ≤ 1 := cen F hF z hz i
    rw [abs_le] at q q2 ⊢
    constructor <;> linarith [q.1, q.2, q2.1, q2.2]


end Steklov.Realization.Nonlinear
