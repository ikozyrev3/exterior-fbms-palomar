module

public import SteklovLean.Realization.Analytic.CollarOnSurface
public import SteklovLean.Realization.Nonlinear.BrokenRemainder
public import SteklovLean.Realization.Nonlinear.DoublingCollar
public import SteklovLean.Realization.Nonlinear.DoublingSheetNonlinear
public import SteklovLean.Realization.Nonlinear.StackingSheetNonlinear

@[expose] public section

/-! **lem:nonlinear, charts of the collars of the doubling with both estimates**, and the remainder of a sheet on the ball of radius `ρ₀ τ`. The proofs of the first two theorems follow `half_collar_chart_family` and `full_collar_chart`. -/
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
local instance localInstance_b67de470_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **One chart of the collar of a half centre is a chart of the surface and satisfies the linear and the quadratic estimate.** -/
theorem half_collar_chart_quadratic_family {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α₀ K₀ r₃ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) :
    ∃ C ρ₀ K : ℝ, 0 < C ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        ∃ Z : ℂ → ExteriorAmbient, IsHalfCollarChart h i B gap sign C Z ∧ HalfPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) c θ R Z ∧
          ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) (Real.artanh c) c (Real.artanh c) θ c R (doublingOuter d τ A (sideSheet sign)) Z ∧ ChartPieceQuadratic flow ρ₀ K (1 / 20) (Real.artanh c) c (Real.artanh c) c R Z ∧ EdgeSmooth R Z ∧ IsCanonicalCollar h i B gap sign Z := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hs : ∀ r, b r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2 := fun r hr => by
    have h : r ∈ ball (1 : ℝ) (1 / 4) := by
      have := mem_support.mpr hr
      rwa [b.support_eq] at this
    rw [mem_ball, Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have h1 : b 1 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  obtain ⟨C₁, ρ₀, K, hC₁, hρ₀, hK, collar⟩ := half_collar_operator_family_four fl hflow hη hV DF (K₀ := K₀) (r₃ := r₃) b.contDiff hs h1 ha ha1 (show (0 : ℝ) < 1 / 20 by norm_num)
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
  obtain ⟨Φ, f, ξ, H, ⟨H₀, canon⟩, b1, b2, b3, bξ, b4, b5, -, b7, b8, b9, -, -, b12, b13'⟩ := collar A v₀ hA h i B gap hdata sign hsg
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
  refine ⟨_, ⟨f, fun y => Φ y + ξ (Φ y), b1, b2, b3, fun y y0 y1 y2 => ?_, fun x x0 x1 => (b9 x x0 x1).symm⟩, piece, piece.chartPiece c0 fun y y0 y1 y2 => ?_,
    fun α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => (b13' α s z₀ D h1 h2 h3 h4 (nn _ h5) h6 h7 h8 (fun v hv => pp _ (h9 v hv)) h10).2 ext, fun y h0 h1 h2 => (b12 y h0 h1 h2).2, Φ, ξ, f, H₀, canon⟩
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


/-- **The remainder on a sheet of a doubling on the ball of radius `ρ₀ τ`**, with the constant `B / τ`: the powers of `1/d` are absorbed by `√τ`. -/
theorem doubling_remainder_tau_family {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) ≤ 1) {δ ρ₁ K₁ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hρ₁ : 0 < ρ₁) (hK₁ : 0 ≤ K₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ B ρ₀ : ℝ, 0 ≤ B ∧ 0 < ρ₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (i : Fin 2) (O : SheetOperatorData) (e : Fin O.T.γ ⊕ Fin O.T.β ≃ U ⊕ W) {K r1 Kκ : ℝ}, O.α = α → O.δ = δ → O.c0 = c0 → O.T.d = d → O.R = R → O.Admissible C Λ0 K r1 Kκ →
        r1⁻¹ ≤ K1 * d⁻¹ ^ N0 → K ≤ K1 * d⁻¹ ^ N0 → DoublingMarks A e (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) →
        let l := fun j => annulusRadius c (sheetTau O.T.tF j)
        ∀ (ε : ℝ) (Z : Fin O.T.γ ⊕ Fin O.T.β → ℂ → ExteriorAmbient),
          (∀ j, ChartPiece (1 / 20) ε (Real.artanh c) c (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) (l j) R (doublingOuter d τ A i) (Z j)) →
          (∀ j, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) (Real.artanh c) c (sheetTau O.T.tF j) (l j) R (Z j)) →
          ∃ Q : O.Space → O.src.Space, Q 0 = 0 ∧
            (∀ w, ‖w‖ ≤ ρ₀ * τ → ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun (Q w) (sheetJetPoint (filledDoublingA O.T.d) p) =
              O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * Nonlinear.chartRemainder flow (gluedChart R (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) l (doublingOuter d τ A i) Z) 1 (O.toFun w) p) ∧
            QuadraticMap (ρ₀ * τ) (B / τ) Q := by
  obtain ⟨B, ρ₀, N, hB, hρ₀, main⟩ := doubling_remainder_map_family fl hflow hη hV DF hα hα1 N0 hδ0 hδ hρ₁ hK₁ hC hΛ0 hc0 hK1
  refine ⟨B, ρ₀, hB, hρ₀, ?_⟩
  filter_upwards [main, DF.waist, waist_power DF.pos one_pos 0 10, waist_power DF.pos one_pos 0 (N + 10), self_mem_nhdsWithin] with d main wv s1 s2 hd A v₀ hA c τ R i O e K r1 Kκ e1 e2 e3 e4 e5 h hr hK marks l ε Z hZ hQ
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have s1 : Real.sqrt τ * d⁻¹ ^ 10 ≤ 1 := by simpa only [pow_zero, one_mul] using s1 v₀ (wv A v₀ hA)
  have s2 : Real.sqrt τ * d⁻¹ ^ (N + 10) ≤ 1 := by simpa only [pow_zero, one_mul] using s2 v₀ (wv A v₀ hA)
  have c1 : d⁻¹ ^ 10 * d ^ 10 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
  have t1 : τ ≤ Real.sqrt τ * d ^ 10 := by
    calc τ = Real.sqrt τ * (Real.sqrt τ * (d⁻¹ ^ 10 * d ^ 10)) := by rw [c1, mul_one, sq]
      _ = Real.sqrt τ * d ^ 10 * (Real.sqrt τ * d⁻¹ ^ 10) := by ring
      _ ≤ Real.sqrt τ * d ^ 10 * 1 := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = _ := mul_one _
  have t2 : B * d⁻¹ ^ N / (Real.sqrt τ * d ^ 10) ≤ B / τ := by
    rw [div_le_div_iff₀ (by positivity) ht]
    calc B * d⁻¹ ^ N * τ = B * (Real.sqrt τ * d ^ 10) * (Real.sqrt τ * (d⁻¹ ^ N * d⁻¹ ^ 10)) := by linear_combination (-B * d⁻¹ ^ N) * sq - (B * d⁻¹ ^ N * (Real.sqrt τ * Real.sqrt τ)) * c1
      _ = B * (Real.sqrt τ * d ^ 10) * (Real.sqrt τ * d⁻¹ ^ (N + 10)) := by rw [← pow_add]
      _ ≤ B * (Real.sqrt τ * d ^ 10) * 1 := mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = _ := mul_one _
  obtain ⟨Q, q0, q1, q2⟩ := main A v₀ hA i O e (X := d⁻¹) e1 e2 e3 e4 e5 h (by rw [abs_of_pos hd, one_div]) hr hK marks ε Z hZ hQ
  have rr : ρ₀ * τ ≤ ρ₀ * (Real.sqrt τ * d ^ 10) := mul_le_mul_of_nonneg_left t1 hρ₀.le
  exact ⟨Q, q0, fun w hw => q1 w (hw.trans rr), QuadraticMap.weaken q2 rr t2⟩


end Steklov.Realization.Nonlinear
