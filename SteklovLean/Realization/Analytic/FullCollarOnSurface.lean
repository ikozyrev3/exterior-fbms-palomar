module

public import SteklovLean.Realization.Analytic.CollarOnSurface
public import SteklovLean.Realization.Analytic.NeckPiece

@[expose] public section

/-! **The collar charts at the full centres parametrize the surface, and the full necks meet the sheets at the cuts.** The counterparts of `half_collar_chart_family` and `doublingHalfNeck_cut` for the
full bridges of the doubling with `γ, b ≥ 1`, uniformly for `|F| ≤ d²`. -/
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
local instance localInstance_244b9b92_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- **`Z` is a chart of the constructed surface at the full centre `i`**, on the side `sign`. As `IsHalfCollarChart`: the surface is there the graph of `f` in the chart of the centre, and `Z y` is the
point of the graph over `Ψ y`, `|Ψ y - y| ≤ C τ`, on the whole ring; on the cut `|y| = R` it is the point over `y`. -/
def IsFullCollarChart {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : fullGraphs A τ d) (i : U) (B gap : ℝ × ℝ → ℝ) (sign C : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let p := (A.fullPole i).val
  let mark := centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1)
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (mark y), s)
  let X := fun (f : ℝ × ℝ → ℝ) (x : ℂ) => fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f (x.re, x.im))
  ∃ (f : ℝ × ℝ → ℝ) (Ψ : ℂ → ℂ),
    (∀ x : ℂ, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign B gap (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x : ℂ, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k b' c' : ℝ),
      fullInterpolant χ a k b' c' (Real.sqrt τ) (curry B) gap (h.outer hc hc1 i) sign (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x : ℂ, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y : ℂ, ‖y - x‖ ≤ R / 10 ∧
      X f x = S y (doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (mark y)))) ∧
    (∀ y : ℂ, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → ‖Ψ y - y‖ ≤ C * τ ∧ Z y = X f (Ψ y)) ∧
    ∀ x : ℂ, ‖x‖ = R → Z x = X f x

/-- `f` is a profile of the constructed surface at the full centre `i`, on the side `sign`: for `5/4√τ < |x| ≤ 3√τ` it is the plateau, for `2√τ ≤ |x| < 4√τ` the interpolation of the construction, and for `4√τ ≤ |x| < 5√τ` its graph lies in
the outer sheet. These are the clauses of `IsFullCollarChart`. -/
def IsFullProfile {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : fullGraphs A τ d) (i : U) (B gap : ℝ × ℝ → ℝ) (sign : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let p := (A.fullPole i).val
  let mark := centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1)
  (∀ x : ℂ, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign B gap (x.re, x.im) = f (x.re, x.im)) ∧
  (∀ x : ℂ, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k b' c' : ℝ),
    fullInterpolant χ a k b' c' (Real.sqrt τ) (curry B) gap (h.outer hc hc1 i) sign (x.re, x.im) = f (x.re, x.im)) ∧
  (∀ x : ℂ, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y : ℂ, ‖y - x‖ ≤ R / 10 ∧
    fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f (x.re, x.im)) = endpoint (normalPhase c (mark y), doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (mark y))))

/-- **The explicit form of the collar chart at a full centre.** In the ring the surface with the profile `f` is the normal graph of `H` over the catenoid, `Z y` is the point of this normal graph over `Φ y`, and
`Φ y = y + χ(|y|/R) (Φ (R y/|y|) - R y/|y|)`, where `Φ x` for `|x| = R` is the base point of the point of the surface over `x`. For `|y| ≥ 33R/20` the point
`Z y` is the point of the outer sheet at `y`. -/
def IsFullCollarGraph {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : fullGraphs A τ d) (i : U) (B gap : ℝ × ℝ → ℝ) (sign C : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let p := (A.fullPole i).val
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y), s)
  let X := fun (f : ℝ × ℝ → ℝ) (x : ℂ) => fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f (x.re, x.im))
  ∃ (f : ℝ × ℝ → ℝ) (Φ ξ : ℂ → ℂ) (H : ℂ → ℝ), IsFullProfile hc hc1 h i B gap sign f ∧
    (∀ y, Z y = S (Φ y) (H (Φ y))) ∧ (∀ y : ℂ, y ≠ 0 → Φ y = y + cutBump (‖y‖ / R) • (Φ (R • dir y) - R • dir y)) ∧ (∀ y, ‖Φ y - y‖ ≤ C * τ) ∧
    (∀ x : ℂ, ‖x‖ = R → X f x = S (Φ x) (H (Φ x))) ∧
    (∀ y : ℂ, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ‖ξ y‖ ≤ C * τ ∧ |H y| ≤ C * (τ * |Real.log τ|) ∧ X f (y + ξ y) = S y (H y)) ∧
    ∀ y : ℂ, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z y = S y (doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y)))

/-- **One chart of the collar of a full centre is a chart of the surface and satisfies both estimates**, and it has the explicit form `IsFullCollarGraph`. -/
theorem full_collar_chart_explicit (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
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
          ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c p.1 θ l R (doublingOuter d τ A (sideSheet sign)) Z := by
  let b₀ := cutBump
  have hs : ∀ r, b₀ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2 := fun r hr => by
    have h : r ∈ ball (1 : ℝ) (1 / 4) := by
      have := mem_support.mpr hr
      rwa [b₀.support_eq] at this
    rw [mem_ball, Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have h1 : b₀ 1 = 1 := b₀.one_of_mem_closedBall (mem_closedBall_self b₀.rIn_pos.le)
  obtain ⟨C₁, hC₁, collar⟩ := full_collar_operator_explicit γ b (K₀ := K₀) b₀.contDiff hs h1 ha ha1 (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨2 * C₁, by positivity, ?_⟩
  filter_upwards [collar, win, matched_centres γ b, full_centres_far 1, waist_eventually gp (root_log_small (show (0 : ℝ) < 1 by norm_num)),
    waist_power gp (show 0 < 1 / (8 * C₁) by positivity) 0 0, self_mem_nhdsWithin] with d collar win cen far small sm8 hd F hF z hz c A τ R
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
  obtain ⟨Φ, f, ξ, H, b1, b2, b3, bξ, b4, bΦ, bH, -, b7, b8, b9, b10⟩ := col h i B gap hdata sign hsg
  have hE : C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) ≤ 2 * C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have piece : FullPiece (1 / 20) (2 * C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) c p.1 θ l R fun y => endpoint (normalPhase c (centreMark p.1 θ l (Φ y)), H (Φ y)) :=
    fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 => (b10 α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8).mono hE
  have two (t : ℝ) (ht : 0 ≤ t) : C₁ * t ≤ 2 * C₁ * t := mul_le_mul_of_nonneg_right (by linarith) ht
  refine ⟨h12, _, ⟨f, Φ, ξ, H, ⟨b1, b2, b3⟩, fun _ => rfl, bΦ, fun y => (b8 y).trans (two τ ht.le), b9, fun y y1 y2 =>
    ⟨(bξ y y1 y2).1.trans (two τ ht.le), (bH y y1 y2).trans (two _ (by positivity)), (bξ y y1 y2).2⟩, fun y y1 y2 => ?_⟩, ⟨f, fun y => Φ y + ξ (Φ y), b1, b2, b3, fun y y1 y2 => ?_, fun x x1 => (b9 x x1).symm⟩, piece, piece.chartPiece fun y y1 y2 => ?_⟩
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

/-- **One chart of the collar of a full centre is a chart of the surface and satisfies both estimates.** -/
theorem full_collar_chart (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∃ (hc : 0 < c) (hc1 : c < 1), ∀ (h : fullGraphs A τ d) (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let p := (A.fullPole i).val
        let l := annulusRadius c p.1
        let θ := Real.Angle.toReal p.2
        12 ≤ l ∧ ∃ Z : ℂ → ExteriorAmbient, IsFullCollarChart hc hc1 h i B gap sign C Z ∧ FullPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) c p.1 θ l R Z ∧
          ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c p.1 θ l R (doublingOuter d τ A (sideSheet sign)) Z := by
  obtain ⟨C, hC, h⟩ := full_collar_chart_explicit γ b (K₀ := K₀) ha ha1
  refine ⟨C, hC, h.mono fun d h F hF z hz => ?_⟩
  obtain ⟨hc, hc1, h⟩ := h F hF z hz
  refine ⟨hc, hc1, fun g i B gap data sign hsg => ?_⟩
  obtain ⟨h12, Z, -, h⟩ := h g i B gap data sign hsg
  exact ⟨h12, Z, h⟩

/-- The full neck of the doubling at the full centre `i`, in the coordinates `(σ, φ)`, `|σ| ≤ S`, of the chart of that centre. -/
def doublingFullNeck {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : fullGraphs A τ d) (χ ψ : ℝ → ℝ) (S : ℝ) (i : U) (B gap : ℝ × ℝ → ℝ) : ℝ × ℝ → ExteriorAmbient :=
  let a := τ * A.fullWeight i
  let l := annulusRadius (realizationCriticalParameter d) (A.fullPole i).val.1
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
  let b' := a / l * finiteDoublingFullRadialForce d A i
  let c := a / l * finiteDoublingFullAngularForce d A i
  neckPiece false χ ψ S a k b' c B fun sign x => fullInterpolant χ a k b' c (Real.sqrt τ) (curry B) gap (h.outer hc hc1 i) sign (x.re, x.im)


end Steklov.Realization.Analytic
