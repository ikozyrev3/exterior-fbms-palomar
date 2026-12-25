module

public import SteklovLean.Realization.Analytic.HalfCollar
public import SteklovLean.Realization.Nonlinear.CanonicalCollar
public import SteklovLean.Realization.Nonlinear.CentreHeightsFour
public import SteklovLean.Realization.Nonlinear.CollarRegular
public import SteklovLean.Realization.Nonlinear.SheetCollar

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear in the collars of the cuts of the constructed doublings.** `collar_chart_both`: the comparison of the linear operators and the quadratic estimate under one set of hypotheses. `full_collar_operator_four`
and `half_collar_operator_family_four` are the collar theorems of `Analytic.FullCollar` and `Analytic.HalfCollar` with the quadratic estimate for the same collar map `Φ`, the same height `H` and the same patches added. The estimate at a half centre
uses that the points of the surface over the collar lie outside the open unit ball; at a full centre this is automatic. The proofs are the same, with the heights through order four. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem C4Bound.three {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set Plane} {M : ℝ} {f : Plane → G} (h : C4Bound D M f) : C3Bound D M f :=
  ⟨h.smooth.of_le (by norm_num), fun j hj => h.bound j (hj.trans (by norm_num))⟩

/-- **Comparison and quadratic estimate on a patch in the collar of a cut**, for the same height and collar map. -/
theorem collar_chart_both {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ε₀ C ρ₀ K : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ (half : Bool) (α c t₀ θ₀ l R s κ ε : ℝ) (Φ : ℂ → ℂ) (H : ℂ → ℝ) (z₀ : ℂ) (D D' : Set Plane), IsOpen D → Convex ℝ D → IsOpen D' → Convex ℝ D' → D ⊆ D' →
    D' ⊆ ball 0 1 → 1 / 2 ≤ c → c < 1 → 0 ≤ α → α ≤ 1 → 0 < l → 0 < R → 0 < s → s ≤ R / 2 → s ≤ l → 0 < κ → κ ≤ ε₀ * (s / l) → 0 < ε → ε ≤ ε₀ * (s / R) →
    ContDiffOn ℝ 4 (fun w => R⁻¹ • Φ (R • w) - w) (side half) →
    (∀ j ≤ 4, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side half) w‖ ≤ ε) →
    let z := fun v => z₀ + s • Jets.planeC v
    let t := t₀ + z₀.re / l
    let Z := fun v => endpoint (normalPhase c (centreMark t₀ θ₀ l (Φ (z v))), H (Φ (z v)))
    Real.artanh c ≤ t → (∀ v ∈ D', z v ∈ side half ∧ Real.artanh c ≤ (centreMark t₀ θ₀ l (z v)).1) → (∀ v ∈ D, Φ (z v) ∈ z '' D') → C4Bound D' κ (fun v => H (z v)) →
    CollarComparison α (annulusRadius c t * (s / l)) (C * (κ / (s / l) + ε / (s / R))) D (fun v => (normalPhase c (centreMark t₀ θ₀ l (z v))).1) Z ∧
      ((annulusRadius c t < 30 → ∀ v ∈ D', 1 ≤ ‖endpoint (normalPhase c (centreMark t₀ θ₀ l (z v)), H (z v))‖) → QuadraticOn β α (annulusRadius c t * (s / l)) ρ₀ K D Z) := by
  obtain ⟨e₁, C, he₁, hC, chart⟩ := Jets.collar_chart
  obtain ⟨e₂, ρ₀, K, he₂, hρ₀, hK, quad⟩ := collar_chart_quadratic fl hβ hη hV
  refine ⟨min e₁ (e₂ / 2), C, ρ₀, K, by positivity, hC, hρ₀, hK, ?_⟩
  intro half α c t₀ θ₀ l R s κ ε Φ H z₀ D D' hD hDc hD' hDc' hDD hDb hc hc1 hα hα1 hl hR hs hsR hsl hκ hκ0 hε hε0 cΦ bΦ z t Z ht hz hΦ hH
  have q0 : 0 < s / l := by positivity
  have r0 : 0 < s / R := by positivity
  have m1 : min e₁ (e₂ / 2) ≤ e₁ := min_le_left _ _
  have m2 : min e₁ (e₂ / 2) ≤ e₂ / 2 := min_le_right _ _
  have rad := radius_half hc hc1 ht
  have k1 : κ ≤ e₂ * (annulusRadius c t * (s / l)) := by
    calc κ ≤ e₂ / 2 * (s / l) := hκ0.trans (mul_le_mul_of_nonneg_right m2 q0.le)
      _ = e₂ * (1 / 2 * (s / l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rad q0.le) he₂.le
  refine ⟨chart half α c t₀ θ₀ l R s κ ε Φ H z₀ D D' hD hDc hD' hDD hDb hc hc1 hα hα1 hl hR hs hsR hsl hκ (hκ0.trans (mul_le_mul_of_nonneg_right m1 q0.le)) hε (hε0.trans (mul_le_mul_of_nonneg_right m1 r0.le))
    cΦ bΦ ht hz hΦ hH.three, fun ext => ?_⟩
  exact quad half α c t₀ θ₀ l R s κ ε Φ H z₀ D D' hD hDc (hDD.trans hDb) hD' hDc' hDb (by linarith) hc1 hα hα1 hl hR hs hsR hsl hκ (hε0.trans (mul_le_mul_of_nonneg_right (m2.trans (by linarith)) r0.le))
    cΦ bΦ k1 (fun v hv => (hz v (hDD hv)).1) hΦ hH fun lt v hv => ⟨annulusPosition_norm_ge_one_of_boundary (by linarith) hc1 (hz v hv).2, ext lt v hv⟩


theorem half_collar_operator_family_four {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1)
    {α₀ K₀ r₃ σ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) (hσ : 0 < σ) :
    ∃ C ρ₀ K : ℝ, 0 < C ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (markPoint c θ y), s)
        let X := fun (f : Plane → ℝ) (x : ℂ) => halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))
        ∃ (Φ : ℂ → ℂ) (f : Plane → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
          (∃ H₀ : ℂ → ℝ, CanonicalCollar h i B gap sign χ (fun y => S (Φ y) (H (Φ y))) Φ ξ f H₀) ∧
          (∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) (x.re, x.im) = f (x.re, x.im)) ∧
          (∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
            interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData i) sign (x.re, x.im) = f (x.re, x.im)) ∧
          (∀ x ∈ side true, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - x‖ ≤ R / 10 ∧
            X f x = S y (doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y)))) ∧
          (∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → y + ξ y ∈ side true ∧ ‖ξ y‖ ≤ C * τ ∧ X f (y + ξ y) = S y (H y)) ∧
          (∀ y ∈ side true, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → H y = doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y))) ∧
          BijOn Φ (side true) (side true) ∧ BijOn Φ {y | y.re = 0} {y | y.re = 0} ∧ (∀ y, ¬ (2 / 3 * R ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 2 * R) → Φ y = y) ∧ (∀ y ∈ side true, ‖Φ y - y‖ ≤ C * τ) ∧
          (∀ x ∈ side true, ‖x‖ = R → X f x = S (Φ x) (H (Φ x))) ∧
          (∀ y : ℂ, y.re = 0 → (fderivWithin ℝ Φ (side true) y 1).im = 0) ∧
          (∀ y : ℂ, y.re = 0 → 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ∃ E : ℂ →L[ℝ] ℝ, HasFDerivWithinAt H E (side true) y ∧ E 1 = H y) ∧
          (∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → (‖S (Φ y) (H (Φ y))‖ = 1 ∧ ∃ (D : ℂ →L[ℝ] ExteriorAmbient) (m : ℝ), 0 < m ∧
            HasFDerivWithinAt (fun y => S (Φ y) (H (Φ y))) D (side true) y ∧ D 1 = m • S (Φ y) (H (Φ y))) ∧ ContDiffWithinAt ℝ 2 (fun y => S (Φ y) (H (Φ y))) (side true) y) ∧
          ∀ (α s : ℝ) (z₀ : ℂ) (D : Set Plane), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → 0 ≤ z₀.re → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
            (∀ v ∈ D, 0 < (z₀ + s • Jets.planeC v).re) →
            (∀ v ∈ ball (0 : Plane) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
            CollarComparison α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) (C * (Real.sqrt τ * |Real.log τ|)) D (fun v => (normalPhase c (markPoint c θ (z₀ + s • Jets.planeC v))).1)
              (fun v => S (Φ (z₀ + s • Jets.planeC v)) (H (Φ (z₀ + s • Jets.planeC v)))) ∧
            ((∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 1 ≤ ‖S y (H y)‖) →
              QuadraticOn β α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) ρ₀ K D fun v => S (Φ (z₀ + s • Jets.planeC v)) (H (Φ (z₀ + s • Jets.planeC v)))) := by
  obtain ⟨C₂, hC₂, centre⟩ := half_centre_height_family_four DF (K₀ := K₀) (r₃ := r₃) ha ha1
  obtain ⟨_, rG, GG, -, hrG, invG, -⟩ := half_tube_inverse markBox_compact markBox_range
  obtain ⟨Ch, hCh, ringh⟩ := half_height_ring_family_four DF
  obtain ⟨_, C₁, _, hC₁, cuts⟩ := half_cuts_family DF hχ hs h1 (K' := K₀) ha ha1
  obtain ⟨ε₀, C₃, ρ₀, K, hε₀, hC₃, hρ₀, hK, chart⟩ := collar_chart_both fl hβ hη hV
  obtain ⟨r₁, C₅, hr₁, hC₅, len⟩ := length_jets_four (e := fun t => t) fun t _ => contDiffAt_id
  obtain ⟨r', M, hr', hM, bT⟩ := tube_bounds_half markBox_compact markBox_range
  obtain ⟨r₅, hr₅, conormal⟩ := half_tube_conormal markBox_compact markBox_range
  have M2 := hM 2
  let r := min (min r' r₅) (1 / (8 * (M 2 + 1)))
  have hr : 0 < r := by positivity
  have r3 : M 2 * r ≤ 1 / 8 := by
    have h : r ≤ 1 / (8 * (M 2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have gp := DF.pos
  let C₁' := C₁ + 1
  have hC₁' : 0 < C₁' := by positivity
  let C₆ := 16 * C₂ * (C₅ + 1)
  have hC₆ : 0 < C₆ := by positivity
  let C₄ := C₆ / σ + C₁' / σ
  have hC₄ : 0 < C₄ := by positivity
  refine ⟨C₃ * C₄ + 5 / 2 * C₂ + 5 / 2 * C₁', ρ₀, K, by positivity, hρ₀, hK, ?_⟩
  filter_upwards [ringh, waist_eventually gp (root_log_small (show 0 < min 1 (min (1 / (20 * C₂)) (rG / (8 + Ch + C₂))) by positivity)), centre, cuts, DF.waist,
    waist_eventually gp (root_log_small (show 0 < min (min (min (1 / 10) (r₁ / 5)) (min (ε₀ * σ / C₁') (ε₀ * σ / C₆))) (min (min (σ / 2 / C₁') (1 / 10 / C₁')) (min (min (1 / 5) (r / 6)) (r / (6 * C₂)))) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d ringh small2 centre cuts waist small hd hd1 A v₀ hA c τ R h i B gap hdata sign hsg θ S X
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  have hv := waist A v₀ hA
  obtain ⟨sm, sl, lg⟩ := small _ hv
  obtain ⟨sm2, sl2, -⟩ := small2 _ hv
  change ρ ≤ _ at sm2
  change ρ * |Real.log τ| ≤ _ at sl2
  simp only [le_min_iff] at sm2 sl2
  change ρ ≤ _ at sm
  change ρ * |Real.log τ| ≤ _ at sl
  change 1 ≤ |Real.log τ| at lg
  simp only [le_min_iff] at sm sl
  obtain ⟨⟨⟨s1, s6⟩, s2, -⟩, ⟨s3, s4⟩, ⟨s5, s7⟩, -⟩ := sm
  have sl' := sl.2.2.2
  have sl := sl.1.2.2
  rw [le_div_iff₀ hC₁'] at s2 s3 s4
  rw [le_div_iff₀ hC₆] at sl
  obtain ⟨hc, hc1, cuts⟩ := cuts A v₀ hA
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have eR : R = 5 / 2 * ρ := rfl
  have hR : 0 < R := by positivity
  have R0 := hR.ne'
  obtain ⟨g, ξ, H, g1, g2, g3, -, g4, g5, g6, g7⟩ := centre A v₀ hA h i B gap hdata sign hsg
  obtain ⟨P, -, ⟨a1, -, a3, -, a5, a6, a7⟩, a8⟩ := cuts i B gap hdata sign hsg
  obtain ⟨a7, a9⟩ := a7 rfl
  let Φ := collarMap χ R (cutShift P R fun e => pull (uncurry B) (R • dir e) + sign * gap (R • dir e))
  let ε := C₁' * ρ
  have hε : 0 < ε := by positivity
  have a6' (j) (hj : j ≤ 4) (w) (hw : w ∈ side true) : ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side true) w‖ ≤ ε :=
    (a6 j hj w hw).trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le)
  have scale (x : ℂ) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ R0, one_smul]
  have unscale (x : ℂ) : R⁻¹ • (R • x) = x := by rw [smul_smul, inv_mul_cancel₀ R0, one_smul]
  have nscale (x : ℂ) : R * ‖R⁻¹ • x‖ = ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have down {x : ℂ} (hx : x ∈ side true) : R⁻¹ • x ∈ side true := by
    change 0 ≤ (R⁻¹ • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hx
  have up {x : ℂ} (hx : x ∈ side true) : R • x ∈ side true := by
    change 0 ≤ (R • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg hR.le hx
  have move (y : ℂ) (hy : y ∈ side true) : ‖Φ y - y‖ ≤ R * ε := by
    have h0 := a6' 0 (by norm_num) (R⁻¹ • y) (down hy)
    rw [norm_iteratedFDerivWithin_zero] at h0
    simp only [scale] at h0
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR] at h0
    exact h0
  have Rε : R * ε = 5 / 2 * C₁' * τ := by simp only [ε]; rw [eR, ← ρ2]; ring
  let f : Plane → ℝ := fun q => g (R⁻¹ • (⟨q.1, q.2⟩ : ℂ))
  have ef (x : ℂ) : f (x.re, x.im) = g (R⁻¹ • x) := rfl
  let Hy : ℂ → ℝ := fun y => H (R⁻¹ • y) * halfLength c θ y
  have lpos {y : ℂ} (hy : y ∈ side true) : 0 < halfLength c θ y := zero_lt_one.trans_le (halfLength_one hc hc1 θ hy)
  have unit_normal {y : ℂ} (hy : y ∈ side true) (s : ℝ) : endpoint (halfPhase c θ y, s) = S y (s * halfLength c θ y) := by
    have := endpoint_length (normalPhase c (markPoint c θ y)).1 (normalPhase c (markPoint c θ y)).2 (lpos hy) (s * halfLength c θ y)
    rw [mul_div_cancel_right₀ _ (lpos hy).ne'] at this
    exact this
  have mem_unit {x : ℂ} (x0 : x ∈ side true) (x1 : 5 / 4 * ρ < ‖x‖) (x2 : ‖x‖ < 5 * ρ) : R⁻¹ • x ∈ unitRing true := by
    have n := nscale x
    rw [eR] at n
    refine ⟨down x0, ?_, ?_⟩
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) (show 0 ≤ 5 / 2 * ρ by positivity)
      linarith
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) (show 0 ≤ 5 / 2 * ρ by positivity)
      linarith
  have mem_mid {y : ℂ} (y0 : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : R⁻¹ • y ∈ midRing true := by
    have n := nscale y
    refine ⟨down y0, ?_, ?_⟩
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) hR.le
      linarith
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) hR.le
      linarith
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have small_ne {x : ℂ} (x1 : 0 < ‖x‖) : x ≠ 0 := norm_pos_iff.mp x1
  -- where the position lies over the sheet the height is the one of the sheet
  have sheetH (y : ℂ) (y0 : y ∈ side true) (y1' : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) (far : 4 * ρ ≤ ‖y + R • ξ (R⁻¹ • y)‖) :
      H (R⁻¹ • y) = doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y)) / halfLength c θ y := by
    obtain ⟨c1, c3, c4, -⟩ := g4 _ (mem_mid y0 y1' y2)
    set w := R⁻¹ • y with hw
    have w0 : R • w = y := scale y
    have m1 : ρ * (20 * C₂) ≤ 1 := by have := sm2.2.1; rwa [le_div_iff₀ (by positivity)] at this
    have m3 : ρ * (8 + Ch + C₂) ≤ rG := by have := sm2.2.2; rwa [le_div_iff₀ (by positivity)] at this
    have nw2 : ‖w‖ < 37 / 20 := by
      have h1 := nscale y
      rw [← h1, mul_comm R] at y2
      exact lt_of_mul_lt_mul_right y2 hR.le
    have nξ : ‖ξ w‖ ≤ 1 / 20 := c3.trans (by change C₂ * ρ ≤ _; linarith)
    have nX : 8 / 5 ≤ ‖w + ξ w‖ := by
      have e : y + R • ξ w = R • (w + ξ w) := by rw [smul_add, w0]
      rw [e, norm_smul, Real.norm_of_nonneg hR.le] at far
      refine le_of_mul_le_mul_left ?_ hR
      linarith
    have X2 : ‖w + ξ w‖ < 37 / 20 + 1 / 20 := (norm_add_le _ _).trans_lt (by linarith)
    have nRX : ‖R • (w + ξ w)‖ = R * ‖w + ξ w‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
    have k1 : R * (8 / 5) ≤ R * ‖w + ξ w‖ := mul_le_mul_of_nonneg_left nX hR.le
    have k2 : R * ‖w + ξ w‖ < R * (37 / 20 + 1 / 20) := mul_lt_mul_of_pos_left X2 hR
    obtain ⟨y', y'0, y'1, y'3⟩ := g3 (w + ξ w) c1 (by rw [nRX]; change 4 * ρ ≤ _; linarith)
    change ‖y' - R • (w + ξ w)‖ ≤ R / 10 at y'1
    have ny1 : ‖y'‖ < 2 * R := by
      have h1 := norm_sub_norm_le y' (R • (w + ξ w))
      rw [nRX] at h1
      linarith
    have ny2 : 3 / 2 * R ≤ ‖y'‖ := by
      have h1 := norm_sub_norm_le (R • (w + ξ w)) y'
      rw [nRX, norm_sub_rev] at h1
      linarith
    have ny3 : R⁻¹ • y' ∈ unitRing true := by
      have n := nscale y'
      rw [← n] at ny1 ny2
      rw [mul_comm R] at ny1 ny2
      exact ⟨down y'0, by linarith [le_of_mul_le_mul_right ny2 hR], lt_of_mul_lt_mul_right ny1 hR.le⟩
    have τL : τ * |Real.log τ| ≤ ρ := by
      calc τ * |Real.log τ| = ρ * |Real.log τ| * ρ := by rw [← ρ2]; ring
        _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right sl2.1 hρ.le
        _ = ρ := one_mul ρ
    have p1 : 0 ≤ ρ * Ch := by positivity
    have p2 : 0 ≤ ρ * C₂ := by positivity
    have bH : |H w| ≤ C₂ * ρ := by
      have h1 := g6 0 (by norm_num) w (mem_mid y0 y1' y2)
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left τL hC₂.le)
    have bF : |doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y')) / halfLength c θ y'| ≤ Ch * ρ := by
      have h1 := (ringh A v₀ hA (sideSheet sign) i R (by change ρ ≤ R; linarith) (by change R ≤ 4 * ρ; linarith)).2 0 (by norm_num) (R⁻¹ • y') ny3
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      simp only [scale] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left τL hCh.le)
    have hp := mem_markBox hd hd1 (A.boundaryAngle i)
    have t1 : ((y', doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y')) / halfLength c θ y') : ℂ × ℝ) ∈ tube true rG :=
      ⟨⟨y'0, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by change ‖y'‖ < _; linarith) (by change |_| < _; linarith))⟩
    have t2 : ((R • w, H w) : ℂ × ℝ) ∈ tube true rG :=
      ⟨⟨by rw [w0]; exact y0, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by change ‖R • w‖ < _; rw [w0]; linarith) (by change |_| < _; linarith))⟩
    have inj := ((invG _ hp).left _ t2).2.1
    change GG _ (halfTube c θ _) = _ at inj
    rw [c4, ← y'3] at inj
    have inj := inj.symm.trans ((invG _ hp).left _ t1).2.1
    have i1 : R • w = y' := congrArg Prod.fst inj
    have i2 : H w = doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ y')) / halfLength c θ y' := congrArg Prod.snd inj
    rw [← i1, w0] at i2
    exact i2
  have canon : CanonicalCollar h i B gap sign χ (fun y => S (Φ y) (Hy (Φ y))) Φ (fun y => R • ξ (R⁻¹ • y)) f (fun y => H (R⁻¹ • y)) := by
    have hp := mem_markBox hd hd1 (A.boundaryAngle i)
    have m1 : ρ * (20 * C₂) ≤ 1 := by have := sm2.2.1; rwa [le_div_iff₀ (by positivity)] at this
    have m3 : ρ * (8 + Ch + C₂) ≤ rG := by have := sm2.2.2; rwa [le_div_iff₀ (by positivity)] at this
    have p1 : 0 ≤ ρ * Ch := by positivity
    have p2 : 0 ≤ ρ * C₂ := by positivity
    have τL : C₂ * (τ * |Real.log τ|) ≤ ρ := by
      have l1 : ρ * |Real.log τ| * (6 * C₂) ≤ r := by rwa [le_div_iff₀ (by positivity)] at sl'
      have l2 : r ≤ 1 := (min_le_right _ _).trans ((div_le_one (by positivity)).mpr (by linarith))
      calc C₂ * (τ * |Real.log τ|) = ρ * |Real.log τ| * (6 * C₂) * (ρ / 6) := by rw [← ρ2]; ring
        _ ≤ 1 * (ρ / 6) := mul_le_mul_of_nonneg_right (l1.trans l2) (by positivity)
        _ ≤ ρ := by linarith
    have cT (y : ℂ) (s : ℝ) : centreTube c (A.boundaryAngle i) y s = endpoint (halfPhase c θ y, s) := rfl
    have near (y : ℂ) (hy : y ∈ side true) : ‖Φ y - y‖ ≤ R / 10 := by
      refine (move y hy).trans ((mul_le_mul_of_nonneg_left (show ε ≤ 1 / 10 by simp only [ε]; linarith only [s4]) hR.le).trans_eq (by ring))
    have small (y : ℂ) (y0 : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : |H (R⁻¹ • y)| ≤ 7 * ρ := by
      have h1 := g6 0 (by norm_num) _ (mem_mid y0 y1 y2)
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      linarith
    have place (y : ℂ) (y0 : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : y + R • ξ (R⁻¹ • y) ∈ side true ∧ ‖R • ξ (R⁻¹ • y)‖ ≤ R / 10 ∧ |H (R⁻¹ • y)| ≤ 7 * ρ ∧
        X f (y + R • ξ (R⁻¹ • y)) = endpoint (halfPhase c θ y, H (R⁻¹ • y)) := by
      obtain ⟨b1, b2, b3, -⟩ := g4 _ (mem_mid y0 y1 y2)
      rw [scale] at b3
      have e : R • (R⁻¹ • y + ξ (R⁻¹ • y)) = y + R • ξ (R⁻¹ • y) := by rw [smul_add, scale]
      refine ⟨by rw [← e]; exact up b1.1, ?_, small y y0 y1 y2, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hR.le]
        refine (mul_le_mul_of_nonneg_left (b2.trans (show C₂ * ρ ≤ 1 / 10 by linarith)) hR.le).trans_eq (by ring)
      · have ne : y + R • ξ (R⁻¹ • y) ≠ 0 := by
          rw [← e]
          exact smul_ne_zero R0 (norm_pos_iff.mp (by linarith [b1.2.1]))
        rw [e] at b3
        refine halfTube_space (θ := A.boundaryAngle i) (f := f) ne (b3.trans (Prod.ext rfl ?_))
        rw [ef, ← e, unscale]
    refine ⟨fun x x0 x1 x2 => ?_, fun x x0 x1 x2 χ a k c' => ?_, place, fun y y0 y1 y2 x x0 xy s s7 hs => ?_, sheetH, fun y y0 y' y0' y2 y2' s s' s7 s7' e => ?_, a1.mapsTo, near, fun y hy => ?_, fun x x0 hx => ?_, fun y y0 => ?_⟩
    · have := g1 (R⁻¹ • x) (mem_unit x0 x1 (by change _ ≤ 3 * ρ at x2; linarith)) (by rw [scale]; exact x2)
      rwa [scale] at this
    · have := g2 (R⁻¹ • x) (mem_unit x0 (by change 2 * ρ ≤ _ at x1; linarith) (by change _ < 4 * ρ at x2; linarith)) (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a k c'
      rwa [scale] at this
    · -- the normal height is unique
      obtain ⟨-, -, -, uni⟩ := g4 _ (mem_mid y0 y1 y2)
      have nx : ‖x‖ ≤ 1 / 2 := by
        have := norm_sub_norm_le x y
        change ‖x - y‖ ≤ R / 10 at xy
        linarith
      refine (uni (R⁻¹ • x) (down x0) ?_ s s7 ?_).2
      · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
        exact xy.trans_eq (by ring)
      · rw [scale, scale]
        exact (half_place_tube (y := y) (s := s) nx hs).trans (Prod.ext rfl (ef x))
    · -- the tube is injective
      have t1 : ((y, s) : ℂ × ℝ) ∈ tube true rG := ⟨⟨y0, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by change ‖y‖ < _; change _ < 2 * R at y2; linarith) (by change |s| < _; linarith))⟩
      have t2 : ((y', s') : ℂ × ℝ) ∈ tube true rG := ⟨⟨y0', mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by change ‖y'‖ < _; change _ < 2 * R at y2'; linarith) (by change |s'| < _; linarith))⟩
      have e' : halfTube c θ (y, s) = halfTube c θ (y', s') := congrArg (fun Y => chartSplit (sphereChartInverse (articleAnnulusInverseFrameLinear c θ 0 Y))) e
      have i1 := ((invG _ hp).left _ t1).2.1
      change GG _ (halfTube c θ _) = _ at i1
      rw [e'] at i1
      exact congrArg Prod.fst (i1.symm.trans ((invG _ hp).left _ t2).2.1)
    · -- the collar map is radial
      have n : ‖R • dir y‖ = R := by rw [norm_smul, norm_dir hy, mul_one, Real.norm_of_nonneg hR.le]
      have dd : dir (R • dir y) = dir y := by rw [dir, n, unscale]
      change y + χ (‖y‖ / R) • _ = y + χ (‖y‖ / R) • ((R • dir y + χ (‖R • dir y‖ / R) • _) - R • dir y)
      rw [n, div_self R0, h1, one_smul, add_sub_cancel_left, dd]
    · -- the cut
      let e : ℂ := R⁻¹ • x
      change ‖x‖ = R at hx
      have ne : ‖e‖ = 1 := by simp only [e]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hx, inv_mul_cancel₀ R0]
      have ex : R • e = x := scale x
      obtain ⟨s, s7, hs'⟩ := a8 e (down x0) ne
      rw [ex] at hs'
      have x3 : ‖x‖ ≤ 3 * ρ := by rw [hx, eR]; linarith
      have er : e ∈ unitRing true := ⟨down x0, by rw [ne]; norm_num, by rw [ne]; norm_num⟩
      have gx := g1 e er (by rw [ex]; exact x3)
      rw [ex] at gx
      have tube := half_place_tube (y := Φ x) (s := s) (by rw [hx, eR]; linarith) hs'
      have clo : ‖e - R⁻¹ • Φ x‖ ≤ 1 / 10 := by
        have e1 : e - R⁻¹ • Φ x = -(R⁻¹ • (Φ x - x)) := by simp only [e]; rw [smul_sub]; abel
        rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
        exact (near x x0).trans_eq (by ring)
      have mp : R⁻¹ • Φ x ∈ midRing true := by
        have t1 := norm_sub_norm_le e (R⁻¹ • Φ x)
        have t2 := norm_sub_norm_le (R⁻¹ • Φ x) e
        rw [norm_sub_rev] at t2
        exact ⟨down (a1.mapsTo x0), by linarith, by linarith⟩
      obtain ⟨-, -, -, uni⟩ := g4 _ mp
      obtain ⟨-, sH⟩ := uni e (down x0) clo s s7 (by rw [scale, ex]; exact tube.trans (Prod.ext rfl gx))
      have e2 : centreGraph c (A.boundaryAngle i) f x = X (articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap)) x := by
        change halfFrame c _ (sphereChart _) = halfFrame c _ (sphereChart _)
        rw [graphPoint_congr (f := f) (g := articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap)) (x := (x.re, x.im)) ((ef x).trans gx.symm)]
      rw [e2, ← sH]
      exact hs'
    · exact (unit_normal (a1.mapsTo y0) _).symm
  refine ⟨Φ, f, fun y => R • ξ (R⁻¹ • y), Hy, ⟨_, canon⟩, fun x x0 x1 x2 => ?_, fun x x0 x1 x2 χ a k c' => ?_, fun x x0 x1 x2 => ?_, fun y y0 y1 y2 => ?_, fun y y0 y1 y2 => ?_, a1, a7, a3, fun y hy => ?_, fun x x0 hx => ?_, a9, fun y y0 y1 y2 => ?_, fun y y0 y1 y2 => ?_, ?_⟩
  · have := g1 (R⁻¹ • x) (mem_unit x0 x1 (by change _ ≤ 3 * ρ at x2; linarith)) (by rw [scale]; exact x2)
    rwa [scale] at this
  · have := g2 (R⁻¹ • x) (mem_unit x0 (by change 2 * ρ ≤ _ at x1; linarith) (by change _ < 4 * ρ at x2; linarith)) (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a k c'
    rwa [scale] at this
  · change 4 * ρ ≤ _ at x1
    obtain ⟨y, y0, y1, y2⟩ := g3 (R⁻¹ • x) (mem_unit x0 (by linarith) x2) (by rw [scale]; exact x1)
    rw [scale] at y1 y2
    refine ⟨y, y0, y1, ?_⟩
    have := halfTube_space (θ := A.boundaryAngle i) (f := f) (w := x) (small_ne (by linarith)) y2
    refine this.trans ((unit_normal y0 _).trans ?_)
    rw [div_mul_cancel₀ _ (lpos y0).ne']
  · obtain ⟨b1, b2, b3, -⟩ := g4 _ (mem_mid y0 y1 y2)
    rw [scale] at b3
    have e : R • (R⁻¹ • y + ξ (R⁻¹ • y)) = y + R • ξ (R⁻¹ • y) := by rw [smul_add, scale]
    refine ⟨?_, ?_, ?_⟩
    · rw [← e]; exact up b1.1
    · rw [norm_smul, Real.norm_of_nonneg hR.le]
      calc R * ‖ξ (R⁻¹ • y)‖ ≤ R * (C₂ * ρ) := mul_le_mul_of_nonneg_left b2 hR.le
        _ = 5 / 2 * C₂ * τ := by rw [eR, ← ρ2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C₃ * C₄ + 5 / 2 * C₁' by positivity]) ht.le
    · have ne : y + R • ξ (R⁻¹ • y) ≠ 0 := by
        rw [← e]
        exact smul_ne_zero R0 (norm_pos_iff.mp (by linarith [b1.2.1]))
      rw [e] at b3
      refine (halfTube_space (θ := A.boundaryAngle i) (f := f) ne (b3.trans (Prod.ext rfl ?_))).trans (unit_normal y0 _)
      rw [ef, ← e, unscale]
  · -- beyond the collar the height is the one of the sheet
    have y1' : 13 / 20 * R < ‖y‖ := by linarith
    have m1 : ρ * (20 * C₂) ≤ 1 := by have := sm2.2.1; rwa [le_div_iff₀ (by positivity)] at this
    have n : ‖R • ξ (R⁻¹ • y)‖ ≤ R / 20 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_le_mul_of_nonneg_left ((g4 _ (mem_mid y0 y1' y2)).2.1.trans (show C₂ * ρ ≤ 1 / 20 by linarith)) hR.le).trans_eq (by ring)
    change H (R⁻¹ • y) * halfLength c θ y = _
    rw [sheetH y y0 y1' y2 ?_, div_mul_cancel₀ _ (lpos y0).ne']
    have := norm_sub_norm_le y (-(R • ξ (R⁻¹ • y)))
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  · refine (move y hy).trans ?_
    rw [Rε]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C₃ * C₄ + 5 / 2 * C₂ by positivity]) ht.le
  · -- the cut
    let e : ℂ := R⁻¹ • x
    have ne : ‖e‖ = 1 := by simp only [e]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hx, inv_mul_cancel₀ R0]
    have ex : R • e = x := scale x
    obtain ⟨s, s7, hs'⟩ := a8 e (down x0) ne
    rw [ex] at hs'
    have x3 : ‖x‖ ≤ 3 * ρ := by rw [hx, eR]; linarith
    have er : e ∈ unitRing true := ⟨down x0, by rw [ne]; norm_num, by rw [ne]; norm_num⟩
    have gx := g1 e er (by rw [ex]; exact x3)
    rw [ex] at gx
    have tube := half_place_tube (y := Φ x) (s := s) (by rw [hx, eR]; linarith) hs'
    have clo : ‖e - R⁻¹ • Φ x‖ ≤ 1 / 10 := by
      have := move x x0
      have e1 : e - R⁻¹ • Φ x = -(R⁻¹ • (Φ x - x)) := by simp only [e]; rw [smul_sub]; abel
      rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
      exact this.trans (mul_le_mul_of_nonneg_left (by simp only [ε]; linarith) hR.le)
    have Φ0 : Φ x ∈ side true := a1.mapsTo x0
    have mp : R⁻¹ • Φ x ∈ midRing true := by
      have t1 := norm_sub_norm_le e (R⁻¹ • Φ x)
      have t2 := norm_sub_norm_le (R⁻¹ • Φ x) e
      rw [norm_sub_rev] at t2
      exact ⟨down Φ0, by linarith, by linarith⟩
    obtain ⟨-, -, -, uni⟩ := g4 _ mp
    obtain ⟨-, sH⟩ := uni e (down x0) clo s s7 (by rw [scale, ex]; exact tube.trans (Prod.ext rfl gx))
    have e2 : X f x = X (articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap)) x := by
      change halfFrame c _ (sphereChart _) = halfFrame c _ (sphereChart _)
      rw [graphPoint_congr (f := f) (g := articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap)) (x := (x.re, x.im)) ((ef x).trans gx.symm)]
    rw [e2]
    change _ = S (Φ x) (H (R⁻¹ • Φ x) * halfLength c θ (Φ x))
    rw [← sH, ← unit_normal Φ0]
    exact hs'
  · -- the edge condition
    obtain ⟨D, d1, d2⟩ := EdgeFlat.scale (f := H) (R := R⁻¹) (by positivity) (g7 _ (mem_mid y0.ge y1 y2) (by rw [Complex.smul_re, y0, smul_zero]))
    obtain ⟨l1, E, e1, e2⟩ := length_edge hc hc1 θ y0
    refine ⟨_, d1.mul e1.hasFDerivWithinAt, ?_⟩
    change H (R⁻¹ • y) * E 1 + halfLength c θ y * D 1 = H (R⁻¹ • y) * halfLength c θ y
    rw [e2, d2, l1]; ring
  · -- the conormal
    have hy : y ∈ side true := y0.ge
    have e10 : R * ε ≤ 1 / 10 * R := by
      have : ε ≤ 1 / 10 := by simp only [ε]; linarith only [s4]
      exact (mul_le_mul_of_nonneg_left this hR.le).trans_eq (mul_comm _ _)
    have t1 := norm_sub_norm_le y (Φ y)
    have t2 := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at t1
    have mv := (move y hy).trans e10
    have p0 : (Φ y).re = 0 := a7.mapsTo (show y ∈ {y : ℂ | y.re = 0} from y0)
    have pm : R⁻¹ • Φ y ∈ midRing true := mem_mid p0.ge (by linarith) (by linarith)
    have hp := mem_markBox hd hd1 (A.boundaryAngle i)
    have near : ∀ᶠ x in 𝓝[side true] (Φ y), R⁻¹ • x ∈ midRing true ∧ x ∈ side true := by
      have c : ContinuousWithinAt (fun x : ℂ => R⁻¹ • x) (side true) (Φ y) := (continuous_const_smul _).continuousWithinAt
      filter_upwards [eventually_mem_nhdsWithin, c.eventually_mem (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds pm.2)] with x x0 x1
      exact ⟨⟨down x0, x1⟩, x0⟩
    have ev : ∀ᶠ x in 𝓝[side true] (Φ y), ((x, H (R⁻¹ • x)) : ℂ × ℝ) ∈ tube true r ∧ (halfTube c (Real.Angle.toReal (A.boundaryAngle i)) (x, H (R⁻¹ • x))).1 ≠ 0 := by
      filter_upwards [near] with x hx
      obtain ⟨b1, -, b3, -⟩ := g4 _ hx.1
      rw [scale] at b3
      refine ⟨⟨⟨hx.2, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt ?_ ?_)⟩, ?_⟩
      · have := mul_lt_mul_of_pos_left hx.1.2.2 hR
        rw [nscale, eR] at this
        change ‖x‖ < r
        linarith
      · have h0 := g6 0 (by norm_num) _ hx.1
        rw [norm_iteratedFDerivWithin_zero] at h0
        refine h0.trans_lt ?_
        rw [le_div_iff₀ (by positivity)] at sl'
        have : C₂ * (τ * |Real.log τ|) = C₂ * (ρ * |Real.log τ|) * ρ := by rw [← ρ2]; ring
        rw [this]
        calc _ ≤ r / 6 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
          _ ≤ r / 6 * (1 / 5) := mul_le_mul_of_nonneg_left s5 (by positivity)
          _ < r := by linarith
      · rw [b3]
        exact smul_ne_zero R0 (norm_pos_iff.mp (by linarith [b1.2.1]))
    obtain ⟨n1, D, m, hm, d1, d2⟩ := tube_surface_conormal (c := c) (θ := A.boundaryAngle i) ((bT _ hp).mono hr ((min_le_left _ _).trans (min_le_left _ _))) hr M2 r3
      (conormal _ hp r ((min_le_left _ _).trans (min_le_right _ _))) (h := fun x => H (R⁻¹ • x)) p0
      (EdgeFlat.scale (by positivity) (g7 _ pm (by rw [Complex.smul_re, p0, smul_zero]))) ev
    have reg := collar_edge_regular (θ := A.boundaryAngle i) ((bT _ hp).mono hr ((min_le_left _ _).trans (min_le_left _ _))) hR a1.mapsTo a5 g5 hy p0 pm ev
    have here := unit_normal (a1.mapsTo hy) (H (R⁻¹ • Φ y))
    change (‖S (Φ y) (Hy (Φ y))‖ = 1 ∧ _) ∧ _
    change _ = S (Φ y) (Hy (Φ y)) at here
    refine ⟨⟨by rw [← here]; exact n1, ?_⟩, reg.congr (fun z hz => (unit_normal (a1.mapsTo hz) _).symm) here.symm⟩
    -- the derivative of the collar map
    have dψ := (a5.differentiableOn (by norm_num)) _ (down hy)
    have bψ := a6' 1 (by norm_num) _ (down hy)
    rw [norm_iteratedFDerivWithin_one _ (side_unique true _ (down hy))] at bψ
    let Ψ := fderivWithin ℝ (fun w => R⁻¹ • Φ (R • w) - w) (side true) (R⁻¹ • y)
    have dl : HasFDerivWithinAt (fun z : ℂ => R⁻¹ • z) (R⁻¹ • ContinuousLinearMap.id ℝ ℂ) (side true) y := (hasFDerivWithinAt_id (𝕜 := ℝ) y (side true)).const_smul R⁻¹
    have d3 := HasFDerivWithinAt.comp y (g := fun w => R⁻¹ • Φ (R • w) - w) (f := fun z : ℂ => R⁻¹ • z) dψ.hasFDerivWithinAt dl fun z hz => down hz
    have d4 : HasFDerivWithinAt Φ (R • (Ψ.comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ) + R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) (side true) y := by
      refine ((d3.add dl).const_smul R).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_) ?_
      all_goals
        change Φ _ = R • (R⁻¹ • Φ (R • (R⁻¹ • _)) - R⁻¹ • _ + R⁻¹ • _)
        rw [sub_add_cancel, scale, scale]
    have v1 : (R • (Ψ.comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ) + R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) 1 = Ψ 1 + 1 := by
      change R • (Ψ (R⁻¹ • (1 : ℂ)) + R⁻¹ • (1 : ℂ)) = _
      rw [map_smul, ← smul_add, scale]
    have im := a9 y y0
    change (fderivWithin ℝ Φ (side true) y 1).im = 0 at im
    rw [d4.fderivWithin (side_unique true y hy), v1] at im
    have re : 0 < (Ψ 1 + 1).re := by
      have h1 := (Complex.abs_re_le_norm _).trans (Ψ.le_of_opNorm_le bψ 1)
      rw [norm_one, mul_one] at h1
      have : ε ≤ 1 / 10 := by simp only [ε]; linarith
      rw [Complex.add_re, Complex.one_re]
      linarith [(abs_le.mp h1).1]
    have v2 : Ψ 1 + 1 = (Ψ 1 + 1).re • (1 : ℂ) := Complex.ext (by simp) (by rw [im]; simp)
    have d5 := HasFDerivWithinAt.comp y (f := Φ) d1 d4 a1.mapsTo
    refine ⟨_, (Ψ 1 + 1).re * m, mul_pos re hm, d5.congr (fun z hz => (unit_normal (a1.mapsTo hz) _).symm) here.symm, ?_⟩
    change D ((R • (Ψ.comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ) + R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) 1) = _
    rw [v1]
    refine (congrArg D v2).trans ?_
    rw [map_smul, d2, smul_smul, ← here]
  · intro α s z₀ D hα hα1 sσ sR z00 hD hDc hDb hD0 hz
    have s0 : 0 < s := lt_of_lt_of_le (by positivity) sσ
    have qσ : σ ≤ s / R := by rw [le_div_iff₀ hR]; exact sσ
    let κ := C₆ * (τ * |Real.log τ|)
    have hκ : 0 < κ := by positivity
    let W := ρ * |Real.log τ|
    have hW : 0 ≤ W := by positivity
    have W2 : ρ ≤ W := le_mul_of_one_le_right hρ.le lg
    have ρs : ρ ≤ s / σ := by rw [le_div_iff₀ hσ]; rw [eR] at sσ; linarith only [sσ, mul_pos hσ hρ]
    have κs : κ ≤ C₆ * W / σ * s := by
      calc κ = C₆ * W * ρ := by simp only [κ, W]; rw [← ρ2]; ring
        _ ≤ C₆ * W * (s / σ) := mul_le_mul_of_nonneg_left ρs (by positivity)
        _ = _ := by ring
    have sc : s ≤ s / c := by rw [le_div_iff₀ hc]; nlinarith
    let D' : Set Plane := ball 0 1 ∩ {v | 0 < (z₀ + s • Jets.planeC v).re}
    have oD' : IsOpen D' := isOpen_ball.inter (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.add (Jets.planeC.continuous.const_smul s))))
    have cD' : Convex ℝ D' := (convex_ball 0 1).inter fun v hv w hw a b ha hb hab => by
      have e : (z₀ + s • Jets.planeC (a • v + b • w)).re = a * (z₀ + s • Jets.planeC v).re + b * (z₀ + s • Jets.planeC w).re := by
        have h : z₀.re = a * z₀.re + b * z₀.re := by rw [← add_mul, hab, one_mul]
        simp only [map_add, map_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
        linarith only [h]
      refine lt_of_lt_of_eq ?_ e.symm
      rcases ha.eq_or_lt with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        rw [zero_mul, zero_add, one_mul]; exact hw
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hv) (mul_nonneg hb (le_of_lt hw))
    have DD : D ⊆ D' := fun v hv => ⟨ball_subset_ball (by norm_num) (hDb hv), hD0 v hv⟩
    -- the height on the open ring
    let O : Set ℂ := {w | 0 < w.re} ∩ {w | 13 / 20 < ‖w‖ ∧ ‖w‖ < 37 / 20}
    have oO : IsOpen O := (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    obtain ⟨l1, l2⟩ := len (c, θ) (mem_markBox hd hd1 _) R hR (by rw [eR]; linarith) (by rw [eR]; linarith)
    obtain ⟨p1, p2⟩ := within_open_four uM oO (fun w hw => (⟨(show (0 : ℝ) ≤ w.re from le_of_lt hw.1), hw.2⟩ : w ∈ midRing true)) g5 g6
    obtain ⟨q1, q2⟩ := within_open_four (unitRing_unique true) oO (fun w hw => (⟨(show (0 : ℝ) ≤ w.re from le_of_lt hw.1), by linarith [hw.2.1], by linarith [hw.2.2]⟩ : w ∈ unitRing true)) l1 l2
    have pr := within_mul_four oO.uniqueDiffOn (show 0 ≤ C₂ * (τ * |Real.log τ|) by positivity) hC₅ p1 q1 p2 q2
    have prκ : 16 * (C₂ * (τ * |Real.log τ|)) * C₅ ≤ κ := by
      calc 16 * (C₂ * (τ * |Real.log τ|)) * C₅ = 16 * C₂ * C₅ * (τ * |Real.log τ|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) T0
    have jets : C4Bound D' κ fun v => Hy (z₀ + s • Jets.planeC v) := by
      have := open_patch_four oO hR s0 sR (p1.mul q1) (fun j hj x hx => (pr j hj x hx).trans prκ) oD' (z₀ := z₀) fun v hv => by
        have m := mem_mid (show 0 ≤ (z₀ + s • Jets.planeC v).re from le_of_lt hv.2) (hz v hv.1).1 (hz v hv.1).2
        refine ⟨?_, m.2⟩
        change 0 < (R⁻¹ • _ : ℂ).re
        rw [Complex.smul_re, smul_eq_mul]
        exact mul_pos (by positivity) hv.2
      simpa only [scale] using this
    have cmp := chart true α c (Real.artanh c) θ c R s κ ε Φ Hy z₀ D D' hD hDc oD' cD' DD inter_subset_left c2 hc1 hα hα1 hc hR s0 sR (by rw [eR] at sR; linarith)
      hκ (by
        refine κs.trans ?_
        calc C₆ * W / σ * s ≤ ε₀ * s := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hσ]; linarith) s0.le
          _ ≤ _ := mul_le_mul_of_nonneg_left sc hε₀.le) hε ((show ε ≤ ε₀ * σ by simp only [ε]; linarith).trans (mul_le_mul_of_nonneg_left qσ hε₀.le)) a5 a6'
      (le_add_of_nonneg_right (by positivity)) (fun v hv => ⟨(show 0 ≤ (z₀ + s • Jets.planeC v).re from le_of_lt hv.2), le_add_of_nonneg_right (div_nonneg (le_of_lt hv.2) hc.le)⟩) (fun v hv => ?_) jets
    · refine ⟨cmp.1.mono ?_, fun ext => cmp.2 fun _ v hv => ext _ (show 0 ≤ (z₀ + s • Jets.planeC v).re from le_of_lt hv.2) (hz v hv.1).1 (hz v hv.1).2⟩
      have e1 : κ / (s / c) ≤ C₆ / σ * W := by
        rw [div_le_iff₀ (by positivity)]
        calc κ ≤ C₆ * W / σ * s := κs
          _ = C₆ / σ * W * s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left sc (by positivity)
      have e2 : ε / (s / R) ≤ C₁' / σ * W := by
        calc ε / (s / R) ≤ ε / σ := div_le_div_of_nonneg_left hε.le hσ qσ
          _ = C₁' / σ * ρ := by simp only [ε]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left W2 (by positivity)
      calc C₃ * (κ / (s / c) + ε / (s / R)) ≤ C₃ * (C₆ / σ * W + C₁' / σ * W) := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hC₃
        _ = C₃ * C₄ * W := by simp only [C₄]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 5 / 2 * C₂ + 5 / 2 * C₁' by positivity]) hW
    · -- the collar map stays in the patch and in the interior
      let y := z₀ + s • Jets.planeC v
      have y0 : 0 < y.re := hD0 v hv
      let u : ℂ := s⁻¹ • (Φ y - y)
      have nu : ‖u‖ ≤ 1 / 2 := by
        simp only [u]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ s0]
        refine (move y y0.le).trans ?_
        have : ε ≤ σ / 2 := by simp only [ε]; linarith
        calc R * ε ≤ R * (σ / 2) := mul_le_mul_of_nonneg_left this hR.le
          _ ≤ _ := by linarith
      have e3 : z₀ + s • Jets.planeC (v + (u.re, u.im)) = Φ y := by
        have e3 : Jets.planeC (u.re, u.im) = u := rfl
        rw [map_add, smul_add, e3, ← add_assoc]
        change y + s • (s⁻¹ • (Φ y - y)) = _
        rw [smul_smul, mul_inv_cancel₀ s0.ne', one_smul, add_sub_cancel]
      have pos : 0 < (Φ y).re := by
        refine lt_of_le_of_ne (a1.mapsTo (show y ∈ side true from y0.le)) fun h0 => ?_
        obtain ⟨y', hy', e4⟩ := a7.surjOn (show Φ y ∈ {y : ℂ | y.re = 0} from h0.symm)
        have hy'' : y'.re = 0 := hy'
        have : y' = y := a1.injOn (show y' ∈ side true from hy''.ge) (show y ∈ side true from y0.le) e4
        rw [← this, hy''] at y0
        exact lt_irrefl _ y0
      refine ⟨v + (u.re, u.im), ⟨mem_ball_zero_iff.mpr ?_, by change 0 < (z₀ + s • Jets.planeC (v + (u.re, u.im))).re; rw [e3]; exact pos⟩, e3⟩
      refine (norm_add_le _ _).trans_lt ?_
      have := mem_ball_zero_iff.mp (hDb hv)
      have := (plane_norm u).trans nu
      linarith


end Steklov.Realization.Nonlinear
