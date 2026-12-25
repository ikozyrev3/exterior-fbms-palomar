module

public import SteklovLean.Realization.Analytic.StackingCollar
public import SteklovLean.Realization.Nonlinear.DoublingCollar
public import SteklovLean.Realization.Nonlinear.StackingHeightsFour

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear in the collars of the cuts of the constructed stacking.** `StackCollarQuadratic` is the statement `StackCollar` of the full development with the quadratic estimate for the same collar map `Φ`, the same
height `H` and the same patches added; it is used at points of the surface outside the open unit ball. `stacking_collar_operator_four` and `stacking_bridges_collars_four` prove it for the surfaces of the
construction. The proofs follow the linear estimate, with the heights through order four. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite.AnnulusGraph hiding tube
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Pl" => ℝ × ℝ
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- `StackCollar` with the quadratic estimate on the patches of the collar. -/
def StackCollarQuadratic (flow : Phase × ℝ → Phase) (ρ₀ K σ C τ : ℝ) (θ : Real.Angle) (p : Pl) (u : stackCylinder → ℝ) (S₀ : Set stackCylinder) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (sign : ℝ) : Prop :=
  let c : ℝ := 4 / 5
  let R := 5 / 2 * Real.sqrt τ
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (markPoint c θ.toReal y), s)
  let X := fun (f : Pl → ℝ) (x : ℂ) => stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))
  ∃ (Φ : ℂ → ℂ) (f : Pl → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
    (∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ (outer : ℝ → Pl → ℝ) (g₀ : Pl → stackCylinder), stackSheetGraph θ p.1 p.2 (Real.sqrt τ) u S₀ g₀ (outer sign) →
      ∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
        interpolant χ a k c' (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x ∈ side true, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - x‖ ≤ R / 10 ∧ X f x = S y (u (cylinderPoint T₀ (markPoint c θ.toReal y)))) ∧
    (∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → y + ξ y ∈ side true ∧ ‖ξ y‖ ≤ C * (τ * |Real.log τ|) ∧ X f (y + ξ y) = S y (H y)) ∧
    (∀ y ∈ side true, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → H y = u (cylinderPoint T₀ (markPoint c θ.toReal y))) ∧
    BijOn Φ (side true) (side true) ∧ BijOn Φ {y | y.re = 0} {y | y.re = 0} ∧ (∀ y, ¬ (2 / 3 * R ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 2 * R) → Φ y = y) ∧
    (∀ y ∈ side true, ‖Φ y - y‖ ≤ C * (τ * |Real.log τ|)) ∧
    (∀ x ∈ side true, ‖x‖ = R → X f x = S (Φ x) (H (Φ x))) ∧
    (∀ y : ℂ, y.re = 0 → (fderivWithin ℝ Φ (side true) y 1).im = 0) ∧
    (∀ y : ℂ, y.re = 0 → 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ∃ E : ℂ →L[ℝ] ℝ, HasFDerivWithinAt H E (side true) y ∧ E 1 = H y) ∧
    (∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → (‖S (Φ y) (H (Φ y))‖ = 1 ∧ ∃ (D : ℂ →L[ℝ] ExteriorAmbient) (m : ℝ), 0 < m ∧
      HasFDerivWithinAt (fun y => S (Φ y) (H (Φ y))) D (side true) y ∧ D 1 = m • S (Φ y) (H (Φ y))) ∧ ContDiffWithinAt ℝ 2 (fun y => S (Φ y) (H (Φ y))) (side true) y) ∧
    ∀ (α s : ℝ) (z₀ : ℂ) (D : Set Pl), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → 0 ≤ z₀.re → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
      (∀ v ∈ D, 0 < (z₀ + s • Jets.planeC v).re) →
      (∀ v ∈ ball (0 : Pl) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
      CollarComparison α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) (C * (Real.sqrt τ * |Real.log τ|)) D (fun v => (normalPhase c (markPoint c θ.toReal (z₀ + s • Jets.planeC v))).1)
        (fun v => S (Φ (z₀ + s • Jets.planeC v)) (H (Φ (z₀ + s • Jets.planeC v)))) ∧
        ((∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 1 ≤ ‖S y (H y)‖) →
          QuadraticOn flow α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) ρ₀ K D fun v => S (Φ (z₀ + s • Jets.planeC v)) (H (Φ (z₀ + s • Jets.planeC v))))


theorem tube_collar_four {rad : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow rad U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) rad)) (hrad : 0 < rad)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) {σ : ℝ} (hσ : 0 < σ) : ∃ ρ₀ C ρ₁ K₁ : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ 0 < ρ₁ ∧ 0 ≤ K₁ ∧
    ∀ (c : ℝ) (φ : Real.Angle), (c, φ.toReal) ∈ K → 1 / 2 ≤ c → ∀ (R μ ε : ℝ) (Φ : ℂ → ℂ) (H : ℂ → ℝ), 0 < R → R ≤ ρ₀ → 0 < μ → μ ≤ ρ₀ * R → 0 < ε → ε ≤ ρ₀ →
      BijOn Φ (side true) (side true) → BijOn Φ {y | y.re = 0} {y | y.re = 0} → (∀ y : ℂ, y.re = 0 → (fderivWithin ℝ Φ (side true) y 1).im = 0) →
      ContDiffOn ℝ 4 (fun w => R⁻¹ • Φ (R • w) - w) (side true) → (∀ j ≤ 4, ∀ w ∈ side true, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side true) w‖ ≤ ε) →
      ContDiffOn ℝ 4 H (midRing true) → (∀ j ≤ 4, ∀ x ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) x‖ ≤ μ) → (∀ x ∈ midRing true, x.re = 0 → EdgeFlat H x) →
      let θ := φ.toReal
      let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (markPoint c θ y), s)
      let Hy := fun y : ℂ => H (R⁻¹ • y) * halfLength c θ y
      (∀ y : ℂ, y.re = 0 → 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ∃ E : ℂ →L[ℝ] ℝ, HasFDerivWithinAt Hy E (side true) y ∧ E 1 = Hy y) ∧
      (∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → (‖S (Φ y) (Hy (Φ y))‖ = 1 ∧ ∃ (D : ℂ →L[ℝ] ExteriorAmbient) (m : ℝ), 0 < m ∧
        HasFDerivWithinAt (fun y => S (Φ y) (Hy (Φ y))) D (side true) y ∧ D 1 = m • S (Φ y) (Hy (Φ y))) ∧ ContDiffWithinAt ℝ 2 (fun y => S (Φ y) (Hy (Φ y))) (side true) y) ∧
      ∀ (α s : ℝ) (z₀ : ℂ) (D : Set Plane), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → 0 ≤ z₀.re → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
        (∀ v ∈ D, 0 < (z₀ + s • Jets.planeC v).re) →
        (∀ v ∈ ball (0 : Plane) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
        CollarComparison α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) (C * (μ / R + ε)) D (fun v => (normalPhase c (markPoint c θ (z₀ + s • Jets.planeC v))).1)
          (fun v => S (Φ (z₀ + s • Jets.planeC v)) (Hy (Φ (z₀ + s • Jets.planeC v)))) ∧
          ((∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 1 ≤ ‖S y (Hy y)‖) →
            QuadraticOn flow α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) ρ₁ K₁ D fun v => S (Φ (z₀ + s • Jets.planeC v)) (Hy (Φ (z₀ + s • Jets.planeC v)))) := by
  obtain ⟨ε₀, C₃, ρ₁, K₁, hε₀, hC₃, hρ₁, hK₁, chart⟩ := collar_chart_both fl hflow hrad hU
  obtain ⟨r₁, C₅, hr₁, hC₅, len⟩ := length_jets_on_four hK hK1 (e := fun t => t) fun t _ => contDiffAt_id
  obtain ⟨r', M, hr', hM, bT⟩ := tube_bounds_half hK hK1
  obtain ⟨r₅, hr₅, conormal⟩ := half_tube_conormal hK hK1
  have M2 := hM 2
  let r := min (min r' r₅) (1 / (8 * (M 2 + 1)))
  have hr : 0 < r := by positivity
  have r3 : M 2 * r ≤ 1 / 8 := by
    have h : r ≤ 1 / (8 * (M 2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let C₆ := 16 * (C₅ + 1)
  have hC₆ : 0 < C₆ := by positivity
  let ρ₀ := min (min (1 / 10) (min (r₁ / 2) (r / 2))) (min (ε₀ * σ / C₆) (min (ε₀ * σ) (σ / 2)))
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, C₃ * ((C₆ + 1) / σ), ρ₁, K₁, hρ₀, by positivity, hρ₁, hK₁, ?_⟩
  intro c φ hp c2 R μ ε Φ H hR hRρ hμ hμR hε hερ a1 a7 a9 a5 a6' g5 g6 g7 θ S Hy
  have l := le_refl ρ₀
  simp only [ρ₀, le_min_iff] at l
  change ((ρ₀ ≤ _ ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) at l
  obtain ⟨⟨l1, l2, l3⟩, l4, l5, l6⟩ := l
  rw [le_div_iff₀ hC₆] at l4
  obtain ⟨hc, hc1⟩ : 0 < c ∧ c < 1 := hK1 _ hp
  have R0 := hR.ne'
  have μR : μ ≤ 1 / 10 * R := hμR.trans (mul_le_mul_of_nonneg_right l1 hR.le)
  have scale (x : ℂ) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ R0, one_smul]
  have nscale (x : ℂ) : R * ‖R⁻¹ • x‖ = ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have down {x : ℂ} (hx : x ∈ side true) : R⁻¹ • x ∈ side true := by
    change 0 ≤ (R⁻¹ • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hx
  have move (y : ℂ) (hy : y ∈ side true) : ‖Φ y - y‖ ≤ R * ε := by
    have h0 := a6' 0 (by norm_num) (R⁻¹ • y) (down hy)
    rw [norm_iteratedFDerivWithin_zero] at h0
    simp only [scale] at h0
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR] at h0
    exact h0
  have lpos {y : ℂ} (hy : y ∈ side true) : 0 < halfLength c θ y := zero_lt_one.trans_le (halfLength_one hc hc1 θ hy)
  have unit_normal {y : ℂ} (hy : y ∈ side true) (s : ℝ) : endpoint (halfPhase c θ y, s) = S y (s * halfLength c θ y) := by
    have := endpoint_length (normalPhase c (markPoint c θ y)).1 (normalPhase c (markPoint c θ y)).2 (lpos hy) (s * halfLength c θ y)
    rw [mul_div_cancel_right₀ _ (lpos hy).ne'] at this
    exact this
  have mem_mid {y : ℂ} (y0 : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : R⁻¹ • y ∈ midRing true := by
    have n := nscale y
    refine ⟨down y0, ?_, ?_⟩
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) hR.le
      linarith
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) hR.le
      linarith
  refine ⟨fun y y0 y1 y2 => ?_, fun y y0 y1 y2 => ?_, ?_⟩
  · -- the edge condition
    obtain ⟨D, d1, d2⟩ := EdgeFlat.scale (f := H) (R := R⁻¹) (by positivity) (g7 _ (mem_mid y0.ge y1 y2) (by rw [Complex.smul_re, y0, smul_zero]))
    obtain ⟨l1, E, e1, e2⟩ := length_edge hc hc1 θ y0
    refine ⟨_, d1.mul e1.hasFDerivWithinAt, ?_⟩
    change H (R⁻¹ • y) * E 1 + halfLength c θ y * D 1 = H (R⁻¹ • y) * halfLength c θ y
    rw [e2, d2, l1]; ring
  · -- the conormal
    have hy : y ∈ side true := y0.ge
    have e10 : R * ε ≤ 1 / 10 * R := (mul_le_mul_of_nonneg_left (hερ.trans l1) hR.le).trans_eq (mul_comm _ _)
    have t1 := norm_sub_norm_le y (Φ y)
    have t2 := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at t1
    have mv := (move y hy).trans e10
    have p0 : (Φ y).re = 0 := a7.mapsTo (show y ∈ {y : ℂ | y.re = 0} from y0)
    have pm : R⁻¹ • Φ y ∈ midRing true := mem_mid p0.ge (by linarith) (by linarith)
    have near : ∀ᶠ x in 𝓝[side true] (Φ y), R⁻¹ • x ∈ midRing true ∧ x ∈ side true := by
      have c : ContinuousWithinAt (fun x : ℂ => R⁻¹ • x) (side true) (Φ y) := (continuous_const_smul _).continuousWithinAt
      filter_upwards [eventually_mem_nhdsWithin, c.eventually_mem (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds pm.2)] with x x0 x1
      exact ⟨⟨down x0, x1⟩, x0⟩
    have hT : TubeBounds true (halfTube c φ.toReal) r M := (bT _ hp).mono hr ((min_le_left _ _).trans (min_le_left _ _))
    have ev : ∀ᶠ x in 𝓝[side true] (Φ y), ((x, H (R⁻¹ • x)) : ℂ × ℝ) ∈ tube true r ∧ (halfTube c (φ).toReal (x, H (R⁻¹ • x))).1 ≠ 0 := by
      filter_upwards [near] with x hx
      have x2 := mul_lt_mul_of_pos_left hx.1.2.2 hR
      have x1 := mul_lt_mul_of_pos_left hx.1.2.1 hR
      rw [nscale] at x1 x2
      have h0 := g6 0 (by norm_num) _ hx.1
      rw [norm_iteratedFDerivWithin_zero] at h0
      have h1 : ‖H (R⁻¹ • x)‖ ≤ ‖x‖ := by linarith
      have m : ((x, H (R⁻¹ • x)) : V) ∈ tube true r := ⟨⟨hx.2, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by change ‖x‖ < r; linarith) (by change ‖H (R⁻¹ • x)‖ < r; linarith))⟩
      refine ⟨m, fun h => ?_⟩
      have n : ‖((x, H (R⁻¹ • x)) : V)‖ = ‖x‖ := by rw [Prod.norm_def]; exact max_eq_left h1
      have t := (norm_fst_le _).trans (tube_second hT hr M2 m)
      rw [Prod.fst_sub, h, zero_sub, norm_neg, n] at t
      have xr : M 2 * ‖x‖ ≤ 1 / 8 := (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ r by linarith) M2).trans r3
      have x0 : 0 < ‖x‖ := lt_trans (by positivity) x1
      have := mul_le_mul_of_nonneg_right xr x0.le
      change ‖x‖ ≤ M 2 * ‖x‖ ^ 2 at t
      have e : M 2 * ‖x‖ ^ 2 = M 2 * ‖x‖ * ‖x‖ := by ring
      linarith
    obtain ⟨n1, D, m, hm, d1, d2⟩ := tube_surface_conormal (c := c) (θ := φ) hT hr M2 r3
      (conormal _ hp r ((min_le_left _ _).trans (min_le_right _ _))) (h := fun x => H (R⁻¹ • x)) p0
      (EdgeFlat.scale (by positivity) (g7 _ pm (by rw [Complex.smul_re, p0, smul_zero]))) ev
    have reg := collar_edge_regular (θ := φ) hT hR a1.mapsTo a5 g5 hy p0 pm ev
    have here := unit_normal (a1.mapsTo hy) (H (R⁻¹ • Φ y))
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
      have : ε ≤ 1 / 10 := by linarith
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
    let κ := C₆ * μ
    have hκ : 0 < κ := by positivity
    have sc : s ≤ s / c := by rw [le_div_iff₀ hc]; exact mul_le_of_le_one_right s0.le hc1.le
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
    let O : Set ℂ := {w | 0 < w.re} ∩ {w | 13 / 20 < ‖w‖ ∧ ‖w‖ < 37 / 20}
    have oO : IsOpen O := (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    obtain ⟨l1', l2'⟩ := len (c, θ) hp R hR (by linarith) (by linarith)
    obtain ⟨p1, p2⟩ := within_open_four uM oO (fun w hw => (⟨(show (0 : ℝ) ≤ w.re from le_of_lt hw.1), hw.2⟩ : w ∈ midRing true)) g5 g6
    obtain ⟨q1, q2⟩ := within_open_four (unitRing_unique true) oO (fun w hw => (⟨(show (0 : ℝ) ≤ w.re from le_of_lt hw.1), by linarith [hw.2.1], by linarith [hw.2.2]⟩ : w ∈ unitRing true)) l1' l2'
    have pr := within_mul_four oO.uniqueDiffOn hμ.le hC₅ p1 q1 p2 q2
    have prκ : 16 * μ * C₅ ≤ κ := by simp only [κ, C₆]; linarith
    have jets : C4Bound D' κ fun v => Hy (z₀ + s • Jets.planeC v) := by
      have := open_patch_four oO hR s0 sR (p1.mul q1) (fun j hj x hx => (pr j hj x hx).trans prκ) oD' (z₀ := z₀) fun v hv => by
        have m := mem_mid (show 0 ≤ (z₀ + s • Jets.planeC v).re from le_of_lt hv.2) (hz v hv.1).1 (hz v hv.1).2
        refine ⟨?_, m.2⟩
        change 0 < (R⁻¹ • _ : ℂ).re
        rw [Complex.smul_re, smul_eq_mul]
        exact mul_pos (by positivity) hv.2
      simpa only [scale] using this
    have cmp := chart true α c (Real.artanh c) θ c R s κ ε Φ Hy z₀ D D' hD hDc oD' cD' DD inter_subset_left c2 hc1 hα hα1 hc hR s0 sR (by linarith)
      hκ (by
        calc κ ≤ C₆ * (ρ₀ * R) := mul_le_mul_of_nonneg_left hμR hC₆.le
          _ = ρ₀ * C₆ * R := by ring
          _ ≤ ε₀ * σ * R := mul_le_mul_of_nonneg_right l4 hR.le
          _ = ε₀ * (σ * R) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (sσ.trans sc) hε₀.le) hε ((hερ.trans l5).trans (mul_le_mul_of_nonneg_left qσ hε₀.le)) a5 a6'
      (le_add_of_nonneg_right (by positivity)) (fun v hv => ⟨(show 0 ≤ (z₀ + s • Jets.planeC v).re from le_of_lt hv.2), le_add_of_nonneg_right (div_nonneg (le_of_lt hv.2) hc.le)⟩) (fun v hv => ?_) jets
    · refine ⟨cmp.1.mono ?_, fun ext => cmp.2 fun _ v hv => ext _ (show 0 ≤ (z₀ + s • Jets.planeC v).re from le_of_lt hv.2) (hz v hv.1).1 (hz v hv.1).2⟩
      have e1 : κ / (s / c) ≤ C₆ / σ * (μ / R) := by
        calc κ / (s / c) ≤ κ / (σ * R) := div_le_div_of_nonneg_left hκ.le (by positivity) (sσ.trans sc)
          _ = _ := by simp only [κ]; field_simp
      have e2 : ε / (s / R) ≤ 1 / σ * ε := (div_le_div_of_nonneg_left hε.le hσ qσ).trans_eq (by ring)
      have p1 : 0 ≤ μ / R := by positivity
      have p2 : 0 ≤ C₆ / σ * ε := by positivity
      have p3 : 0 ≤ 1 / σ * (μ / R) := by positivity
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add e1 e2).trans ?_) hC₃
      calc _ ≤ C₆ / σ * (μ / R) + 1 / σ * ε + (C₆ / σ * ε + 1 / σ * (μ / R)) := by linarith
        _ = _ := by ring
    · -- the collar map stays in the patch and in the interior
      let y := z₀ + s • Jets.planeC v
      have y0 : 0 < y.re := hD0 v hv
      let u : ℂ := s⁻¹ • (Φ y - y)
      have nu : ‖u‖ ≤ 1 / 2 := by
        simp only [u]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ s0]
        refine (move y y0.le).trans ?_
        have : ε ≤ σ / 2 := by linarith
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

theorem stacking_collar_operator_four {rad : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow rad U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) rad)) (hrad : 0 < rad)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ)
    {d : ℝ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ κ ρ₀ K : ℝ, 0 < κ ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ A r₀ : ℝ, 0 < r₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M),
      0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M + 2 → ∀ (j) (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : ℝ → ℝ → ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) →
        (∀ y ∈ ball (0 : Pl) r₀, ‖X y‖ < κ ∧ middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, uncurry B y)) →
        let v := stackGap W (M + 2) a s α i j
        halfInnerData A r₀ τ (s i j) (stackGapSlope (M + 2) a s α i j) β B v → ∀ sign : ℝ, |sign| = 1 →
          StackCollarQuadratic flow ρ₀ K σ C τ (a i j) (stackMiddle a u i j, stackMiddleSlope a u i j) (u (stackSide i sign)) (stackBase a (M + 2) (Real.sqrt τ) (stackSide i sign)) B v sign := by
  obtain ⟨κ₁, hκ₁, cuts⟩ := stacking_cuts hχ hs h1 hW N M hd hβ hβ1
  obtain ⟨t₀, C₁, ht₀, hC₁, centre⟩ := stacking_centre_height_four hW N M hd
  obtain ⟨ρ₀, C₂, ρ₁, K₁, hρ₀, hC₂, hρ₁, hK₁, collar⟩ := tube_collar_four fl hflow hrad hU stackBox_compact stackBox_range hσ
  obtain ⟨re, De, hre, hDe, edgemap⟩ := recentred_edge_map stackBox_compact stackBox_range
  obtain ⟨ru, δu, Du, hru, hδu, -, unif, -⟩ := recentre_uniform one_pos
  obtain ⟨rG₁, rG, G, -, hrG, invG, -⟩ := half_tube_inverse stackBox_compact stackBox_range
  obtain ⟨Ch, hCh, ringh⟩ := stacking_height_ring_four N M hd
  refine ⟨min κ₁ t₀, ρ₁, K₁, lt_min hκ₁ ht₀, hρ₁, hK₁, fun A r₀ hr₀ => ?_⟩
  obtain ⟨Cc, hCc, cuts⟩ := cuts A r₀ hr₀
  have T1 : min r₀ t₀ ≤ t₀ := min_le_right _ _
  have centre := centre (min r₀ t₀) (lt_min hr₀ ht₀) T1
  refine ⟨C₂ * (C₁ + Cc + 1) + 5 / 2 * C₁ + 5 / 2 * (Cc + 1), by positivity, ?_⟩
  filter_upwards [cuts, centre, root_log_small (show 0 < min (min (min (ρ₀ / (Cc + 1)) (1 / (10 * (Cc + 1)))) (min (1 / (C₁ * (De + 1))) (min (ρ₀ / C₁) (1 / (20 * C₁)))))
      (min (min (1 / ((De + 1) * (5 + Cc) ^ 2)) (re / (6 + Cc))) (min (ru / 6) (min (min (δu / 2) (rG / (6 + Ch + C₁))) (ρ₀ / 3)))) by positivity), ringh, self_mem_nhdsWithin] with τ cuts centre small ringh ht
  have ht : 0 < τ := ht
  intro w q z hq hq1 hz sep data α a s u i hi j ψ X B hψ gr v inner sign hsg
  let p : Pl := (stackMiddle a u i j, stackMiddleSlope a u i j)
  have cuts := cuts w q z hq hq1 hz sep data i hi j ψ X B hψ (fun y hy => ⟨(gr y hy).1.trans_le (min_le_left _ _), (gr y hy).2⟩) inner sign hsg
  have smB : ∀ y ∈ ball (0 : Pl) (min r₀ t₀), ContDiffAt ℝ ∞ (uncurry B) y := fun y hy => by
    obtain ⟨⟨k, t, mid⟩, -⟩ := inner
    exact (mid β hβ hβ1).smooth.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) hy))
  obtain ⟨o, ξ, H, -, g3, g2, -, np, np', -, g4, g5, g6, g7⟩ := centre w q z hq hq1 hz sep data i hi j ψ X (uncurry B) hψ
    (fun y hy => ⟨(gr y (ball_subset_ball (min_le_left _ _) hy)).1.trans_le (min_le_right _ _), (gr y (ball_subset_ball (min_le_left _ _) hy)).2⟩) sign hsg
  have g7 := g7 smB
  obtain ⟨P, ⟨a1, -, a3, -, a5, a6, a7⟩, a8⟩ := cuts
  obtain ⟨a7, a9⟩ := a7 rfl
  let ρ := Real.sqrt τ
  let R := 5 / 2 * ρ
  let L := ρ * |Real.log τ|
  let θ := (a i j).toReal
  let T := halfTube (4 / 5) θ
  let Φ := collarMap χ R (cutShift P R fun e => pull (uncurry B) (R • dir e) + sign * v (R • dir e))
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  have eR : R = 5 / 2 * ρ := rfl
  have hR : 0 < R := by positivity
  have R0 := hR.ne'
  obtain ⟨sm, sl, lg⟩ := small
  change ρ ≤ _ at sm
  change L ≤ _ at sl
  change 1 ≤ |Real.log τ| at lg
  have hL : 0 < L := by positivity
  simp only [le_min_iff] at sm sl
  obtain ⟨-, ⟨s1, s2⟩, s3, ⟨s4, s6⟩, s5⟩ := sm
  obtain ⟨⟨⟨l1, l2⟩, l3, l4, l5⟩, -⟩ := sl
  rw [le_div_iff₀ (by positivity)] at s1 s2 s6 l1 l2 l3 l4 l5
  have Lτ : τ * |Real.log τ| = L * ρ := by simp only [L]; rw [← ρ2]; ring
  let ε := (Cc + 1) * L
  have hε : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 10 := by simp only [ε]; linarith
  let μ := C₁ * (τ * |Real.log τ|)
  have hμ : 0 < μ := by positivity
  have eμ : μ = L * C₁ * ρ := by simp only [μ]; rw [Lτ]; ring
  have DL : 0 ≤ L * C₁ * De := by positivity
  have CL : 0 ≤ L * C₁ := by positivity
  have μ1 : μ ≤ ρ := by rw [eμ]; exact mul_le_of_le_one_left hρ.le (by linarith)
  have np : ‖p‖ ≤ μ := np
  have Dp : De * ‖p‖ ≤ ρ := by
    calc De * ‖p‖ ≤ De * μ := mul_le_mul_of_nonneg_left np hDe
      _ = L * C₁ * De * ρ := by rw [eμ]; ring
      _ ≤ ρ := mul_le_of_le_one_left hρ.le (by linarith)
  have s2' : ρ * 6 + ρ * Cc ≤ re := by linarith
  have ρC : 0 ≤ ρ * Cc := by positivity
  have pr : ‖p‖ < re := by linarith
  have a6' (j) (hj : j ≤ 4) (w) (hw : w ∈ side true) : ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side true) w‖ ≤ ε :=
    (a6 j hj w hw).trans (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  have hθ : ((4 / 5 : ℝ), θ) ∈ stackBox := mem_stackBox _
  obtain ⟨E, near⟩ := edgemap _ hθ p pr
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
  let g : ℂ → ℝ := fun w => cutWeight w * (pull (uncurry B) (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
  let f : Pl → ℝ := fun q => g (R⁻¹ • (⟨q.1, q.2⟩ : ℂ))
  have ef (x : ℂ) : pull f x = g (R⁻¹ • x) := rfl
  let Hy : ℂ → ℝ := fun y => H (R⁻¹ • y) * halfLength (4 / 5) θ y
  have lpos {y : ℂ} (hy : y ∈ side true) : 0 < halfLength (4 / 5) θ y := zero_lt_one.trans_le (halfLength_one (by norm_num) (by norm_num) θ hy)
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase (4 / 5) (markPoint (4 / 5) θ y), s)
  have unit_normal {y : ℂ} (hy : y ∈ side true) (s : ℝ) : endpoint (halfPhase (4 / 5) θ y, s) = S y (s * halfLength (4 / 5) θ y) := by
    have := endpoint_length (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1 (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).2 (lpos hy) (s * halfLength (4 / 5) θ y)
    rw [mul_div_cancel_right₀ _ (lpos hy).ne'] at this
    exact this
  -- the points of the surface are not at the pole of the chart
  have nz {y x : ℂ} {t h : ℝ} (mem : (p, ((x, h) : V)) ∈ recentreOpen) (e : T (y, t) = recentre p (x, h)) (hx : 1 / 2 * R < ‖x‖) : T (y, t) ≠ 0 := by
    intro h0
    have h1 := near 0 ⟨⟨le_refl (0 : ℝ), mem_univ _⟩, mem_ball_self hre⟩
    obtain ⟨_, m, hr', _, bT⟩ := tube_bounds_half stackBox_compact stackBox_range
    have T0 : halfTube (4 / 5) θ 0 = 0 := (bT _ hθ).zero
    change ‖recentreBack p (halfTube (4 / 5) θ 0) - 0‖ ≤ _ at h1
    have e0 : recentreBack p 0 = (x, h) := by rw [← h0, e, back_recentre mem]
    rw [T0, e0, sub_zero, norm_zero] at h1
    have h2 := (norm_fst_le ((x, h) : V)).trans h1
    change ‖x‖ ≤ _ at h2
    have : De * (0 ^ 2 + ‖p‖) = De * ‖p‖ := by ring
    rw [this] at h2
    linarith
  have range {x : ℂ} {a b : ℝ} (x1 : a * R < ‖x‖) (x2 : ‖x‖ < b * R) : a < ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ < b := by
    rw [← nscale x, mul_comm R] at x1 x2
    exact ⟨lt_of_mul_lt_mul_right x1 hR.le, lt_of_mul_lt_mul_right x2 hR.le⟩
  have mem_mid {y : ℂ} (y0 : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : R⁻¹ • y ∈ midRing true := ⟨down y0, range y1 y2⟩
  have hs1 : 5 / 2 * (Cc + 1) * (τ * |Real.log τ|) = R * ε := by simp only [ε]; rw [Lτ, eR]; ring
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have k0 : 0 ≤ C₂ * (C₁ + Cc + 1) := by positivity
  -- the plateau
  have plat {e : ℂ} (h6 : ‖e‖ ≤ 6 / 5) : g e = pull (uncurry B) (R • e) + sign * v (R • e) := by simp only [g, cutWeight_one e h6, sub_self, zero_mul, one_mul, add_zero]
  obtain ⟨b1, b2, b3⟩ := collar (4 / 5) (a i j) hθ (by norm_num) R μ ε Φ H hR (by rw [eR]; linarith) hμ (by
      rw [eμ, eR]
      have h1 : L * C₁ * ρ ≤ ρ₀ * ρ := mul_le_mul_of_nonneg_right l4 hρ.le
      have : 0 ≤ ρ₀ * ρ := by positivity
      linarith) hε (by simp only [ε]; linarith) a1 a7 a9 a5 a6' g5 g6 g7
  refine ⟨Φ, f, fun y => R • ξ (R⁻¹ • y), Hy, fun x x0 x1 x2 => ?_, fun outer g₀ G x x0 x1 x2 χ a' k c' => ?_, fun x x0 x1 x2 => ?_, fun y y0 y1 y2 => ?_, fun y y0 y1 y2 => ?_, a1, a7, a3, fun y hy => ?_, fun x x0 hx => ?_, a9, b1, b2, ?_⟩
  · change ‖x‖ ≤ 3 * ρ at x2
    have h6 : ‖R⁻¹ • x‖ ≤ 6 / 5 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (not_le.mp h) hR
      rw [nscale, eR] at this
      linarith
    change _ = pull f x
    rw [ef, plat h6, scale]
    rfl
  · change 2 * ρ ≤ _ at x1
    change _ < 4 * ρ at x2
    obtain ⟨r1, r2⟩ := range (x := x) (a := 1 / 2) (b := 2) (by rw [eR]; linarith) (by rw [eR]; linarith)
    have := (g2 outer g₀ G).2 (R⁻¹ • x) ⟨down x0, r1, r2⟩ (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a' k c' B rfl
    rw [scale] at this
    exact this
  · change 4 * ρ ≤ _ at x1
    change _ < 5 * ρ at x2
    obtain ⟨r1, r2⟩ := range (x := x) (a := 11 / 10) (b := 2) (by rw [eR]; linarith) (by rw [eR]; linarith)
    obtain ⟨⟨y, y0, y1, y2, y3⟩, -⟩ := g3 (R⁻¹ • x) ⟨down x0, r1, r2⟩
    have go : pull f x = o (R⁻¹ • x) := by
      rw [ef]
      have : 8 / 5 ≤ ‖R⁻¹ • x‖ := by
        by_contra h
        have := mul_lt_mul_of_pos_left (not_le.mp h) hR
        rw [nscale, eR] at this
        linarith
      simp only [g, cutWeight_zero _ this, zero_mul, sub_zero, one_mul, zero_add]
    change (p, (R • (R⁻¹ • x), o (R⁻¹ • x))) ∈ recentreOpen at y2
    change T _ = recentre p (R • (R⁻¹ • x), o (R⁻¹ • x)) at y3
    change ‖y - R • (R⁻¹ • x)‖ ≤ _ at y1
    rw [scale] at y1 y2 y3
    rw [← go] at y2 y3
    refine ⟨y, y0, y1, (recentred_graph_space y2 y3 (nz y2 y3 (by rw [eR]; linarith))).trans ((unit_normal y0 _).trans ?_)⟩
    rw [div_mul_cancel₀ _ (lpos y0).ne']
  · obtain ⟨c1, c2, c3, c4, -⟩ := g4 _ (mem_mid y0 y1 y2)
    have e : R • (R⁻¹ • y + ξ (R⁻¹ • y)) = y + R • ξ (R⁻¹ • y) := by rw [smul_add, scale]
    have ge : pull f (y + R • ξ (R⁻¹ • y)) = g (R⁻¹ • y + ξ (R⁻¹ • y)) := by rw [ef, ← e, unscale]
    change (p, (R • (R⁻¹ • y + ξ (R⁻¹ • y)), g (R⁻¹ • y + ξ (R⁻¹ • y)))) ∈ recentreOpen at c2
    change T (R • (R⁻¹ • y), _) = recentre p (R • (R⁻¹ • y + ξ (R⁻¹ • y)), g (R⁻¹ • y + ξ (R⁻¹ • y))) at c4
    have big : 1 / 2 * R < ‖y + R • ξ (R⁻¹ • y)‖ := by
      rw [← e, norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
      exact mul_lt_mul_of_pos_left c1.2.1 hR
    rw [← ge, e] at c2 c4
    rw [scale] at c4
    refine ⟨by rw [← e]; exact up c1.1, ?_, (recentred_graph_space c2 c4 (nz c2 c4 big)).trans (unit_normal y0 _)⟩
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    calc R * ‖ξ (R⁻¹ • y)‖ ≤ R * (C₁ * L) := mul_le_mul_of_nonneg_left c3 hR.le
      _ = 5 / 2 * C₁ * (τ * |Real.log τ|) := by rw [Lτ, eR]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) T0
  · -- beyond the collar the height is the one of the sheet
    have y1' : 13 / 20 * R < ‖y‖ := by linarith
    obtain ⟨c1, c2, c3, c4, -⟩ := g4 _ (mem_mid y0 y1' y2)
    let w' := w
    set w := R⁻¹ • y with hw
    have w0 : R • w = y := scale y
    have nw : 33 / 20 ≤ ‖w‖ := by
      have h1 := nscale y
      rw [← h1, mul_comm R] at y1
      exact le_of_mul_le_mul_right y1 hR
    have nξ : ‖ξ w‖ ≤ 1 / 20 := c3.trans (by change C₁ * L ≤ _; linarith)
    have nX : 8 / 5 ≤ ‖w + ξ w‖ := by
      have := norm_sub_norm_le w (-ξ w)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    obtain ⟨⟨y', y'0, y'1, y'2, y'3⟩, -⟩ := g3 (w + ξ w) ⟨c1.1, by change 11 / 10 < _; linarith, c1.2.2⟩
    have go : g (w + ξ w) = o (w + ξ w) := by simp only [g, cutWeight_zero _ nX, zero_mul, sub_zero, one_mul, zero_add]
    change T (R • w, H w) = recentre p (R • (w + ξ w), g (w + ξ w)) at c4
    change T (y', _) = recentre p (R • (w + ξ w), o (w + ξ w)) at y'3
    change ‖y' - R • (w + ξ w)‖ ≤ R / 10 at y'1
    have eT : T (R • w, H w) = T (y', u (stackSide i sign) (cylinderPoint T₀ (markPoint (4 / 5) θ y')) / halfLength (4 / 5) θ y') := by rw [c4, y'3, go]
    have nRX : ‖R • (w + ξ w)‖ = R * ‖w + ξ w‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
    have X2 : ‖w + ξ w‖ < 37 / 20 + 1 / 20 := by
      have h1 : ‖w‖ < 37 / 20 := (range y1' y2).2
      exact (norm_add_le _ _).trans_lt (by linarith)
    have ny1 : ‖y'‖ < 2 * R := by
      have h1 := norm_sub_norm_le y' (R • (w + ξ w))
      rw [nRX] at h1
      have h2 : R * ‖w + ξ w‖ < R * (37 / 20 + 1 / 20) := mul_lt_mul_of_pos_left X2 hR
      linarith
    have ny2 : 3 / 2 * R ≤ ‖y'‖ := by
      have h1 := norm_sub_norm_le (R • (w + ξ w)) y'
      rw [nRX, norm_sub_rev] at h1
      have h2 : R * (8 / 5) ≤ R * ‖w + ξ w‖ := mul_le_mul_of_nonneg_left nX hR.le
      linarith
    have L1 : L ≤ 1 := by
      have : 0 ≤ L * Cc := by positivity
      linarith
    have sd : stackSide i sign = i ∨ stackSide i sign = i + 1 := by unfold stackSide; split_ifs <;> simp
    have bF : |u (stackSide i sign) (cylinderPoint T₀ (markPoint (4 / 5) θ y')) / halfLength (4 / 5) θ y'| ≤ Ch * ρ := by
      have h1 := (ringh w' q z hq hq1 hz sep data i hi j _ sd R (by change ρ / 4 ≤ R; linarith) (by change R ≤ 8 * ρ; linarith)).2.2 0 (by norm_num) (R⁻¹ • y')
        ⟨down y'0, range (a := 1 / 2) (b := 2) (by linarith) ny1⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      simp only [scale] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCh.le)
      rw [Lτ]
      exact mul_le_of_le_one_left hρ.le L1
    have p1 : 0 ≤ ρ * Ch := by positivity
    have p2 : 0 ≤ ρ * C₁ := by positivity
    have m1 : ((y', u (stackSide i sign) (cylinderPoint T₀ (markPoint (4 / 5) θ y')) / halfLength (4 / 5) θ y') : V) ∈ tube true rG :=
      ⟨⟨y'0, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by change ‖y'‖ < _; linarith) (by change |_| < _; linarith))⟩
    have bH : |H w| ≤ C₁ * ρ := by
      have h1 := g6 0 (by norm_num) w (mem_mid y0 y1' y2)
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
      rw [Lτ]
      exact mul_le_of_le_one_left hρ.le L1
    have m2 : ((R • w, H w) : V) ∈ tube true rG :=
      ⟨⟨by rw [w0]; exact y0, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by change ‖R • w‖ < _; rw [w0]; linarith) (by change |_| < _; linarith))⟩
    have inj := ((invG _ hθ).left _ m2).2.1
    change G _ (T (R • w, H w)) = _ at inj
    rw [eT] at inj
    have inj := inj.symm.trans ((invG _ hθ).left _ m1).2.1
    have i1 : R • w = y' := congrArg Prod.fst inj
    have i2 := congrArg Prod.snd inj
    change H w = _ at i2
    rw [← i1, w0] at i2
    change H w * halfLength (4 / 5) θ y = _
    rw [i2, div_mul_cancel₀ _ (lpos y0).ne']
  · refine (move y hy).trans ?_
    rw [← hs1]
    exact mul_le_mul_of_nonneg_right (by linarith) T0
  · -- the cut
    change ‖x‖ = R at hx
    let e : ℂ := R⁻¹ • x
    have ne : ‖e‖ = 1 := by simp only [e]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hx, inv_mul_cancel₀ R0]
    have ex : R • e = x := scale x
    obtain ⟨t, t1, t2⟩ := a8 e (down x0) ne
    change |t| ≤ Cc * ρ at t1
    have t3 := recentred_tube (p := p) (x := R • e) t2
    change T (Φ (R • e), t) = recentre p (R • e, pull (uncurry B) (R • e) + sign * v (R • e)) at t3
    rw [← plat (by rw [ne]; norm_num), ex] at t3
    have Φ0 : Φ x ∈ side true := a1.mapsTo x0
    have Rε : R * ε ≤ 1 / 10 * R := (mul_le_mul_of_nonneg_left ε1 hR.le).trans_eq (mul_comm _ _)
    have mv := (move x x0).trans Rε
    have u1 := norm_sub_norm_le x (Φ x)
    have u2 := norm_sub_norm_le (Φ x) x
    rw [norm_sub_rev] at u1
    have mp : R⁻¹ • Φ x ∈ midRing true := mem_mid Φ0 (by linarith) (by linarith)
    have ge : |g e| ≤ ρ := by
      rw [plat (by rw [ne]; norm_num)]
      exact (np' e ⟨down x0, by rw [ne]; norm_num, by rw [ne]; norm_num⟩).trans μ1
    -- the height of the cut
    have tb : |t| ≤ 7 * ρ := by
      have n1 : ‖((Φ x, t) : V)‖ ≤ (5 + Cc) * ρ := max_le (by change ‖Φ x‖ ≤ _; linarith) (by change |t| ≤ _; linarith)
      have m1 : ((Φ x, t) : V) ∈ tube true re := ⟨⟨Φ0, mem_univ _⟩, mem_ball_zero_iff.mpr (n1.trans_lt (by linarith))⟩
      have m2 := (unif p (np.trans (μ1.trans (by linarith))) (x, g e) (mem_ball_zero_iff.mpr (max_lt (by change ‖x‖ < _; linarith) (by change |g e| < _; linarith)))).1
      have h1 := near _ m1
      change ‖recentreBack p (T (Φ x, t)) - _‖ ≤ _ at h1
      rw [t3, back_recentre m2] at h1
      have h2 := (norm_snd_le _).trans h1
      change |g e - t| ≤ _ at h2
      have h3 : De * ‖((Φ x, t) : V)‖ ^ 2 ≤ ρ := by
        calc De * ‖((Φ x, t) : V)‖ ^ 2 ≤ (De + 1) * ((5 + Cc) * ρ) ^ 2 := mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) n1 2) (by positivity) (by positivity)
          _ = ρ * ((De + 1) * (5 + Cc) ^ 2) * ρ := by ring
          _ ≤ ρ := mul_le_of_le_one_left hρ.le s1
      rw [mul_add] at h2
      have h4 := abs_sub_abs_le_abs_sub t (g e)
      rw [abs_sub_comm] at h4
      linarith
    obtain ⟨-, -, -, -, uni⟩ := g4 _ mp
    have clo : ‖e - R⁻¹ • Φ x‖ ≤ 1 / 10 := by
      have e1 : e - R⁻¹ • Φ x = -(R⁻¹ • (Φ x - x)) := by simp only [e]; rw [smul_sub]; abel
      rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
      linarith
    obtain ⟨-, sH⟩ := uni e (down x0) clo t tb (by
      change T (R • (R⁻¹ • Φ x), t) = recentre p (R • e, g e)
      rw [scale, ex]; exact t3)
    have e2 : stackFrame (a i j) p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) =
        stackFrame (a i j) p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) (x.re, x.im))) := by
      rw [graphPoint_congr (f := f) (g := articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) (x := (x.re, x.im)) (by
        change g e = _
        rw [plat (by rw [ne]; norm_num), ex]; rfl)]
    refine e2.trans ?_
    change _ = S (Φ x) (H (R⁻¹ • Φ x) * halfLength (4 / 5) θ (Φ x))
    rw [← sH, ← unit_normal Φ0]
    rw [← ex]
    exact t2
  · intro α' s' z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    refine ⟨(b3 α' s' z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).1.mono ?_, (b3 α' s' z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).2⟩
    have e1 : μ / R ≤ C₁ * L := by
      rw [div_le_iff₀ hR, eμ, eR]
      have : 0 ≤ L * C₁ * ρ := by positivity
      linarith
    calc C₂ * (μ / R + ε) ≤ C₂ * (C₁ * L + (Cc + 1) * L) := mul_le_mul_of_nonneg_left (add_le_add e1 le_rfl) hC₂
      _ = C₂ * (C₁ + Cc + 1) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 5 / 2 * C₁ + 5 / 2 * (Cc + 1) by positivity]) hL.le


end Steklov.Realization.Nonlinear
