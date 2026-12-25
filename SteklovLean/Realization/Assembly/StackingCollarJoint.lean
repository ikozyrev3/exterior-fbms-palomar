module

public import SteklovLean.Realization.Assembly.StackingChartForce
public import SteklovLean.Realization.Nonlinear.StackingCollar
public import SteklovLean.Realization.Nonlinear.StackingSheetNonlinear

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The collars of the stackings: the explicit form with the quadratic estimate

`stacking_collar_explicit` gives the chart of a collar by a formula, `stacking_collar_operator_four` gives the quadratic estimate of lem:nonlinear
for a chart without a formula. Here both hold for one chart. The proof is that of `stacking_collar_operator_four`, with the first clause of `stacking_collar_explicit`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
open Steklov.Realization.Analytic.Jets Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The quadratic estimate and the regularity at the edge of the chart given by the collar map `Φ` and the height `H`. -/
def StackCollarSquare (flow : Phase × ℝ → Phase) (ρ₀ K σ τ : ℝ) (θ : Real.Angle) (Φ : ℂ → ℂ) (H : ℂ → ℝ) : Prop :=
  let c : ℝ := 4 / 5
  let R := 5 / 2 * Real.sqrt τ
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (markPoint c θ.toReal y), s)
  (∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → ContDiffWithinAt ℝ 2 (fun y => S (Φ y) (H (Φ y))) (side true) y) ∧
  ∀ (α s : ℝ) (z₀ : ℂ) (D : Set Pl), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → 0 ≤ z₀.re → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
    (∀ v ∈ D, 0 < (z₀ + s • Jets.planeC v).re) →
    (∀ v ∈ ball (0 : Pl) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
    (∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 1 ≤ ‖S y (H y)‖) →
      QuadraticOn flow α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) ρ₀ K D fun v => S (Φ (z₀ + s • Jets.planeC v)) (H (Φ (z₀ + s • Jets.planeC v)))

/-- **The collars of the stacking: explicit form and quadratic estimate for one chart.** -/
theorem stacking_collar_explicit_quadratic {rad : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow rad U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) rad)) (hrad : 0 < rad)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ)
    {d : ℝ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ κ ρ₁ K₁ : ℝ, 0 < κ ∧ 0 < ρ₁ ∧ 0 ≤ K₁ ∧ ∀ A r₀ : ℝ, 0 < r₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M),
      0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M + 2 → ∀ (j) (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : ℝ → ℝ → ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) →
        (∀ y ∈ ball (0 : Pl) r₀, ‖X y‖ < κ ∧ middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, uncurry B y)) →
        let v := stackGap W (M + 2) a s α i j
        halfInnerData A r₀ τ (s i j) (stackGapSlope (M + 2) a s α i j) β B v → ∀ sign : ℝ, |sign| = 1 →
          ∃ (Φ : ℂ → ℂ) (f : Pl → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ), StackCollarForm χ C τ (a i j) (stackMiddle a u i j, stackMiddleSlope a u i j) f ξ Φ H ∧
            StackCollarData σ C τ (a i j) (stackMiddle a u i j, stackMiddleSlope a u i j) (u (stackSide i sign)) (stackBase a (M + 2) (Real.sqrt τ) (stackSide i sign)) B v sign Φ f ξ H ∧
            StackCollarSquare flow ρ₁ K₁ σ τ (a i j) Φ H := by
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
  have formula (y : ℂ) (hy : y ≠ 0) : Φ y = y + χ (‖y‖ / R) • (Φ (R • dir y) - R • dir y) := by
    have n1 : ‖R • dir y‖ = R := by rw [norm_smul, norm_dir hy, mul_one, Real.norm_of_nonneg hR.le]
    have n2 : dir (R • dir y) = dir y := by
      change ‖R • dir y‖⁻¹ • (R • dir y) = dir y
      rw [n1, smul_smul, inv_mul_cancel₀ R0, one_smul]
    simp only [Φ, Collar.collarMap, n1, n2, div_self R0, h1, one_smul, add_sub_cancel_left]
  have boundH (y : ℂ) (y0 : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : |H (R⁻¹ • y)| ≤ (C₂ * (C₁ + Cc + 1) + 5 / 2 * C₁ + 5 / 2 * (Cc + 1)) * (τ * |Real.log τ|) := by
    have h0 := g6 0 (by norm_num) _ (mem_mid y0 y1 y2)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) T0)
  have ring₁ (y : ℂ) (y0 : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : (p, ((y + R • ξ (R⁻¹ • y), pull f (y + R • ξ (R⁻¹ • y))) : V)) ∈ recentreOpen ∧
      T (y, H (R⁻¹ • y)) = recentre p (y + R • ξ (R⁻¹ • y), pull f (y + R • ξ (R⁻¹ • y))) ∧ ContDiffWithinAt ℝ 3 (fun y => H (R⁻¹ • y)) (side true) y ∧
      ∀ x ∈ side true, ‖x - y‖ ≤ R / 10 → ∀ h : ℝ, |h| ≤ 7 * ρ → T (y, h) = recentre p (x, pull f x) → x = y + R • ξ (R⁻¹ • y) ∧ h = H (R⁻¹ • y) := by
    obtain ⟨-, c2, -, c4, uni⟩ := g4 _ (mem_mid y0 y1 y2)
    have e : R • (R⁻¹ • y + ξ (R⁻¹ • y)) = y + R • ξ (R⁻¹ • y) := by rw [smul_add, scale]
    have ge : pull f (y + R • ξ (R⁻¹ • y)) = g (R⁻¹ • y + ξ (R⁻¹ • y)) := by rw [ef, ← e, unscale]
    change (p, (R • (R⁻¹ • y + ξ (R⁻¹ • y)), g (R⁻¹ • y + ξ (R⁻¹ • y)))) ∈ recentreOpen at c2
    change T (R • (R⁻¹ • y), _) = recentre p (R • (R⁻¹ • y + ξ (R⁻¹ • y)), g (R⁻¹ • y + ξ (R⁻¹ • y))) at c4
    rw [← ge, e] at c2 c4
    rw [scale] at c4
    refine ⟨c2, c4, ?_, fun x x0 x1 h h1 h2 => ?_⟩
    · have c : ContDiffWithinAt ℝ 3 H (side true) (R⁻¹ • y) := by
        have o : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        have m := mem_mid y0 y1 y2
        exact (contDiffWithinAt_inter (o.mem_nhds m.2)).mp ((g5 _ m).of_le (by norm_num))
      exact ContDiffWithinAt.comp y (g := H) (f := fun y : ℂ => R⁻¹ • y) c (contDiffAt_id.const_smul _).contDiffWithinAt fun y hy => down hy
    · obtain ⟨e1, e2⟩ := uni (R⁻¹ • x) (down x0) (by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]; linarith) h h1 (by
        change T (R • (R⁻¹ • y), h) = recentre p (R • (R⁻¹ • x), g (R⁻¹ • x))
        rw [scale, scale]; exact h2)
      exact ⟨by rw [← e, ← e1, scale], e2⟩
  have cut₁ (x : ℂ) (x0 : x ∈ side true) (hx : ‖x‖ = R) : (p, ((x, pull f x) : V)) ∈ recentreOpen ∧ T (Φ x, H (R⁻¹ • Φ x)) = recentre p (x, pull f x) := by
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
    have m2 := (unif p (np.trans (μ1.trans (by linarith))) (x, g e) (mem_ball_zero_iff.mpr (max_lt (by change ‖x‖ < _; linarith) (by change |g e| < _; linarith)))).1
    rw [← sH, ef]
    exact ⟨m2, t3⟩
  refine ⟨Φ, f, fun y => R • ξ (R⁻¹ • y), Hy, ⟨fun y => H (R⁻¹ • y), fun y hy => (unit_normal hy _).symm, formula, fun y y0 y1 y2 => ⟨boundH y y0 y1 y2, ring₁ y y0 y1 y2⟩, cut₁⟩, ⟨fun x x0 x1 x2 => ?_, fun outer g₀ G x x0 x1 x2 χ a' k c' => ?_, fun x x0 x1 x2 => ?_, fun y y0 y1 y2 => ?_, fun y y0 y1 y2 => ?_, a1, a7, a3, fun y hy => ?_, fun x x0 hx => ?_, a9, b1, fun y h0 h1 h2 => (b2 y h0 h1 h2).1, ?_⟩, fun y h0 h1 h2 => (b2 y h0 h1 h2).2,
    fun α' s' z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => (b3 α' s' z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).2⟩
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
    have eT : T (R • w, H w) = T (y', u (stackSide i sign) (StackOuter.cylinderPoint T₀ (markPoint (4 / 5) θ y')) / halfLength (4 / 5) θ y') := by rw [c4, y'3, go]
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
    have bF : |u (stackSide i sign) (StackOuter.cylinderPoint T₀ (markPoint (4 / 5) θ y')) / halfLength (4 / 5) θ y'| ≤ Ch * ρ := by
      have h1 := (ringh w' q z hq hq1 hz sep data i hi j _ sd R (by change ρ / 4 ≤ R; linarith) (by change R ≤ 8 * ρ; linarith)).2.2 0 (by norm_num) (R⁻¹ • y')
        ⟨down y'0, range (a := 1 / 2) (b := 2) (by linarith) ny1⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      simp only [scale] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCh.le)
      rw [Lτ]
      exact mul_le_of_le_one_left hρ.le L1
    have p1 : 0 ≤ ρ * Ch := by positivity
    have p2 : 0 ≤ ρ * C₁ := by positivity
    have m1 : ((y', u (stackSide i sign) (StackOuter.cylinderPoint T₀ (markPoint (4 / 5) θ y')) / halfLength (4 / 5) θ y') : V) ∈ tube true rG :=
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
    refine (b3 α' s' z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).1.mono ?_
    have e1 : μ / R ≤ C₁ * L := by
      rw [div_le_iff₀ hR, eμ, eR]
      have : 0 ≤ L * C₁ * ρ := by positivity
      linarith
    calc C₂ * (μ / R + ε) ≤ C₂ * (C₁ * L + (Cc + 1) * L) := mul_le_mul_of_nonneg_left (add_le_add e1 le_rfl) hC₂
      _ = C₂ * (C₁ + Cc + 1) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 5 / 2 * C₁ + 5 / 2 * (Cc + 1) by positivity]) hL.le

/-- **The charts of the collars: `stacking_collar_charts` with the quadratic estimate for the same chart.** `κ`, `ρ₁`, `K₁` do not depend on the data `A`, `r₀` of the bridges. -/
theorem stacking_collar_charts_quadratic {rad : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow rad U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) rad)) (hrad : 0 < rad)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ κ ρ₁ K₁ : ℝ, 0 < κ ∧ 0 < ρ₁ ∧ 0 ≤ K₁ ∧ ∀ κ' A r₀ : ℝ, κ' ≤ κ → 0 < r₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 → goodHeights v q τ d z →
      ∀ i, 0 < i ∧ i < m + 2 → ∀ (j : Fin (stackingHeightSourceCount n i)) (B : ℝ → ℝ → ℝ), bridgeGraph W κ' d r₀ A β v q τ z i j B → ∀ sign : ℝ, |sign| = 1 →
        ∃ Z : ℂ → ExteriorAmbient, IsCollarGraph W C v q τ z i j sign B Z ∧ ∀ outer : ℝ → Pl → ℝ, IsOuterGraph v q τ z i j sign (outer sign) →
          IsStackCollarChart (2 * C) τ (stackingPhysicalAngle n m v z i j) (heightCentre v q τ z i j) (heightSheets v q τ z (stackSide i sign)) B (heightGap W v q τ z i j) outer sign Z ∧
          CollarPiece (1 / 20) C τ (stackingPhysicalAngle n m v z i j).toReal (heightSheets v q τ z (stackSide i sign)) Z ∧
          ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) T₀ (4 / 5) T₀ (4 / 5) (5 / 2 * Real.sqrt τ) Z ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) Z := by
  obtain ⟨κ, ρ₁, K₁, hκ, hρ₁, hK₁, H⟩ := stacking_collar_explicit_quadratic fl hflow hrad hU cutBump.contDiff cutBump_range (cutBump.one_of_mem_closedBall (mem_closedBall_self cutBump.rIn_pos.le)) hW n m hd hβ hβ1 (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨κ, ρ₁, K₁, hκ, hρ₁, hK₁, fun κ' A r₀ hκ' hr₀ => ?_⟩
  obtain ⟨C, hC, H⟩ := H A r₀ hr₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [H, root_log_small (show 0 < 1 / (10 * C) by positivity), self_mem_nhdsWithin] with τ H sml ht v q z hq hq1 good i hi j B hB sign hsg
  change 0 < τ at ht
  obtain ⟨g1, g2, g3⟩ := good
  obtain ⟨⟨ψ, X, ⟨-, hψ⟩, gr, -⟩, inner⟩ := hB
  obtain ⟨Φ, f, ξ, H, F, D, Q1, Q2⟩ := H v q z hq hq1 g1 g2 g3 i hi j ψ X B hψ (fun y hy => ⟨(gr y hy).1.trans_le hκ', (gr y hy).2⟩) inner sign hsg
  have small : C * (Real.sqrt τ * |Real.log τ|) ≤ 1 / 10 := by
    have := sml.2.1
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨fun y => endpoint (normalPhase (4 / 5) (markPoint (4 / 5) (stackingPhysicalAngle n m v z i j).toReal (Φ y)), H (Φ y)), ⟨Φ, f, ξ, H, F, D, fun _ => rfl⟩, fun outer ho => ?_⟩
  obtain ⟨g₀, G⟩ := ho
  obtain ⟨b1, b2, b3, bξ, b4, b5, -, b7, b8, b9, -, -, b12, b13⟩ := D
  let R := 5 / 2 * Real.sqrt τ
  have hq' : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := by positivity
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have sm : C * (τ * |Real.log τ|) ≤ R / 20 := by
    calc C * (τ * |Real.log τ|) = C * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by linear_combination (-C * |Real.log τ|) * Real.mul_self_sqrt ht.le
      _ ≤ 1 / 10 * Real.sqrt τ := mul_le_mul_of_nonneg_right small hq'.le
      _ ≤ R / 20 := by rw [eR]; linarith
  have nn (x : ℝ) (h : T₀ ≤ T₀ + x / (4 / 5)) : 0 ≤ x := by
    have := mul_nonneg (show 0 ≤ x / (4 / 5) by linarith) (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    linarith
  have pp (x : ℝ) (h : T₀ < T₀ + x / (4 / 5)) : 0 < x := by
    have := mul_pos (show 0 < x / (4 / 5) by linarith) (show (0 : ℝ) < 4 / 5 by norm_num)
    linarith
  have ext : ∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 1 ≤ ‖endpoint (normalPhase (4 / 5) (markPoint (4 / 5) (stackingPhysicalAngle n m v z i j).toReal y), H y)‖ := fun y y0 y1 y2 => by
    obtain ⟨q1, -, q3⟩ := bξ y y0 y1 y2
    dsimp only at q3
    rw [← q3, LinearIsometryEquiv.norm_map]
    exact sphereChart_exterior (by rw [vertical_first]; exact q1)
  refine ⟨⟨f, fun y => Φ y + ξ (Φ y), b1, b2 outer g₀ G, b3, fun y y0 y1 y2 => ?_, fun x x0 x1 => (b9 x x0 x1).symm⟩, ⟨⟨fun y y0 y1 y2 => ?_, b12⟩, b13⟩, fun α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      Q2 α s z₀ D h1 h2 h3 h4 (nn _ h5) h6 h7 h8 (fun v hv => pp _ (h9 v hv)) h10 ext, Q1⟩
  · have hy := (b8 y y0).trans sm
    have l1 := norm_sub_norm_le y (Φ y)
    have l2 := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at l1
    obtain ⟨q1, q2, q3⟩ := bξ (Φ y) (b5.mapsTo y0) (by linarith only [y1, l1, hy, eR, hR]) (by linarith only [y2, l2, hy, eR, hR])
    refine ⟨q1, ?_, q3.symm⟩
    calc ‖Φ y + ξ (Φ y) - y‖ = ‖(Φ y - y) + ξ (Φ y)‖ := by congr 1; ring
      _ ≤ C * (τ * |Real.log τ|) + C * (τ * |Real.log τ|) := (norm_add_le _ _).trans (add_le_add (b8 y y0) q2)
      _ = 2 * C * (τ * |Real.log τ|) := by ring
  · have e : Φ y = y := b7 y fun h => by
      have h2 : ‖y‖ ≤ 3 / 2 * R := h.2
      have h3 : 33 / 20 * R ≤ ‖y‖ := y1
      linarith
    have hy : T₀ ≤ (markPoint (4 / 5) (stackingPhysicalAngle n m v z i j).toReal y).1 := by
      change T₀ ≤ T₀ + y.re / (4 / 5)
      have : 0 ≤ y.re := y0
      linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    dsimp only
    rw [e, b4 y y0 y1 y2, StackOuter.outerSheet_lift (heightSheets v q τ z (stackSide i sign)) (fun x => heightSheets v q τ z (stackSide i sign) (StackOuter.cylinderPoint T₀ x)) hy rfl]
    rfl


end SteklovLean.Realization.Assembly
