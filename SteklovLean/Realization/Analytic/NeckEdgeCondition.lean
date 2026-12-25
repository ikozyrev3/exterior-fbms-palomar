module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.NeckMaps

@[expose] public section

/-! **The edges of the half necks of the doubling.** Near the ends of the half necks the coefficients of the auxiliary conormal are, near `φ = ±π/2`, a function with derivative `0` at the edge and a function with value `0` there
(`HasNeckEdges`), because the surface meets the sphere orthogonally. The proof is that of the edge condition in `half_neck_maps_family`; here the condition is stated for the chart itself, for its use in lem:continuity. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter Holder Neck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- The coefficients of the conormal of the chart `Y` at the cut `σ = t` near the two edges. -/
def HasNeckEdges (a : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) (t : ℝ) : Prop :=
  ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ K1 K2 : ℝ → ℝ, HasDerivAt K1 0 (e * (Real.pi / 2)) ∧ K2 (e * (Real.pi / 2)) = 0 ∧ (∃ d, HasDerivAt K2 d (e * (Real.pi / 2))) ∧
    ∀ᶠ φ in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] (e * (Real.pi / 2)),
      a * Real.cosh t * (1 / articleAuxiliaryRadialOmegaAmbient (Y (t, φ)) * con1 (entries (jetOf Y) 0 (t, φ))) = K1 φ ∧
      a * Real.cosh t * (1 / articleAuxiliaryRadialOmegaAmbient (Y (t, φ)) * con2 (entries (jetOf Y) 0 (t, φ))) = K2 φ

theorem neck_edges {χ ψ : ℝ → ℝ} {S a k b c : ℝ} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (hψ : ∀ x, -(1 / 2) ≤ x → ψ x = 1) (ha : 0 < a) (hS1 : 1 ≤ S) (t : Icc (-S) S) (ht1 : S - 1 / 2 < |t.1|)
    (hN : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ᶠ y in 𝓝 (e * (a * Real.cosh t.1)), edgeNeumann (fun v => I (SignType.sign t.1) ⟨v.1, v.2⟩) y)
    (hsm : ∀ e : ℝ, e = 1 ∨ e = -1 → (a * Real.cosh t.1) ^ 2 + I (SignType.sign t.1) ⟨0, e * (a * Real.cosh t.1)⟩ ^ 2 < 1 / 16) : HasNeckEdges a (neckPiece true χ ψ S a k b c B I) t.1 := by
  have t0 : t.1 ≠ 0 := fun e => by rw [e, abs_zero] at ht1; linarith
  -- the surface near the cut
  have loc (φ : ℝ) : neckPiece true χ ψ S a k b c B I =ᶠ[𝓝 (t.1, φ)] fun q => sphereChart (polarGraph a (fun v => I (SignType.sign t.1) ⟨v.1, v.2⟩) q) := by
    have o1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), S - 1 / 2 < |q.1| := (continuous_abs.comp continuous_fst).continuousAt.eventually (lt_mem_nhds ht1)
    have o2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), SignType.sign q.1 = SignType.sign t.1 := by
      rcases lt_or_gt_of_ne t0 with s | s
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), q.1 < 0 := continuous_fst.continuousAt.eventually (gt_mem_nhds s)
        filter_upwards [this] with q hq
        rw [sign_neg hq, sign_neg s]
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), 0 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds s)
        filter_upwards [this] with q hq
        rw [sign_pos hq, sign_pos s]
    filter_upwards [o1, o2] with q q1 q2
    have z : endShift true χ ψ S a k b c q = 0 := by
      simp only [endShift, hψ _ (by linarith : -(1 / 2) ≤ |q.1| - S), sub_self, zero_mul]; rfl
    have rc : ringC a q = ⟨a * Real.cosh q.1 * Real.cos q.2, a * Real.cosh q.1 * Real.sin q.2⟩ := by simp only [ringC, mul_assoc]
    simp only [neckPiece, ite_eq_right (not_le.mpr (by linarith : S - 1 < |q.1|)), z, add_zero, q2, ringSurface, rc, polarGraph, ite_true]
  exact fun e he => edge_trace ha t0 he (hN e he) (hsm e he) 0 fun φ _ => loc φ

theorem half_neck_edges {χ ψ : ℝ → ℝ} {S a k c ρ : ℝ} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ} {outer : ℝ → ℝ × ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) (ha : 0 < a) (haρ : a ≤ ρ) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * ρ)
    (hN : ∀ sign y : ℝ, ρ < |y| → |y| < 4 * ρ → edgeNeumann (fun x => uncurry B x + sign * gapPlane v x) y) {L : ℝ} (hL : ∀ y : ℝ, |y| = 5 / 2 * ρ → |B 0 y| ≤ L * ρ ∧ |v ⟨0, y⟩| ≤ L * ρ)
    (hsm : (5 / 2 * ρ) ^ 2 + (2 * L * ρ) ^ 2 < 1 / 16) (t : Icc (-S) S) (ht : |t.1| = S) :
    HasNeckEdges a (neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c ρ B (gapPlane v) outer sign (x.re, x.im)) t.1 := by
  have hρ : 0 < ρ := ha.trans_le haρ
  have ct : a * Real.cosh t.1 = 5 / 2 * ρ := by rw [← Real.cosh_abs, ht, hcut]
  have ey (e : ℝ) (he : e = 1 ∨ e = -1) : |e * (a * Real.cosh t.1)| = 5 / 2 * ρ := by
    rw [ct, abs_mul, abs_of_pos (by positivity : 0 < 5 / 2 * ρ)]
    rcases he with rfl | rfl <;> simp
  refine neck_edges h1 ha (long_neck ha hS hcut haρ) t (by rw [ht]; linarith) (fun e he => ?_) fun e he => ?_
  · exact (interpolant_edge hρ χ a k c B (gapPlane v) outer _ (hN _) (ey e he)).1
  · have e1 := (interpolant_edge hρ χ a k c B (gapPlane v) outer (SignType.sign t.1 : ℝ) (hN _) (ey e he)).2
    change (a * Real.cosh t.1) ^ 2 + interpolant χ a k c ρ B (gapPlane v) outer (SignType.sign t.1 : ℝ) (0, e * (a * Real.cosh t.1)) ^ 2 < 1 / 16
    obtain ⟨b1, b2⟩ := hL _ (ey e he)
    have sg : |(SignType.sign t.1 : ℝ)| ≤ 1 := by rcases lt_trichotomy t.1 0 with s | s | s <;> simp [s]
    have b3 : |interpolant χ a k c ρ B (gapPlane v) outer (SignType.sign t.1 : ℝ) (0, e * (a * Real.cosh t.1))| ≤ 2 * L * ρ := by
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have b4 : |(SignType.sign t.1 : ℝ)| * |gapPlane v (0, e * (a * Real.cosh t.1))| ≤ 1 * (L * ρ) := mul_le_mul sg b2 (abs_nonneg _) zero_le_one
      have b5 : |uncurry B (0, e * (a * Real.cosh t.1))| ≤ L * ρ := b1
      linarith
    have b6 := sq_le_sq' (by linarith [abs_le.mp b3]) (abs_le.mp b3).2
    rw [ct] at b6 ⊢
    linarith

theorem half_neck_edges_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) (χ : ℝ → ℝ) {ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1)
    (α K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        ∀ (S : ℝ) (hS : 0 < S), a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ t : Icc (-S) S, |t.1| = S →
          HasNeckEdges a (neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) t.1 := by
  obtain ⟨ε, hε, neu⟩ := Collar.doubling_plateau_neumann U W
  have gp := DF.pos
  let K₁ := max 1 K'
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  filter_upwards [DF.waist, DF.above, DF.shells, waist_eventually gp (eventually_gap_size hK₁), waist_eventually gp (root_log_small (lt_min hε (lt_min (inv_pos.mpr hK₁) (by norm_num : (0 : ℝ) < 1 / 100)))),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d waist above shells size small hd hd1 A v₀ hA u τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have hsep := shells A v₀ hA
  obtain ⟨sm1, sm2⟩ := le_min_iff.mp (small _ hv).1
  obtain ⟨sm2, sm3⟩ := le_min_iff.mp sm2
  change Real.sqrt τ ≤ _ at sm1 sm2 sm3
  intro j B v hdata outer a k c S hS hcut t htS
  have hN := fun sign y => neu d hd hd1 τ ht sm1 A hp hsep α K' j B v hdata sign y
  obtain ⟨hp', hτa, haτ, hβ, _, _, _, _, _, hgap, ⟨_, hB⟩, _⟩ := hdata
  have haK : a ≤ K₁ * τ := haτ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  have haρ : a ≤ Real.sqrt τ := by
    have e : K₁ * τ = K₁ * Real.sqrt τ * Real.sqrt τ := by rw [mul_assoc, Real.mul_self_sqrt ht.le]
    have e2 : K₁ * Real.sqrt τ ≤ 1 := (mul_le_mul_of_nonneg_left sm2 hK₁.le).trans_eq (mul_inv_cancel₀ hK₁.ne')
    nlinarith
  have hsz := size _ hv a c α v hp' haK (hβ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp'.le)) (halfGapEstimate_mono (le_max_right _ _) hp' hgap)
  refine half_neck_edges h1 hp' haρ hS hcut hN (L := 5) (fun y hy => ⟨?_, ?_⟩) ?_ t htS
  · refine (hB (0, y) ?_).trans (by linarith)
    unfold physicalRadiusFlatDisplacement
    rw [show ((0 : ℝ), y).1 ^ 2 + ((0 : ℝ), y).2 ^ 2 = y ^ 2 by simp, Real.sqrt_sq_eq_abs, hy]
    linarith
  · have ny : ‖(⟨0, y⟩ : ℂ)‖ = 5 / 2 * Real.sqrt τ := by
      rw [← hy, Complex.norm_def, Complex.normSq_mk, zero_mul, zero_add, Real.sqrt_mul_self_eq_abs]
    obtain ⟨g1, g2⟩ := hsz ⟨0, y⟩ ⟨⟨by change Real.sqrt τ ≤ _; rw [ny]; linarith, by change _ ≤ 4 * Real.sqrt τ; rw [ny]; linarith⟩, le_refl (0 : ℝ)⟩
    rw [ny] at g2
    rw [abs_of_nonneg (hp'.le.trans g1)]
    linarith
  · clear hN
    nlinarith


end Steklov.Realization.Analytic.Jets
