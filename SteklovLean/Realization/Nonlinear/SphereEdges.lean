module

public import SteklovLean.Realization.Nonlinear.CollarPieces
public import SteklovLean.Realization.Nonlinear.EdgeChart
public import SteklovLean.Realization.Nonlinear.EdgeSurfaceChart

@[expose] public section

/-! **The edges of the necks and of the sheets lie on the sphere**, for every family of doublings, and therefore the necks and sheets are charts of the surface at all their points: they cover neighbourhoods in `M`. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_ba9ca6fc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- **A chart with edge on the sphere is a chart of the surface.** -/
theorem EdgeChart.surfaceChart {M : Set ExteriorAmbient} {D : Set Pl} {w : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient} {x : Pl} (h : EdgeChart M D w r Y x) (hr : 0 < r) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (cv : Convex ℝ D) (fat : (_root_.interior D).Nonempty)
    (ch : ∃ Ψ D' z, InitialError.surfaceChart M Ψ D' z ∧ Ψ z = Y x) (edge : D ∈ 𝓝 x ∨ ∃ (l : Pl →L[ℝ] ℝ) (s : ℝ), s ≠ 0 ∧ IsEdgeOf D x l (s • w) ∧ ∀ᶠ y in 𝓝 x, l y = l x → ‖Y y‖ = 1) :
    ∃ E, IsEdgeExtension D w r Y x E ∧ InitialError.surfaceChart M E D x := by
  obtain ⟨E, hE⟩ := h.extends_
  obtain ⟨Ψ, D', z, c, ez⟩ := ch
  have e0 : Y x = E x := hE.eq.self_of_nhdsWithin h.mem
  have inj : Injective (fderiv ℝ E x) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have k := hE.lower v
    rw [hv, norm_zero] at k
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k hr)
  refine ⟨E, hE, chart_of_immersion c ext hE.smooth inj cv fat h.mem ?_ (e0.symm.trans ez.symm) ?_⟩
  · filter_upwards [h.into, hE.eq] with y a b
    rwa [← b]
  · rcases edge with hD | ⟨l, s, s0, ed, one⟩
    · exact .inl hD
    · refine .inr ⟨l, s • w, ed, ?_, ?_⟩
      · filter_upwards [one, ed.half, eventually_nhdsWithin_iff.mp hE.eq] with y h1 h2 h3 h4
        rw [← h3 (h2.mpr h4.ge)]; exact h1 h4
      · have n1 : ‖E x‖ = 1 := by rw [← e0]; exact one.self_of_nhds rfl
        obtain ⟨lam, l0, hl⟩ := hE.radial n1
        rw [map_smul, hl, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, n1]
        simpa using ⟨s0, l0⟩

/-- **The edges `φ = ±π/2` of a half neck lie on the sphere.** -/
theorem neckPiece_sphere {χ ψ : ℝ → ℝ} {S a k b c : ℝ} {B : Pl → ℝ} {I : ℝ → ℂ → ℝ} {x : Pl} (hx : |x.2| = Real.pi / 2) : ‖neckPiece true χ ψ S a k b c B I x‖ = 1 := by
  have c0 : Real.cos x.2 = 0 := by rw [← Real.cos_abs, hx, Real.cos_pi_div_two]
  unfold neckPiece
  split
  · change ‖sphereChart (preBridge true χ a k b c B x)‖ = 1
    refine sphereChart_axis ?_
    have e := congrArg Complex.re (horizontal_bridge true χ a k b c B x)
    rw [horizontal_apply] at e
    change (preBridge true χ a k b c B x) 0 = _ at e
    change (preBridge true χ a k b c B x) 0 = 0
    rw [e]
    change _ * Real.cos x.2 = 0
    rw [c0, mul_zero]
  · refine sphereChart_axis ?_
    have e : (ringC a (x + endShift true χ ψ S a k b c x)).re = 0 := by
      change a * (Real.cosh _ * Real.cos (x.2 + 0)) = 0
      rw [add_zero, c0, mul_zero, mul_zero]
    simp [BridgeCurvature.vec, e]

/-- **The edge of a glued sheet lies on the sphere**, up to points a little inside the cuts. -/
theorem gluedChart_sphere {J : Type} {ε c R : ℝ} {t θ : J → ℝ} {O : Pl → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1) (hR : 0 < R) (lp : ∀ j, 0 < annulusRadius c (t j)) (apart : CentresApart R t θ fun j => annulusRadius c (t j)) (pieces : CollarPieces ε c R t θ O Z) (hO : ∀ a b, O (a, b + 2 * Real.pi) = O (a, b))
    (out : ∀ q : Pl, q.1 = Real.artanh c → (∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) → ‖O q‖ = 1) (one : ∀ j, Real.artanh c + 1 ≤ t j → 37 / 20 * R < annulusRadius c (t j)) {q : Pl} (hq : q.1 = Real.artanh c)
    (far : ∀ j, 3 / 4 * R < ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) : ‖gluedChart R t θ (fun j => annulusRadius c (t j)) O Z q‖ = 1 := by
  by_cases h : ∃ j, ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖ < 7 / 4 * R
  · obtain ⟨j, hj⟩ := h
    rw [gluedChart_near apart (by linarith : ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖ < 37 / 20 * R)]
    rcases (pieces j).2 with ⟨e, orth, -⟩ | far'
    · refine (orth _ ?_ (far j) hj).1
      change annulusRadius c (t j) * (q.1 - t j) = 0
      rw [hq, e, sub_self, mul_zero]
    · exfalso
      have k := one j far'
      have re : |(centreCoord (t j) (θ j) (annulusRadius c (t j)) q).re| ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖ := Complex.abs_re_le_norm _
      have e : (centreCoord (t j) (θ j) (annulusRadius c (t j)) q).re = annulusRadius c (t j) * (q.1 - t j) := rfl
      rw [e, abs_mul, abs_of_pos (lp j), abs_of_nonpos (by linarith), hq] at re
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ -(Real.artanh c - t j) by linarith) (lp j).le]
  · push Not at h
    have v := out q hq fun j => by linarith [h j]
    rw [gluedChart_away lp hO (fun j => (pieces j).1) hq.ge fun j => by linarith [h j]]
    exact v

end Steklov.Realization.Nonlinear
