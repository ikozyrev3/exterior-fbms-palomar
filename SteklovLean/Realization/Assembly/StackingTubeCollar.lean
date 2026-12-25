module

public import SteklovLean.Realization.Analytic.StackingSheetNear
public import SteklovLean.Realization.Assembly.StackingCollarExplicit
public import SteklovLean.Realization.Assembly.StackingCollarForce

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The collars of the stackings in the coordinates of the recentred tube

`tubeCollar_of_form`: the explicit collars of `stacking_collar_explicit` satisfy `IsTubeCollar`, and the chart of the collar is, up to the
rotation by the angle of the mark, the chart of `stack_collar_local`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Pl" => ℝ × ℝ

/-- The properties of the tubes on the ball of radius `r`, as given by `stack_tube_radius`. -/
structure TubeRadius (r : ℝ) : Prop where
  pos : 0 < r
  ends : ∀ (θ : ℝ) (v : V), ‖v‖ < r → ContDiffAt ℝ ∞ (fun y : V => endpoint (halfPhase (4 / 5) 0 y.1, y.2)) v ∧
    endpoint (halfPhase (4 / 5) θ v.1, v.2) = Collar.turn θ (endpoint (halfPhase (4 / 5) 0 v.1, v.2)) ∧ halfTube (4 / 5) θ v = halfTube (4 / 5) 0 v
  tube : ∀ q : Pl, ‖q‖ < r → (∀ v : V, ‖v‖ < r → ContDiffAt ℝ 6 (fun z : Pl × V => stackTube z.1 z.2) (q, v) ∧ (q, halfTube (4 / 5) 0 v) ∈ backOpen ∧
    ‖fderiv ℝ (stackTube q) v - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) ∧ ∀ v w : V, ‖v‖ < r → ‖w‖ < r → ‖v - w‖ ≤ 2 * ‖stackTube q v - stackTube q w‖

theorem exists_tubeRadius : ∃ r : ℝ, TubeRadius r := by
  obtain ⟨r, h, e, t⟩ := stack_tube_radius
  exact ⟨r, h, e, t⟩

/-- The recentred tubes are close to the identity. -/
theorem TubeRadius.near {r : ℝ} (h : TubeRadius r) {q : Pl} (hq : ‖q‖ < r) {v w : V} (hv : ‖v‖ < r) (hw : ‖w‖ < r) :
    ‖stackTube q v - stackTube q w - (v - w)‖ ≤ 1 / 2 * ‖v - w‖ := by
  have t := (h.tube q hq).1
  have k := (convex_ball (0 : V) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun v => stackTube q v - v)
    (f' := fun v => fderiv ℝ (stackTube q) v - ContinuousLinearMap.id ℝ V)
    (fun x hx => ((DifferentiableAt.comp x (g := fun z : Pl × V => stackTube z.1 z.2) (f := fun v : V => (q, v)) ((t x (mem_ball_zero_iff.mp hx)).1.differentiableAt (by norm_num))
      (by fun_prop)).hasFDerivAt.sub (hasFDerivAt_id x)).hasFDerivWithinAt)
    (fun x hx => (t x (mem_ball_zero_iff.mp hx)).2.2) (mem_ball_zero_iff.mpr hw) (mem_ball_zero_iff.mpr hv)
  rwa [sub_sub_sub_comm] at k

/-- A point of the tube read in the recentred chart. -/
theorem TubeRadius.read {r : ℝ} (h : TubeRadius r) (θ : ℝ) {q : Pl} {v w : V} (hv : ‖v‖ < r) (mem : (q, w) ∈ recentreOpen) (e : halfTube (4 / 5) θ v = recentre q w) : stackTube q v = w := by
  unfold stackTube
  rw [← (h.ends θ v hv).2.2, e, back_recentre mem]

/-- **The explicit collars in the coordinates of the tube.** -/
theorem tubeCollar_of_form {r : ℝ} (hr : TubeRadius r) {σ C τ : ℝ} (ht : 0 < τ) (small : C * (τ * |Real.log τ|) ≤ Real.sqrt τ / 80) (hρr : 7 * Real.sqrt τ < r) {θ : Real.Angle} {p : Pl} (hp : ‖p‖ < r)
    {u : stackCylinder → ℝ} {S₀ : Set stackCylinder} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ} {sign : ℝ} {Φ ξ : ℂ → ℂ} {f : Pl → ℝ} {H : ℂ → ℝ} (F : StackCollarForm cutBump C τ θ p f ξ Φ H)
    (D : StackCollarData σ C τ θ p u S₀ B v sign Φ f ξ H) :
    ∃ H₁ : ℂ → ℝ, IsTubeCollar (Real.sqrt τ) p (pull f) Φ ξ H₁ ∧ ∀ y ∈ side true, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) →
      endpoint (normalPhase (4 / 5) (markPoint (4 / 5) θ.toReal (Φ y)), H (Φ y)) = Collar.turn θ.toReal (endpoint (halfPhase (4 / 5) 0 (Φ y), H₁ (Φ y))) := by
  obtain ⟨H₁, a1, a2, a3, a4⟩ := F
  obtain ⟨-, -, -, b4, -, b6, -, -, b9, -⟩ := D
  have hρ := Real.sqrt_pos.mpr ht
  set ρ := Real.sqrt τ
  have mv (y : ℂ) (hy : y ∈ side true) : Φ y ∈ side true ∧ ‖Φ y - y‖ ≤ 5 / 2 * ρ / 200 := ⟨b6.mapsTo hy, (b9 y hy).trans (small.trans_eq (by ring))⟩
  have hsm (y : ℂ) (y0 : y ∈ side true) (y1 : 13 / 20 * (5 / 2 * ρ) < ‖y‖) (y2 : ‖y‖ < 37 / 20 * (5 / 2 * ρ)) : |H₁ y| ≤ ρ := ((a3 y y0 y1 y2).1.trans small).trans (by linarith)
  have ball (y : ℂ) (h : ℝ) (y2 : ‖y‖ < 37 / 20 * (5 / 2 * ρ)) (hh : |h| ≤ 7 * ρ) : ‖((y, h) : V)‖ < r := (max_le (by change ‖y‖ ≤ 7 * ρ; linarith) hh).trans_lt hρr
  have near₁ {y w : ℂ} (h : ‖w - y‖ ≤ 5 / 2 * ρ / 200) {a b : ℝ} (h1 : a * (5 / 2 * ρ) < ‖y‖) (h2 : ‖y‖ < b * (5 / 2 * ρ)) : (a - 1 / 200) * (5 / 2 * ρ) < ‖w‖ ∧ ‖w‖ < (b + 1 / 200) * (5 / 2 * ρ) := by
    have c1 := norm_sub_norm_le w y
    have c2 := norm_sub_norm_le y w
    rw [norm_sub_rev] at c2
    constructor <;> linarith
  refine ⟨H₁, ⟨a2, mv, fun y y0 y1 y2 => ⟨(b4 y y0 y1 y2).1, (b4 y y0 y1 y2).2.1.trans (small.trans_eq (by ring)), hsm y y0 y1 y2⟩, fun y y0 y1 y2 => ?_,
    fun y y0 y1 y2 => (a3 y y0 y1 y2).2.2.2.1.differentiableWithinAt (by norm_num), fun y y0 y1 y2 w w0 hw h hh e => ?_, fun x x0 hx => ?_⟩, fun y y0 y1 y2 => ?_⟩
  · obtain ⟨-, m, e, -⟩ := a3 y y0 y1 y2
    exact hr.read θ.toReal (ball y _ y2 ((hsm y y0 y1 y2).trans (by linarith))) m e
  · have b := ball y h y2 hh
    refine (a3 y y0 y1 y2).2.2.2.2 w w0 hw h hh ?_
    have k := (recentre_back ((hr.tube p hp).1 _ b).2.1).2
    change recentre p (stackTube p (y, h)) = _ at k
    rw [e] at k
    rw [(hr.ends θ.toReal _ b).2.2]
    exact k.symm
  · obtain ⟨m, e⟩ := a4 x x0 hx
    obtain ⟨m1, m2⟩ := mv x x0
    obtain ⟨n1, n2⟩ := near₁ (a := 9 / 10) (b := 11 / 10) m2 (by change ‖x‖ = 5 / 2 * ρ at hx; linarith) (by change ‖x‖ = 5 / 2 * ρ at hx; linarith)
    exact hr.read θ.toReal (ball _ _ (by linarith) ((hsm _ m1 (by linarith) (by linarith)).trans (by linarith))) m e
  · obtain ⟨m1, m2⟩ := mv y y0
    obtain ⟨n1, n2⟩ := near₁ m2 y1 y2
    rw [a1 _ m1]
    exact (hr.ends θ.toReal (Φ y, H₁ (Φ y)) (ball _ _ (by linarith) ((hsm _ m1 (by linarith) (by linarith)).trans (by linarith)))).2.1


end SteklovLean.Realization.Assembly
