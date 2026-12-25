module

public import SteklovLean.Realization.Assembly.ReadHeight

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **One height from pieces.** `exists_height_of_pieces`: functions `u i` on the domains of charts `Y i` which agree where the images agree come from one function `w` on the space. `ReadsHeight.interior`, `ReadsHeight.edge`: near a point of a chart in which `w` is a known `C²` function `u`,
the function `w` is read by this chart; the covering is that of `ChartCovers`. The first is used at interior points and at the full cuts, the second at the points of the sphere, with `u` the glued height at a cut. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ


/-- The data of a known function `u` in the chart. -/
theorem ReadsHeight.of_covers {M : Set ExteriorAmbient} {w : ExteriorAmbient → ℝ} {D : Set Pl} {Y : Pl → ExteriorAmbient} {r κ : ℝ} {ξ z : Pl} (ch : EdgeChart M D ξ r Y z) (hr : 0 < r) (ud : UniqueDiffWithinAt ℝ D z) (cov : 𝓝[M] (Y z) ≤ map Y (𝓝[D] z))
    {u : Pl → ℝ} (eq : ∀ᶠ q in 𝓝[D] z, w (Y q) = u q) (su : ContDiffWithinAt ℝ 2 u D z) (gu : ∀ v, |fderivWithin ℝ u D z v| ≤ κ * ‖fderivWithin ℝ Y D z v‖) (nu : ‖Y z‖ = 1 → fderivWithin ℝ u D z ξ = 0) : ReadsHeight M w D Y κ ξ z := by
  have e : w ∘ Y =ᶠ[𝓝[D] z] u := eq
  have e0 : (w ∘ Y) z = u z := eq.self_of_nhdsWithin ch.mem
  have d : fderivWithin ℝ (w ∘ Y) D z = fderivWithin ℝ u D z := e.fderivWithin_eq e0
  exact ⟨⟨r, hr, ch⟩, ud, cov, su.congr_of_eventuallyEq e e0, by rw [d]; exact gu, by rw [d]; exact nu⟩


/-- The gradient bound from the bounds of the two derivatives in the chart. -/
theorem grad_of_lower {M : Set ExteriorAmbient} {D : Set Pl} {Y : Pl → ExteriorAmbient} {r B : ℝ} {ξ z : Pl} (ch : EdgeChart M D ξ r Y z) (hr : 0 < r) (ud : UniqueDiffWithinAt ℝ D z) {A : Pl →L[ℝ] ℝ} (hA : ∀ v, |A v| ≤ B * ‖v‖) (hB : 0 ≤ B) (v : Pl) :
    |A v| ≤ B / r * ‖fderivWithin ℝ Y D z v‖ := by
  obtain ⟨E, sE, eq, low, -⟩ := ch.extends_
  rw [eq.fderivWithin_eq (eq.self_of_nhdsWithin ch.mem), (sE.differentiableAt (by norm_num)).fderivWithin ud]
  refine (hA v).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact low v) hB

/-- **The gradient bound at a cut**: if `Y = N ∘ g` and `u = U ∘ g` to first order on `D`, the bound for `U` in the chart `N` is the bound for `u` in the chart `Y`. -/
theorem grad_of_change {D : Set Pl} {Y : Pl → ExteriorAmbient} {κ : ℝ} {z : Pl} {u : Pl → ℝ} {N' : Pl →L[ℝ] ExteriorAmbient} {U' : Pl →L[ℝ] ℝ} {g' : Pl →L[ℝ] Pl} (ud : UniqueDiffWithinAt ℝ D z) (hY : HasFDerivWithinAt Y (N'.comp g') D z)
    (hu : HasFDerivWithinAt u (U'.comp g') D z) (b : ∀ v, |U' v| ≤ κ * ‖N' v‖) (v : Pl) : |fderivWithin ℝ u D z v| ≤ κ * ‖fderivWithin ℝ Y D z v‖ := by
  rw [hY.fderivWithin ud, hu.fderivWithin ud]
  exact b _


end Steklov.Realization.Nonlinear
