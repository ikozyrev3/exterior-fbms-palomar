module

public import SteklovLean.Realization.Finite.BridgeCoreJet

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Charts of bounded geometry at a given scale

`chartScale Φ y R C`: in the parameter `y` the chart `Φ` has `(R/C)|v| ≤ |DΦ v| ≤ CR|v|` and `|D²Φ(v,w)| ≤ CR|v||w|`. Such a
chart has second fundamental form at most `C³/R`, so its auxiliary normal graphs are immersed as soon as
`|u|(1+C³/R) ≤ c` and `|Du v| ≤ c(R/C)|v|` (`chartScale.graph_immersion`), with a universal `c`. The cores of the bridges
satisfy it at the scale `R = a cosh σ` with `C = 5` (`nearCatenoid.chartScale`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
open BridgeScale InitialError
local notation "Plane" => ℝ × ℝ

/-- The chart `Φ` has bounded geometry at `y`, with constant `C`, at the scale `R`. -/
structure chartScale (Φ : Plane → ExteriorAmbient) (y : Plane) (R C : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 Φ y
  lower : ∀ v, R/C*‖v‖ ≤ ‖fderiv ℝ Φ y v‖
  upper : ∀ v, ‖fderiv ℝ Φ y v‖ ≤ C*R*‖v‖
  second : ∀ v w, ‖fderiv ℝ (fderiv ℝ Φ) y v w‖ ≤ C*R*(‖v‖*‖w‖)

variable {Φ : Plane → ExteriorAmbient} {y : Plane} {R R' C C' : ℝ}

/-- The constant may be increased, and the scale changed by a factor. -/
theorem chartScale.mono (h : chartScale Φ y R C) (hR : 0 < R) (hC : 0 < C) (hR' : 0 < R') (hC' : 0 < C')
    (h₁ : C*R' ≤ C'*R) (h₂ : C*R ≤ C'*R') : chartScale Φ y R' C' where
  smooth := h.smooth
  lower v := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) (h.lower v)
    rw [div_le_div_iff₀ hC' hC]
    linarith
  upper v := (h.upper v).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg v))
  second v w := (h.second v w).trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

theorem chartScale.inj (h : chartScale Φ y R C) (hR : 0 < R) (hC : 0 < C) : Injective (fderiv ℝ Φ y) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have := h.lower v
  rw [hv,norm_zero] at this
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this (by positivity))

/-- Bounded geometry is preserved by isometries of space. -/
theorem chartScale.place (h : chartScale Φ y R C) (p : ExteriorAmbient) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) :
    chartScale (fun z => p+L (Φ z)) y R C := by
  let T : ExteriorAmbient →L[ℝ] ExteriorAmbient := L.toContinuousLinearEquiv.toContinuousLinearMap
  have near : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ Φ z :=
    (h.smooth.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have e₁ : fderiv ℝ (fun z => p+L (Φ z)) =ᶠ[𝓝 y] fun z => T.comp (fderiv ℝ Φ z) := by
    filter_upwards [near] with z hz
    exact ((T.hasFDerivAt.comp z hz.hasFDerivAt).const_add p).fderiv
  have d2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) y) y :=
    ((h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have e₂ : fderiv ℝ (fderiv ℝ (fun z => p+L (Φ z))) y =
      (ContinuousLinearMap.compL ℝ Plane ExteriorAmbient ExteriorAmbient T).comp (fderiv ℝ (fderiv ℝ Φ) y) := by
    rw [e₁.fderiv_eq]
    exact ((ContinuousLinearMap.compL ℝ Plane ExteriorAmbient ExteriorAmbient T).hasFDerivAt.comp y d2).fderiv
  have n₁ (v : Plane) : ‖fderiv ℝ (fun z => p+L (Φ z)) y v‖ = ‖fderiv ℝ Φ y v‖ := by
    rw [e₁.self_of_nhds]; exact L.norm_map _
  have n₂ (v w : Plane) : ‖fderiv ℝ (fderiv ℝ (fun z => p+L (Φ z))) y v w‖ = ‖fderiv ℝ (fderiv ℝ Φ) y v w‖ := by
    rw [e₂]; exact L.norm_map _
  exact ⟨contDiffAt_const.add (T.contDiff.contDiffAt.comp y h.smooth),fun v => by rw [n₁]; exact h.lower v,
    fun v => by rw [n₁]; exact h.upper v,fun v w => by rw [n₂]; exact h.second v w⟩


/-- **The cores of the bridges** have bounded geometry at the scale `a cosh σ`. -/
theorem _root_.SteklovLean.Realization.Finite.InitialError.nearCatenoid.chartScale {Y : Plane → ExteriorAmbient} {a : ℝ}
    {x₀ x : Plane} (ha : 0 < a) (h : nearCatenoid Y a x₀) (hx : x ∈ ball x₀ 1) :
    FreeBoundary.chartScale Y x (a*Real.cosh x.1) 5 := by
  obtain ⟨h₀,h₁,h₂⟩ := h.jet ha hx
  have r0 : 0 < a*Real.cosh x.1 := mul_pos ha (Real.cosh_pos _)
  refine ⟨h₀,fun v => le_trans ?_ (h₁ v).1,fun v => (h₁ v).2.trans ?_,h₂⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)

end SteklovLean.Realization.Finite.FreeBoundary
