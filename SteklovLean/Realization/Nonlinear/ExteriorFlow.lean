module

public import Mathlib
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticleExactGlobalAuxiliaryFlow
public import SteklovLean.Realization.Finite.UniformAuxiliaryFlow

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic
end Steklov.Realization.Analytic
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale

@[expose] public section

/-! **One auxiliary flow for the whole exterior**, for lem:nonlinear: its domain contains the phase `(x, Ω⁻¹ n)` for all `|x| ≥ 1`, `|n| = 1`; far from the origin every auxiliary flow is straight. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The straight flow in the flat region. -/
theorem straight_flow : auxiliaryFlow (1 / 32) articleSectionTwoAuxiliaryOuterPhaseDomain articleSectionTwoAuxiliaryAmbientStraightPhaseFlow :=
  ⟨by norm_num, articleSectionTwoAuxiliaryOuterPhaseDomain_isOpen, fun q _ => by simp [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow],
    fun q hq t ht => articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_exact_on_outerDomain q hq t ht⟩

/-- **Far from the origin every auxiliary flow is straight.** -/
theorem flow_straight {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) {x v : ExteriorAmbient} (hz : (x, v) ∈ V) (hx : 13 / 4 < ‖x‖) (hv : ‖v‖ < 3 / 2 * ‖x‖)
    {t : ℝ} (ht : |t| < η) (ht' : |t| < 1 / 32) : β ((x, v), t) = (x + t • v, v) := by
  have h := (fl.agree straight_flow hz (show (x, v) ∈ articleSectionTwoAuxiliaryOuterPhaseDomain from ⟨hx, hv⟩) ht ht').self_of_nhds
  exact h.trans (by simp [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow])

/-- Two auxiliary flows glue. -/
theorem auxiliaryFlow.glue {η₁ η₂ : ℝ} {V₁ V₂ : Set Phase} {β₁ β₂ : Phase × ℝ → Phase} (h₁ : auxiliaryFlow η₁ V₁ β₁) (h₂ : auxiliaryFlow η₂ V₂ β₂)
    (s₁ : ContDiffOn ℝ ∞ β₁ (V₁ ×ˢ ball (0 : ℝ) η₁)) (s₂ : ContDiffOn ℝ ∞ β₂ (V₂ ×ˢ ball (0 : ℝ) η₂)) :
    ∃ β : Phase × ℝ → Phase, auxiliaryFlow (min η₁ η₂) (V₁ ∪ V₂) β ∧ ContDiffOn ℝ ∞ β ((V₁ ∪ V₂) ×ˢ ball (0 : ℝ) (min η₁ η₂)) := by
  classical
  let β : Phase × ℝ → Phase := fun q => if q.1 ∈ V₁ then β₁ q else β₂ q
  have small {t : ℝ} (ht : t ∈ ball (0 : ℝ) (min η₁ η₂)) : |t| < η₁ ∧ |t| < η₂ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    exact lt_min_iff.mp ht
  have mem {t : ℝ} (ht : t ∈ ball (0 : ℝ) (min η₁ η₂)) : t ∈ ball (0 : ℝ) η₁ ∧ t ∈ ball (0 : ℝ) η₂ :=
    ⟨ball_subset_ball (min_le_left _ _) ht, ball_subset_ball (min_le_right _ _) ht⟩
  have e₁ {z : Phase} (hz : z ∈ V₁) (t : ℝ) : β (z, t) = β₁ (z, t) := ite_eq_left hz
  have e₂ {z : Phase} (hz : z ∈ V₂) {t : ℝ} (ht : t ∈ ball (0 : ℝ) (min η₁ η₂)) : β (z, t) = β₂ (z, t) := by
    by_cases h : z ∈ V₁
    · exact (e₁ h t).trans (h₁.agree h₂ h hz (small ht).1 (small ht).2).self_of_nhds
    · exact ite_eq_right h
  have η0 : 0 < min η₁ η₂ := lt_min h₁.1 h₂.1
  have z0 : (0 : ℝ) ∈ ball (0 : ℝ) (min η₁ η₂) := mem_ball_self η0
  refine ⟨β, ⟨η0, h₁.2.1.union h₂.2.1, fun z hz => ?_, fun z hz t ht => ?_⟩, fun q hq => ?_⟩
  · rcases hz with hz | hz
    · rw [e₁ hz, h₁.2.2.1 z hz]
    · rw [e₂ hz z0, h₂.2.2.1 z hz]
  · rcases hz with hz | hz
    · rw [e₁ hz]
      have h := h₁.2.2.2 z hz t (mem ht).1
      exact ⟨h.1, h.2.congr_of_eventuallyEq (Eventually.of_forall fun s => e₁ hz s)⟩
    · rw [e₂ hz ht]
      have h := h₂.2.2.2 z hz t (mem ht).2
      exact ⟨h.1, h.2.congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds ht] with s hs using e₂ hz hs)⟩
  · obtain ⟨z, t⟩ := q
    obtain ⟨hz, ht⟩ := hq
    rcases hz with hz | hz
    · have n : V₁ ×ˢ ball (0 : ℝ) (min η₁ η₂) ∈ 𝓝 (z, t) := (h₁.2.1.prod isOpen_ball).mem_nhds ⟨hz, ht⟩
      have c := (s₁.mono (prod_mono_right (ball_subset_ball (min_le_left _ _)))).contDiffAt n
      exact (c.congr_of_eventuallyEq (by filter_upwards [n] with q hq using e₁ hq.1 q.2)).contDiffWithinAt
    · have n : V₂ ×ˢ ball (0 : ℝ) (min η₁ η₂) ∈ 𝓝 (z, t) := (h₂.2.1.prod isOpen_ball).mem_nhds ⟨hz, ht⟩
      have c := (s₂.mono (prod_mono_right (ball_subset_ball (min_le_right _ _)))).contDiffAt n
      exact (c.congr_of_eventuallyEq (by filter_upwards [n] with q hq using e₂ hq.1 hq.2)).contDiffWithinAt

/-- **An auxiliary flow defined at all unit phases of the exterior.** -/
theorem exists_exterior_flow : ∃ (η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase), auxiliaryFlow η V β ∧ ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) ∧
    ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V := by
  obtain ⟨η, V, β, hη, hV, cover, smooth, zero, flow⟩ := articleSectionTwoAuxiliaryAmbientGeodesicSpray_gluedCompactPhaseFlow
  obtain ⟨β', fl, s⟩ := auxiliaryFlow.glue ⟨hη, hV, zero, flow⟩ straight_flow smooth articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_contDiff.contDiffOn
  refine ⟨_, _, β', fl, s, fun x n hx hn => ?_⟩
  have x0 : 0 < ‖x‖ := one_pos.trans_le hx
  have b : ‖(Ω x)⁻¹ • n‖ ≤ ‖x‖ := by
    rw [norm_smul, hn, mul_one, norm_inv, Real.norm_of_nonneg (articleSectionTwoAuxiliaryAmbientOmega_pos x).le]
    refine inv_le_of_inv_le₀ x0 ?_
    rw [articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior hx]
    exact articleSectionTwoAuxiliaryOmegaProfile_ge_inv hx
  rcases le_or_gt ‖x‖ 4 with h | h
  · refine .inl (cover ⟨⟨mem_closedBall_zero_iff.mpr (by linarith), fun hb => ?_⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩)
    rw [mem_ball_zero_iff] at hb
    linarith
  · exact .inr ⟨by change 13 / 4 < ‖x‖; linarith, by change ‖(Ω x)⁻¹ • n‖ < 3 / 2 * ‖x‖; linarith⟩


end Steklov.Realization.Nonlinear
