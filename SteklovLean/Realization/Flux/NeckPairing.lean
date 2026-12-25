module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BridgeForceSource

@[expose] public section

/-!
# The exact pairings on the unit neck

`p_F = χ sech σ/(π I)` and `p_H = 2 p_F`, `I = ∫ χ sech²`. The normal components of the two translations on the unit neck are
`-sech σ cos φ` and `-sech σ sin φ`. The pairing matrix over `[-S,S] × [-π,π]` is `-Id₂` and the pairing over
`[-S,S] × [-π/2,π/2]` is `-1`, for every `S ≥ 1`.
-/

noncomputable section
open Set MeasureTheory intervalIntegral
set_option autoImplicit false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
local notation "Plane" => ℝ × ℝ

/-- The first modes `cos φ`, `sin φ`. -/
def mode (i : Fin 2) (φ : ℝ) : ℝ := if i = 0 then Real.cos φ else Real.sin φ

theorem mode_pairing (i j : Fin 2) : ∫ φ in (-Real.pi)..Real.pi, mode j φ*mode i φ = if i = j then Real.pi else 0 := by
  fin_cases i <;> fin_cases j
  · simp [mode,← sq,integral_cos_sq]
  · simp [mode,integral_sin_mul_cos₁]
  · simp only [mode]
    simp [mul_comm (Real.cos _),integral_sin_mul_cos₁]
  · simp [mode,← sq,integral_sin_sq]

theorem half_mode_pairing : ∫ φ in (-(Real.pi/2))..(Real.pi/2), Real.sin φ*Real.sin φ = Real.pi/2 := by
  simp only [← sq,integral_sin_sq]
  simp

theorem forceMass_interval {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Ioo (-1) 1) {S : ℝ} (hS : 1 ≤ S) :
    ∫ σ in Icc (-S) S, χ σ/(Real.cosh σ)^2 = forceMass χ := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun σ hσ => ?_
  have : σ ∉ tsupport χ := fun h => hσ ⟨by linarith [(hs h).1],by linarith [(hs h).2]⟩
  rw [image_eq_zero_of_notMem_tsupport this,zero_div]

theorem rect_product (f g : ℝ → ℝ) (a₁ a₂ b₁ b₂ : ℝ) :
    ∫ y in (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set Plane), f y.1*g y.2 = (∫ x in Icc a₁ b₁, f x)*∫ y in Icc a₂ b₂, g y :=
  setIntegral_prod_mul f g _ _

/-- **The pairing at a full centre is `-Id₂`.** -/
theorem full_neck_pairing {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0) {S : ℝ} (hS : 1 ≤ S) (i j : Fin 2) :
    ∫ y in (Icc (-S) S ×ˢ Icc (-Real.pi) Real.pi : Set Plane),
      forceSource χ y.1*mode j y.2*(-(mode i y.2/Real.cosh y.1)) = if i = j then -1 else 0 := by
  have e (y : Plane) : forceSource χ y.1*mode j y.2*(-(mode i y.2/Real.cosh y.1)) =
      -(Real.pi*forceMass χ)⁻¹*((χ y.1/(Real.cosh y.1)^2)*(mode j y.2*mode i y.2)) := by
    have := (Real.cosh_pos y.1).ne'
    unfold forceSource
    field_simp
  simp only [e]
  rw [MeasureTheory.integral_const_mul,rect_product (fun x => χ x/(Real.cosh x)^2) (fun φ => mode j φ*mode i φ),
    forceMass_interval hs hS,integral_Icc_eq_integral_Ioc,← integral_of_le (by linarith [Real.pi_pos]),mode_pairing]
  have := Real.pi_pos.ne'
  split_ifs <;> field_simp <;> simp

/-- **The pairing at a half centre is `-1`.** -/
theorem half_neck_pairing {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0) {S : ℝ} (hS : 1 ≤ S) :
    ∫ y in (Icc (-S) S ×ˢ Icc (-(Real.pi/2)) (Real.pi/2) : Set Plane),
      2*(forceSource χ y.1)*Real.sin y.2*(-(Real.sin y.2/Real.cosh y.1)) = -1 := by
  have e (y : Plane) : 2*(forceSource χ y.1)*Real.sin y.2*(-(Real.sin y.2/Real.cosh y.1)) =
      -2*(Real.pi*forceMass χ)⁻¹*((χ y.1/(Real.cosh y.1)^2)*(Real.sin y.2*Real.sin y.2)) := by
    have := (Real.cosh_pos y.1).ne'
    unfold forceSource
    field_simp
  simp only [e]
  rw [MeasureTheory.integral_const_mul,rect_product (fun x => χ x/(Real.cosh x)^2) (fun φ => Real.sin φ*Real.sin φ),
    forceMass_interval hs hS,integral_Icc_eq_integral_Ioc,← integral_of_le (by linarith [Real.pi_pos]),half_mode_pairing]
  have := Real.pi_pos.ne'
  field_simp

end SteklovLean.Realization.Flux
