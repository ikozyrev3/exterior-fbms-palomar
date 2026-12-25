module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.EndAsymptoticData

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CylindricalEnd
end SteklovLean.CylindricalEnd
namespace SteklovLean.EndDecay
end SteklovLean.EndDecay
namespace SteklovLean.FlatEndDataMap
end SteklovLean.FlatEndDataMap

@[expose] public section

/-!
# The first fundamental form of the catenoid in isothermal coordinates

For `X(σ,θ) = (cosh σ cos θ, cosh σ sin θ, σ)` this module proves the two partial derivatives and
`E = G = cosh²σ`, `F = 0` (`catFFF_EE`, `catFFF_GG`, `catFFF_FF`). So the induced metric is
`cosh²σ (dσ² + dθ²)`, conformal to the flat cylinder with the factor `catConformalFactor`.

The module contains no statement on harmonic functions or on their asymptotic data.
-/

open Real
open Module (finrank)

noncomputable section

namespace SteklovLean.CatenoidHarmonicEndData

open SteklovLean.CylindricalEnd
open SteklovLean.EndDecay
open SteklovLean.EndAsymptoticData
open SteklovLean.FlatEndDataMap


/-- The literal minimal-catenoid isothermal (conformal) immersion into `ℝ³`, with longitudinal
coordinate `σ` and angular coordinate `θ`.  Its horizontal radius is `cosh σ = ‖(x₁,x₂)‖`, so the
longitudinal coordinate is `σ = arccosh‖·‖`, the literal catenoid height. -/
def catImmersion (σ θ : ℝ) : ℝ × ℝ × ℝ := (cosh σ * cos θ, cosh σ * sin θ, σ)

/-- The longitudinal tangent vector `∂σ X`. -/
def catTangentσ (σ θ : ℝ) : ℝ × ℝ × ℝ := (sinh σ * cos θ, sinh σ * sin θ, 1)

/-- The angular tangent vector `∂θ X`. -/
def catTangentθ (σ θ : ℝ) : ℝ × ℝ × ℝ := (-(cosh σ) * sin θ, cosh σ * cos θ, 0)

/-- The Euclidean dot product on `ℝ³`, used to read off the first fundamental form as the pullback
of the ambient metric. -/
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- `catTangentσ` is the genuine longitudinal partial derivative `∂σ X`. -/
theorem hasDerivAt_catImmersion_σ (σ θ : ℝ) :
    HasDerivAt (fun σ : ℝ => catImmersion σ θ) (catTangentσ σ θ) σ := by
  have h1 : HasDerivAt (fun σ : ℝ => cosh σ * cos θ) (sinh σ * cos θ) σ :=
    (Real.hasDerivAt_cosh σ).mul_const (cos θ)
  have h2 : HasDerivAt (fun σ : ℝ => cosh σ * sin θ) (sinh σ * sin θ) σ :=
    (Real.hasDerivAt_cosh σ).mul_const (sin θ)
  exact h1.prodMk (h2.prodMk (hasDerivAt_id σ))

/-- `catTangentθ` is the genuine angular partial derivative `∂θ X`. -/
theorem hasDerivAt_catImmersion_θ (σ θ : ℝ) :
    HasDerivAt (fun θ : ℝ => catImmersion σ θ) (catTangentθ σ θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => cosh σ * cos θ) (-(cosh σ) * sin θ) θ := by
    simpa [mul_comm, mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (cosh σ)
  have h2 : HasDerivAt (fun θ : ℝ => cosh σ * sin θ) (cosh σ * cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (cosh σ)
  exact h1.prodMk (h2.prodMk (hasDerivAt_const θ σ))

/-- The positive conformal factor of the catenoid's induced metric. -/
def catConformalFactor (σ : ℝ) : ℝ := cosh σ ^ 2

theorem catConformalFactor_pos (σ : ℝ) : 0 < catConformalFactor σ :=
  pow_pos (Real.cosh_pos σ) 2

theorem catConformalFactor_ne_zero (σ : ℝ) : catConformalFactor σ ≠ 0 :=
  ne_of_gt (catConformalFactor_pos σ)

/-- **First fundamental form, `E = ⟨∂σ X, ∂σ X⟩ = cosh²σ`.** -/
theorem catFFF_EE (σ θ : ℝ) :
    dot3 (catTangentσ σ θ) (catTangentσ σ θ) = catConformalFactor σ := by
  have hc := Real.cosh_sq σ
  have hs := Real.sin_sq_add_cos_sq θ
  simp only [dot3, catTangentσ, catConformalFactor]
  nlinarith [hc, hs]

/-- **First fundamental form, `G = ⟨∂θ X, ∂θ X⟩ = cosh²σ`.** -/
theorem catFFF_GG (σ θ : ℝ) :
    dot3 (catTangentθ σ θ) (catTangentθ σ θ) = catConformalFactor σ := by
  have hs := Real.sin_sq_add_cos_sq θ
  simp only [dot3, catTangentθ, catConformalFactor]
  nlinarith [hs]

/-- **First fundamental form, `F = ⟨∂σ X, ∂θ X⟩ = 0`.**  Together with `catFFF_EE`, `catFFF_GG`
this shows the catenoid end is isothermal: `g = cosh²σ · (dσ² + dθ²)`. -/
theorem catFFF_FF (σ θ : ℝ) :
    dot3 (catTangentσ σ θ) (catTangentθ σ θ) = 0 := by
  simp only [dot3, catTangentσ, catTangentθ]
  ring

/-- The horizontal radius of the isothermal immersion is `cosh σ`, so the longitudinal coordinate is
`σ = arccosh‖(x₁,x₂)‖` — the literal catenoid height of `SteklovLean.CatenoidGraphMinimal`. -/
theorem catImmersion_baseNormSq (σ θ : ℝ) :
    (cosh σ * cos θ) ^ 2 + (cosh σ * sin θ) ^ 2 = cosh σ ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq θ
  nlinarith [hs]


open scoped Matrix

open SteklovLean.EndAsymptoticData (omega omega_apply omega_isAlt omega_separatingLeft ofPaperCoeffs)


end SteklovLean.CatenoidHarmonicEndData

section AxiomCheck


end AxiomCheck
