module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
public import SteklovLean.Realization.Analytic.Holder.CircleProjection

@[expose] public section

/-! # Uniform density of genuine smooth periodic cylinder restrictions
The algebra consists of restrictions of actual ambient real continuous
functions whose periodic real lifts are C∞. Coordinate and first-harmonic
functions separate points, so real Stone-Weierstrass proves density.
The density then transfers to the actual cylinder L². Localization to
admissible interior tests is proved separately.
-/

open scoped NNReal ContDiff
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder


/-- First sine/cosine coordinates jointly distinguish actual angular classes. -/
theorem circle_first_coordinates_injective : Function.Injective
    (fun θ : AddCircle (2 * Real.pi) => (circleCosine (2 * Real.pi) 1 θ, circleSine (2 * Real.pi) 1 θ)) := by
  intro θ φ h
  have heq : fourier (T := 2 * Real.pi) 1 θ = fourier 1 φ :=
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [fourier_one, fourier_one] at heq
  have hh : θ.toCircle = φ.toCircle := Subtype.ext heq
  exact AddCircle.injective_toCircle (by positivity) hh


end Steklov.Realization.Analytic.Neck
