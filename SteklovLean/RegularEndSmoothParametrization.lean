module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import SteklovLean.RegularEndCoordinateGrowth

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionCoordinates
end SteklovLean.ImmersionCoordinates
namespace SteklovLean.ImmersionInducedMetric
end SteklovLean.ImmersionInducedMetric
namespace SteklovLean.ImmersionNormalProjection
end SteklovLean.ImmersionNormalProjection
namespace SteklovLean.ImmersionPullbackMetric
end SteklovLean.ImmersionPullbackMetric
namespace SteklovLean.RegularEndCoordinateGradientNorm
end SteklovLean.RegularEndCoordinateGradientNorm
namespace SteklovLean.RegularEndCoordinateHessianNorm
end SteklovLean.RegularEndCoordinateHessianNorm
namespace SteklovLean.RegularEndCoordinateLiteralIntegrability
end SteklovLean.RegularEndCoordinateLiteralIntegrability
namespace SteklovLean.RegularEndCoordinateStrongW22
end SteklovLean.RegularEndCoordinateStrongW22
namespace SteklovLean.RegularEndFirstDerivativeCompatibility
end SteklovLean.RegularEndFirstDerivativeCompatibility
namespace SteklovLean.RegularEndGraphTransportConstructor
end SteklovLean.RegularEndGraphTransportConstructor
namespace SteklovLean.SecondOrderPre
end SteklovLean.SecondOrderPre

@[expose] public section

/-!
# A genuine differentiable parametrization of a regular graph end

The logarithmic quotient cylinder remains the measure-theoretic carrier used by the paper
interface.  For differentiation we instead use the exact open Cartesian base
`R < ‖X‖` and `1 < ‖X‖`.  This avoids assigning an artificial manifold structure to
`AddCircle`: the Cartesian base already has the canonical open-subset smooth structure.
-/

open Bundle MeasureTheory Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.RegularEndSmoothParametrization

set_option linter.style.haveILetI false

open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndFirstDerivativeCompatibility
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.SecondOrderPre

/-- The Cartesian base corresponding exactly to the positive logarithmic cylinder tail. -/
abbrev positiveExteriorBase (R : ℝ) :=
  {x : WithLp 2 (ℝ × ℝ) // x ∈ {x | R < ‖x‖ ∧ 1 < ‖x‖}}


/-- Forward map from the positive quotient cylinder to its exact open Cartesian base. -/
def positiveExteriorBaseMap {R : ℝ} (hR : 0 < R) :
    positiveExteriorCylinderDomain R → positiveExteriorBase R :=
  fun p => ⟨exteriorBaseCylinderMap hR p.1, by
    constructor
    · exact (exteriorBaseCylinderMap hR p.1).2
    · rw [norm_exteriorBaseCylinderMap hR]
      exact (Real.one_lt_exp_iff).2 p.2⟩

/-- Inverse map, obtained from the already proved global logarithmic-polar homeomorphism. -/
def positiveExteriorBaseMapInv {R : ℝ} (hR : 0 < R) :
    positiveExteriorBase R → positiveExteriorCylinderDomain R :=
  fun x => by
    let y : exteriorBase R := ⟨x.1, x.2.1⟩
    let p : exteriorCylinderDomain R := (exteriorBaseCylinderHomeomorph hR).symm y
    refine ⟨p, ?_⟩
    have hp : exteriorBaseCylinderMap hR p = y := by
      rw [← exteriorBaseCylinderHomeomorph_apply]
      exact (exteriorBaseCylinderHomeomorph hR).apply_symm_apply y
    have hnorm : Real.exp (p.1 : ℝ) = ‖(x : WithLp 2 (ℝ × ℝ))‖ := by
      rw [← norm_exteriorBaseCylinderMap hR p, hp]
    exact (Real.one_lt_exp_iff).1 (by rw [hnorm]; exact x.2.2)

theorem positiveExteriorBaseMapInv_map {R : ℝ} (hR : 0 < R)
    (p : positiveExteriorCylinderDomain R) :
    positiveExteriorBaseMapInv hR (positiveExteriorBaseMap hR p) = p := by
    apply Subtype.ext
    apply (exteriorBaseCylinderHomeomorph hR).injective
    change (exteriorBaseCylinderHomeomorph hR)
      ((exteriorBaseCylinderHomeomorph hR).symm
        (exteriorBaseCylinderMap hR p.1)) =
      (exteriorBaseCylinderHomeomorph hR) p.1
    rw [(exteriorBaseCylinderHomeomorph hR).apply_symm_apply,
      exteriorBaseCylinderHomeomorph_apply]

theorem positiveExteriorBaseMap_mapInv {R : ℝ} (hR : 0 < R)
    (x : positiveExteriorBase R) :
    positiveExteriorBaseMap hR (positiveExteriorBaseMapInv hR x) = x := by
    apply Subtype.ext
    change (exteriorBaseCylinderMap hR
      ((exteriorBaseCylinderHomeomorph hR).symm
        (⟨x.1, x.2.1⟩ : exteriorBase R)) : WithLp 2 (ℝ × ℝ)) = x.1
    rw [← exteriorBaseCylinderHomeomorph_apply]
    exact congrArg Subtype.val ((exteriorBaseCylinderHomeomorph hR).apply_symm_apply _)

/-- The positive quotient-cylinder carrier is exactly the open Cartesian base above. -/
def positiveExteriorBaseHomeomorph {R : ℝ} (hR : 0 < R) :
    positiveExteriorCylinderDomain R ≃ₜ positiveExteriorBase R where
  toFun := positiveExteriorBaseMap hR
  invFun := positiveExteriorBaseMapInv hR
  left_inv := positiveExteriorBaseMapInv_map hR
  right_inv := positiveExteriorBaseMap_mapInv hR
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      ((continuous_exteriorBaseCylinderMap hR).comp continuous_subtype_val)
  continuous_invFun := by
    unfold positiveExteriorBaseMapInv
    apply Continuous.subtype_mk
    exact (exteriorBaseCylinderHomeomorph hR).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)

section GeometricEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]


variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)


end GeometricEnd

end SteklovLean.RegularEndSmoothParametrization

section AxiomCheck


end AxiomCheck
