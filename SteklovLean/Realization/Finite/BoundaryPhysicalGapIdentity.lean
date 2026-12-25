module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BoundaryFiniteHalfDiskAssembly
public import SteklovLean.Realization.Finite.DoublingResidualNormalization
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The actual opposite-graph half gap is the complete source field used in
its physical expansion, including the radial background and every pole. -/
theorem finiteDoublingVerticalHalfGap_eq_all_native_sources {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (τ d : ℝ) (A : FiniteDoublingData c I J) (j : J)
    (u : ℝ × ℝ) (hu : 0 ≤ u.1) :
    let θ := Real.Angle.toReal (A.boundaryAngle j : Real.Angle)
    finiteDoublingVerticalHalfGapPullback θ τ d A u =
      τ * (nativeBoundaryVerticalDenom c θ u *
        (A.boundaryWeight j * boundaryCylinderPolePullback c (A.boundaryAngle j)
            (Real.artanh c+u.1) u.2 +
          nativeSeparatedBoundarySum (c := c) (A.boundaryAngle j)
            (fun k : {k : J // k ≠ j} => A.boundaryAngle k.1)
            (fun k : {k : J // k ≠ j} => A.boundaryWeight k.1) u +
          nativeInteriorBoundarySum (A.boundaryAngle j) A.fullPole A.fullWeight u +
          (A.background/d)*upsilon c (Real.artanh c+u.1))) := by
  classical
  dsimp only
  let θ := Real.Angle.toReal (A.boundaryAngle j : Real.Angle)
  let vo : {k : J // k ≠ j} → AddCircle (2*Real.pi) := fun k => A.boundaryAngle k.1
  let zo : {k : J // k ≠ j} → ℝ := fun k => A.boundaryWeight k.1
  let F := nativeSeparatedFiniteField (A.boundaryAngle j) A.fullPole vo A.fullWeight zo (A.background/d)
  have hθ : (θ : AddCircle (2*Real.pi)) = A.boundaryAngle j := Real.Angle.coe_toReal _
  have ht : Real.artanh c ≤ Real.artanh c+u.1 := by linarith
  have hgap : finiteDoublingVerticalHalfGapPullback θ τ d A u = τ*nativeBoundaryVerticalDenom c θ u*
      (A.boundaryWeight j*boundaryCylinderPolePullback c (A.boundaryAngle j)
        (Real.artanh c+u.1) u.2 + F u) := by
    unfold finiteDoublingVerticalHalfGapPullback
    rw [dite_eq_left ht]
    dsimp only
    unfold finiteDoublingBridgeUpperGraph finiteDoublingBridgeLowerGraph finiteDoublingField
    rw [normalizedFiniteDoublingField_eq_nativeField,
      articleNativeFiniteField_split_boundary A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight (A.background/d) j]
    dsimp [nativeBoundaryVerticalDenom,F,vo,zo,nativeSeparatedFiniteField]
    rw [dite_eq_left hu,boundaryCylinderPolePullback,dite_eq_left ht]
    rw [hθ]
    ring
  rw [hgap,show F u = _ from nativeSeparatedFiniteField_eq_parts _ _ _ _ _ _ _ hu]
  dsimp [vo,zo]
  ring

/-- The diagonal constant in the source expansion is exactly the regular
value appearing in the finite height equation. -/
theorem finiteDoublingBoundaryRegularPart_eq_all_native_values {c d : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (hc : 0 < c) (hc1 : c < 1) (A : FiniteDoublingData c I J) (j : J) :
    finiteDoublingBoundaryRegularPart d A j (boundaryCylinderPoint c (A.boundaryAngle j)) =
      A.boundaryWeight j * boundaryCylinderPoleRegularPart c (A.boundaryAngle j)
        (boundaryCylinderPoint c (A.boundaryAngle j)) +
      A.background/d +
      nativeSeparatedBoundarySum (c := c) (A.boundaryAngle j)
        (fun k : {k : J // k ≠ j} => A.boundaryAngle k.1)
        (fun k : {k : J // k ≠ j} => A.boundaryWeight k.1) 0 +
      nativeInteriorBoundarySum (A.boundaryAngle j) A.fullPole A.fullWeight 0 := by
  classical
  rw [finiteDoublingBoundaryRegularPart_diagonal_omitted_field]
  simp [articleNativeFiniteField,nativeSeparatedBoundarySum,nativeInteriorBoundarySum,
    boundaryCylinderPoint,upsilon_boundary hc hc1]
  ring

/-- Height matching converts the complete constant and the selected pole's
physical logarithm into the waist logarithm, retaining the literal half-tail. -/
theorem finiteDoublingBoundaryHeight_matched_log {c τ d : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (hc : 0 < c) (hc1 : c < 1) (hτ : 0 < τ) (hd : d ≠ 0)
    (A : FiniteDoublingData c I J) (j : J) (hw : 0 < A.boundaryWeight j)
    (hh : finiteDoublingBoundaryHeightResidual (d*Real.log τ) d A j = 0)
    {R : ℝ} (hR : 0 < R) (tail : ℝ) :
    τ*(A.boundaryWeight j*(Real.log R-Real.log c+tail+
        boundaryCylinderPoleRegularPart c (A.boundaryAngle j)
          (boundaryCylinderPoint c (A.boundaryAngle j))) +
      A.background/d +
      nativeSeparatedBoundarySum (c := c) (A.boundaryAngle j)
        (fun k : {k : J // k ≠ j} => A.boundaryAngle k.1)
        (fun k : {k : J // k ≠ j} => A.boundaryWeight k.1) 0 +
      nativeInteriorBoundarySum (A.boundaryAngle j) A.fullPole A.fullWeight 0) =
      (τ*A.boundaryWeight j)*Real.log (2*R/(τ*A.boundaryWeight j)) +
        (τ*A.boundaryWeight j)*tail := by
  have ha : 0 < τ*A.boundaryWeight j := mul_pos hτ hw
  have hh' := (finiteDoublingBoundaryHeightResidual_eq_zero_iff hc hτ hd A j hw).mp hh
  rw [finiteDoublingBoundaryRegularPart_eq_all_native_values hc hc1 A j] at hh'
  have hlogc : Real.log (2*c/(τ*A.boundaryWeight j)) =
      Real.log (2/(τ*A.boundaryWeight j)) + Real.log c := by
    have he : 2*c/(τ*A.boundaryWeight j) = (2/(τ*A.boundaryWeight j))*c := by ring
    rw [he,Real.log_mul (div_ne_zero (by norm_num) ha.ne') hc.ne']
  have hlogR : Real.log (2*R/(τ*A.boundaryWeight j)) =
      Real.log (2/(τ*A.boundaryWeight j)) + Real.log R := by
    have he : 2*R/(τ*A.boundaryWeight j) = (2/(τ*A.boundaryWeight j))*R := by ring
    rw [he,Real.log_mul (div_ne_zero (by norm_num) ha.ne') hR.ne']
  rw [hlogc] at hh'
  rw [hlogR]
  nlinarith


end SteklovLean.Realization.Finite
