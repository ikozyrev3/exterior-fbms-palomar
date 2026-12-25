module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BoundaryForceDerivativeExpansion

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The tangential derivative coefficients from the actual native pole
pullbacks sum to the original boundary force times its source weight. The
boundary lifts may be any representatives of the exact source separations. -/
theorem finiteDoublingBoundaryForce_eq_nativePhysicalJet {c d : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective A.boundaryAngle)
    (ht : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ))
    (j : J) (hw : A.boundaryWeight j ≠ 0)
    (ψ : {k : J // k ≠ j} → ℝ)
    (hphase : ∀ k, A.boundaryAngle k.1+(ψ k : AddCircle (2*Real.pi)) = A.boundaryAngle j) :
    (∑ k : {k : J // k ≠ j}, A.boundaryWeight k.1 *
      deriv (fun y => boundaryCylinderPolePullback c (A.boundaryAngle k.1) (Real.artanh c) y) (ψ k)) +
    (∑ i, A.fullWeight i * deriv (fun y => interiorCylinderPolePullback c (A.fullPole i) (Real.artanh c) y)
      (Real.Angle.toReal (A.boundaryAngle j-(A.fullPole i).1.2))) =
      A.boundaryWeight j*finiteDoublingBoundaryForce d A j := by
  classical
  have hb (k : {k : J // k ≠ j}) :
      deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension c (A.boundaryAngle k.1)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0 =
      deriv (fun y => boundaryCylinderPolePullback c (A.boundaryAngle k.1) (Real.artanh c) y) (ψ k) := by
    have he : (fun phi : ℝ => boundaryCylinderPoleFieldExtension c (A.boundaryAngle k.1)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) =
        (fun phi : ℝ => boundaryCylinderPolePullback c (A.boundaryAngle k.1) (Real.artanh c) (ψ k+phi)) := by
      funext phi
      rw [boundaryCylinderPolePullback,dite_eq_left le_rfl]
      dsimp [boundaryCylinderPoint]
      congr 1
      simp [← add_assoc,hphase k]
    rw [he,deriv_comp_const_add,add_zero]
  have hi (i : I) :
      deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension c (A.fullPole i)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0 =
      deriv (fun y => interiorCylinderPolePullback c (A.fullPole i) (Real.artanh c) y)
        (Real.Angle.toReal (A.boundaryAngle j-(A.fullPole i).1.2)) := by
    let α := Real.Angle.toReal (A.boundaryAngle j-(A.fullPole i).1.2)
    have hα : (A.fullPole i).1.2+(α : AddCircle (2*Real.pi)) = A.boundaryAngle j := by
      have hh : (α : AddCircle (2*Real.pi)) = A.boundaryAngle j-(A.fullPole i).1.2 := Real.Angle.coe_toReal _
      rw [hh]
      abel
    have he : (fun phi : ℝ => interiorCylinderPoleFieldExtension c (A.fullPole i)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) =
        (fun phi : ℝ => interiorCylinderPolePullback c (A.fullPole i) (Real.artanh c) (α+phi)) := by
      funext phi
      rw [interiorCylinderPolePullback,dite_eq_left le_rfl]
      dsimp [boundaryCylinderPoint]
      congr 1
      simp [← add_assoc,hα]
    rw [he,deriv_comp_const_add,add_zero]
  have hsum : (∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*deriv (fun phi : ℝ =>
      boundaryCylinderPoleFieldExtension c (A.boundaryAngle k)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0) =
      ∑ k : {k : J // k ≠ j}, A.boundaryWeight k.1 *
        deriv (fun y => boundaryCylinderPolePullback c (A.boundaryAngle k.1) (Real.artanh c) y) (ψ k) := by
    rw [Finset.sum_subtype (s := Finset.univ.erase j) (p := fun k : J => k ≠ j)
      (F := inferInstance) (by intro k; simp) _]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hb k]
  have h := finiteDoublingBoundaryForce_derivative_sum hc hc1 d A hinj ht j
  field_simp at h
  have herase : @Finset.erase J (Classical.decEq J) Finset.univ j =
      @Finset.erase J (inferInstance : DecidableEq J) Finset.univ j := by
    ext k
    simp
  rw [herase] at h
  rw [← hsum]
  simp_rw [← hi]
  simpa only [mul_comm] using h.symm


end SteklovLean.Realization.Finite
