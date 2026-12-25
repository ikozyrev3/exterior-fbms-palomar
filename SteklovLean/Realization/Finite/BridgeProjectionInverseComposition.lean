module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder
public import SteklovLean.Realization.Finite.QuadraticLogPoleJets

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def inversePoleCoordinatesCLM : (ℝ × ℝ) →L[ℝ] Plane :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearMap.comp
    Complex.equivRealProdCLM.symm.toContinuousLinearMap

theorem poleCoordinates_inverse (x : ℝ × ℝ) :
    polePlaneCoordinates (inversePoleCoordinatesCLM x) = x := by
  change (Complex.equivRealProdCLM (Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (Complex.equivRealProdCLM.symm x)))) = x
  simp

theorem inversePoleCoordinates_norm_bounds (x : ℝ × ℝ) :
    ‖x‖ ≤ ‖inversePoleCoordinatesCLM x‖ ∧ ‖inversePoleCoordinatesCLM x‖ ≤ 2*‖x‖ := by
  have h := physicalRadiusFlatDisplacement_norm_bounds x
  have hh := polePlaneCoordinates_norm (inversePoleCoordinatesCLM x)
  rw [poleCoordinates_inverse] at hh
  change physicalRadiusFlatDisplacement x = ‖inversePoleCoordinatesCLM x‖ at hh
  rw [← hh]
  exact h

end SteklovLean.Realization.Finite.BridgeScale


