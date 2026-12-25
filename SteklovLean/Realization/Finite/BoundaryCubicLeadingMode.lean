module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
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
public import SteklovLean.Realization.Finite.BoundaryPoleTwoVariableModes

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance localInstance_1ffa5ee9_1 : NormedAddCommGroup ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Coefficient of the universal inverse-cubic mode of the true boundary
pole, retaining the original radial Jacobi dependence. -/
def boundaryCubicPrincipalCoefficient (c t : ℝ) : ℝ :=
  criticality c+4*c^2-2*c*radialW t

/-- The exact remainder after removing the inverse-cubic leading mode. -/
theorem boundaryPoleCubicCoefficient_principal_identity {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundaryPoleCubicCoefficient c n t + boundaryCubicPrincipalCoefficient c t/(n:ℝ)^3 =
      (criticality c*(2*c-radialW t)*(n:ℝ) +
        boundaryCubicPrincipalCoefficient c t*(2*c*(n:ℝ)-criticality c)) /
          ((n:ℝ)^3*greenModeNu c n) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hnu : greenModeNu c n ≠ 0 := (greenModeNu_pos hc hn).ne'
  unfold boundaryPoleCubicCoefficient boundaryCubicPrincipalCoefficient
  field_simp
  dsimp [greenModeNu]
  ring


/-- Uniform bound for the explicit inverse-cubic principal coefficient. -/
theorem boundaryCubicPrincipalCoefficient_abs_le {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (t : ℝ) :
    |boundaryCubicPrincipalCoefficient c t| ≤ 7 := by
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hW := radialW_abs_le_one t
  have hcw : |2*c*radialW t| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (by linarith : 0 ≤ c)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show c ≤ 1 by linarith)) (abs_nonneg (radialW t))]
  have hcrit' := abs_le.mp hcrit
  have hcw' := abs_le.mp hcw
  dsimp [boundaryCubicPrincipalCoefficient]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg c]


end SteklovLean.Realization.Finite
