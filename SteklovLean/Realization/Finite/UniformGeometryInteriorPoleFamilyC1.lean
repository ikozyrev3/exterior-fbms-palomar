module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.UniformGeometryArticlePoleJets

@[expose] public section

/-! First-jet bounds for finite weighted families of actual interior cylinder
Green poles on one common target chart. Each summand retains its own native
source angle and radial offset; the common target angle is represented
relative to that source only in the local pole chart. -/

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite

/-- Explicitly expose the standard angle structure on the native quotient
circle when a theorem needs its canonical real representative. -/
def finitePoleCircleAngle (a : AddCircle (2 * Real.pi)) : Real.Angle := a

/-- Exact source and target coordinates for the native interior cylinder
separation, before applying the common angle normalization used by the
relative compact carrier. -/
def finitePoleTargetSourceCoordinates (targetHeight sourceHeight targetAngle : ℝ)
    (sourceAngle : AddCircle (2 * Real.pi)) : ArticlePoleCoordinates :=
  ((targetHeight, sourceHeight),
    (targetAngle, Real.Angle.toReal (finitePoleCircleAngle sourceAngle)))

/-- A native two-point pullback depends on the target angle only through its
actual quotient-circle point. -/
theorem interiorCylinderTwoPointPullback_eq_of_same_native_target
    {c t s phi psi : ℝ} (base α : AddCircle (2 * Real.pi))
    (hphi : base + (phi : AddCircle (2 * Real.pi)) = α)
    (hpsi : base + (psi : AddCircle (2 * Real.pi)) = α) :
    interiorCylinderTwoPointPullback c base t s phi =
      interiorCylinderTwoPointPullback c base t s psi := by
  unfold interiorCylinderTwoPointPullback
  by_cases hs : Real.artanh c < s
  · by_cases ht : Real.artanh c ≤ t
    · simp [hs, ht, twoPointNativeEvaluation, hphi, hpsi]
    · simp [hs, ht]
  · simp [hs]

/-- The actual finite weighted family of interior pole fields in a common
real target chart. The source of each summand is the original cylinder point
at height `H(d)+sourceOffset d i` and angle `sourceAngle d i`; its target is
the original cylinder point at height `H(d)+x.1` and native angle `x.2`.
The source-relative real lift is used only to evaluate that exact quotient
angle in `interiorCylinderTwoAnglePullback`. -/
def finiteInteriorCylinderPolePullbackSumLift
    {I : Type*} [Fintype I]
    (d : ℝ) (sourceOffset : I → ℝ) (sourceAngle : I → AddCircle (2 * Real.pi))
    (weight : I → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ i, weight i * interiorCylinderTwoAnglePullback
    (realizationCriticalParameter d) (sourceAngle i)
    (realizationCriticalHeight d + x.1)
    (realizationCriticalHeight d + sourceOffset i)
    (x.2 - Real.Angle.toReal (finitePoleCircleAngle (sourceAngle i))) 0


end SteklovLean.Realization.Finite


