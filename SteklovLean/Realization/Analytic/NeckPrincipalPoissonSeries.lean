module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHalfCylinder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonModeResponse
public import SteklovLean.Realization.Analytic.NeckHigherBoundaryReconstruction

@[expose] public section

/-! # Exact Fourier series of the genuine principal Poisson extension -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_677f2ae8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleC2HigherBoundarySum_eq_self {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α)
    (hf : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0) :
    circleC2HigherBoundarySum f = f.val.1 := by
  rw [circleC2HigherBoundarySum_eq_high hα]
  apply ContinuousMap.ext
  exact congrFun (circleHighPart_eq_self_of_low_moments f.val.1 hf)

theorem circlePoissonFamily_boundaryTerm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {α : ℝ≥0} (f : CircleC2Jet α) (sine : Bool) (k : ℕ) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonFamily r (circleC2HigherBoundaryTerm f sine k) θ =
      circleC2RealCoefficient f sine (k+2) * r^(k+2) *
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) θ := by
  have ht : circleC2HigherBoundaryTerm f sine k =
      circleC2RealCoefficient f sine (k+2) • circleC2ModeValue (k+2) sine := by
    ext
    rfl
  rw [ht,map_smul,circlePoissonFamily_mode hr0 hr1]
  change circleC2RealCoefficient f sine (k+2) *
    (r^(k+2) * realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) θ) = _
  ring

/-- The Poisson continuation of genuine high boundary data is the actual
exponentially damped Fourier series, also at height zero. -/
theorem hasSum_halfCylinderPoisson_high {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α)
    (hf : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0)
    (p : Set.Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    HasSum (fun k : ℕ =>
      (circleC2RealCoefficient f false (k+2) * Real.exp (-((k+2 : ℕ) : ℝ)*p.1.val) *
        realAngularMode (2 * Real.pi) false ((k+2 : ℕ) : ℤ) p.2) +
      (circleC2RealCoefficient f true (k+2) * Real.exp (-((k+2 : ℕ) : ℝ)*p.1.val) *
        realAngularMode (2 * Real.pi) true ((k+2 : ℕ) : ℤ) p.2))
      (halfCylinderPoisson f.val.1 p) := by
  let ev := (ContinuousMap.evalCLM ℝ p.2).comp (circlePoissonFamily (Real.exp (-p.1.val)))
  have hs := ev.hasSum (hasSum_circleC2BoundaryPairTerm hα f)
  rw [circleC2HigherBoundarySum_eq_self hα f hf] at hs
  change HasSum (fun k => circlePoissonFamily (Real.exp (-p.1.val))
    (circleC2BoundaryPairTerm f k) p.2) (halfCylinderPoisson f.val.1 p) at hs
  apply hs.congr_fun
  intro k
  simp only [circleC2BoundaryPairTerm,map_add,ContinuousMap.add_apply]
  rw [circlePoissonFamily_boundaryTerm (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.1.property)),
    circlePoissonFamily_boundaryTerm (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.1.property)), ← Real.exp_nat_mul]
  have he : ((k+2 : ℕ) : ℝ) * -p.1.val = -((k+2 : ℕ) : ℝ)*p.1.val := by ring
  simp only [he]

end Steklov.Realization.Analytic.Neck
