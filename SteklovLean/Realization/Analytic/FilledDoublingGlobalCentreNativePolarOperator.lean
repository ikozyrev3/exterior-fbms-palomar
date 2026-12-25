module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreNativePolarOperator
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCentreOperatorReading
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCentrePolarCoefficients
public import SteklovLean.Realization.Analytic.HoleCartesianPolarOperator
public import SteklovLean.Realization.Analytic.HoleJointResidualSlices

@[expose] public section

/-! Actual global polar operator on explicitly admissible physical points. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_00ea67ba_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledDoublingCentreNativeGlobalPhysicalOperator_polar {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hs : 0<s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (x : Icc (1 : ℝ) 2) (θ : ℝ) {u : (ℝ × ℝ) → ℝ}
    (hu : ContDiffAt ℝ 2 u (realPolarPoint (s*x.val) θ))
    (hp : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) (x,(θ : AddCircle (2*Real.pi)))) :
    filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t.val) hd0 hd (t.val,θ0) u
      (realPolarPoint (s*x.val) θ)=
      holePolarOperatorValue
        (holeDyadicSourceSlice (filledDoublingGlobalCentreRadialDriftSource hd0 hd t hs.le hα1) x)
        (holeDyadicSourceSlice (filledDoublingGlobalCentreAngularDriftSource hd0 hd t hs.le hα1) x)
        (holeDyadicSourceSlice (filledDoublingGlobalCentrePotentialSource hd0 hd t hs.le hα1) x)
        (holeCartesianPolarValue u) (s*x.val) θ := by
  let p : HoleDyadicCylinder := (x,(θ : AddCircle (2*Real.pi)))
  let b := values (filledDoublingGlobalCentreDriftSource hd0 hd t hs.le hα1) p
  let v := values (filledDoublingGlobalCentrePotentialSource hd0 hd t hs.le hα1) p
  have hreg : ContDiffAt ℝ 2 u (holeDyadicPhysicalCoordinates s p) := by
    rw [holeDyadicPhysicalCoordinates_real]
    exact hu
  have hn := filledDoublingCentreNativeGlobalPhysicalOperator_source_formula hd0 hd t θ0 hs.le hα1 p hreg hp
  change filledDoublingCentreNativeGlobalPhysicalOperator hd0 hd (t.val,θ0) u (holeDyadicPhysicalCoordinates s p)=
    realCartesianLaplacian u (holeDyadicPhysicalCoordinates s p)+
    b*deriv (fun y => u (y,(holeDyadicPhysicalCoordinates s p).2)) (holeDyadicPhysicalCoordinates s p).1+
    v*u (holeDyadicPhysicalCoordinates s p) at hn
  rw [holeDyadicPhysicalCoordinates_real] at hn
  have hbr : values (holeDyadicSourceSlice (filledDoublingGlobalCentreRadialDriftSource hd0 hd t hs.le hα1) x)
      (θ : AddCircle (2*Real.pi))=b*Real.cos θ := by
    change b*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi))=_
    rw [circleFirstCosine_real]
  have hbθ : values (holeDyadicSourceSlice (filledDoublingGlobalCentreAngularDriftSource hd0 hd t hs.le hα1) x)
      (θ : AddCircle (2*Real.pi))=-b*Real.sin θ := by
    change -(b*circleSine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))=_
    rw [circleFirstSine_real]
    ring
  have hV : values (holeDyadicSourceSlice (filledDoublingGlobalCentrePotentialSource hd0 hd t hs.le hα1) x)
      (θ : AddCircle (2*Real.pi))=v := rfl
  have hr : s*x.val≠0 := ne_of_gt (mul_pos hs (by linarith [x.property.1]))
  exact hn.trans (holeCartesianPolarOperator_eq _ _ _ hr hu hbr hbθ hV).symm


end Steklov.Realization.Analytic
