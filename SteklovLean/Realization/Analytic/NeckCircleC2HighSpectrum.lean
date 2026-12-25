module

public import SteklovLean.Realization.Analytic.NeckCircleC2HighProjection

@[expose] public section

/-! # Exact identity and coefficient preservation of the genuine higher projection -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_6f52124d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem circleC2RealCoefficient_highProjection {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (sine : Bool) {n : ℕ} (hn : 2 ≤ n) :
    circleC2RealCoefficient (circleC2HighCLM hα1 f) sine n = circleC2RealCoefficient f sine n := by
  have he : (fun θ => (((circleC2HighCLM hα1 f).val.1 θ : ℝ) : ℂ)) =
      (fun θ => (circleHighPart (2 * Real.pi) f.val.1 θ : ℂ)) := by
    funext θ
    rw [circleC2HighCLM_value]
  have hc : fourierCoeff (fun θ => (((circleC2HighCLM hα1 f).val.1 θ : ℝ) : ℂ)) (n : ℤ) =
      fourierCoeff (fun θ => (f.val.1 θ : ℂ)) (n : ℤ) := by
    rw [he,fourierCoeff_circleHighPart (2 * Real.pi) f.val.1.continuous]
    simp only [show ¬((n : ℤ) = 0 ∨ (n : ℤ) = 1 ∨ (n : ℤ) = -1) by omega,ite_false]
  unfold circleC2RealCoefficient
  rw [angularMoment_fourierCoeff (2 * Real.pi) (circleC2HighCLM hα1 f).val.1.continuous,
    angularMoment_fourierCoeff (2 * Real.pi) f.val.1.continuous,hc]

theorem homogeneousHigherTerm_highProjection {S : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    homogeneousHigherTerm (S := S) (circleC2HighCLM hα1 f) (circleC2HighCLM hα1 g) sine k =
      homogeneousHigherTerm f g sine k := by
  apply ContinuousMap.ext
  intro p
  change modeDirichlet ((k+2 : ℕ) : ℝ) S
      (circleC2RealCoefficient (circleC2HighCLM hα1 f) sine (k+2))
      (circleC2RealCoefficient (circleC2HighCLM hα1 g) sine (k+2)) p.1.val * _ = _
  rw [circleC2RealCoefficient_highProjection hα1 f sine (by omega),
    circleC2RealCoefficient_highProjection hα1 g sine (by omega)]
  rfl

theorem homogeneousHigherSumAll_highProjection (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) :
    homogeneousHigherSumAll S (circleC2HighCLM hα1 f) (circleC2HighCLM hα1 g) = homogeneousHigherSumAll S f g := by
  have he (sine : Bool) : homogeneousHigherSum S (circleC2HighCLM hα1 f) (circleC2HighCLM hα1 g) sine =
      homogeneousHigherSum S f g sine := by
    apply tsum_congr
    intro k
    exact homogeneousHigherTerm_highProjection hα1 f g sine k
  exact congrArg₂ (fun x y : C(AngularCylinder S,ℝ) => x+y) (he false) (he true)

end Steklov.Realization.Analytic.Neck
