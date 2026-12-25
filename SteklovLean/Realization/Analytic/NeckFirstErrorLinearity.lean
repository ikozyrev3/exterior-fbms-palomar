module

public import SteklovLean.Realization.Analytic.Holder.FiniteCircleLinearity
public import SteklovLean.Realization.Analytic.NeckBoundaryErrorLinearity
public import SteklovLean.Realization.Analytic.NeckFirstDirichletJetMap

@[expose] public section

/-! # Linearity of the genuine first-mode trace error -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

theorem circleC2RealCoefficient_add {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) (n : ℕ) :
    circleC2RealCoefficient (f + g) sine n = circleC2RealCoefficient f sine n + circleC2RealCoefficient g sine n := by
  have h := angularMoment_continuous_add f.val.1 g.val.1 sine (n : ℤ)
  change 2 * angularMoment (2 * Real.pi) (f.val.1 + g.val.1) sine (n : ℤ) =
    2 * angularMoment (2 * Real.pi) f.val.1 sine (n : ℤ) + 2 * angularMoment (2 * Real.pi) g.val.1 sine (n : ℤ)
  rw [h]
  ring

theorem circleC2RealCoefficient_smul {α : ℝ≥0} (f : CircleC2Jet α) (c : ℝ) (sine : Bool) (n : ℕ) :
    circleC2RealCoefficient (c • f) sine n = c * circleC2RealCoefficient f sine n := by
  have h := angularMoment_continuous_smul f.val.1 c sine (n : ℤ)
  change 2 * angularMoment (2 * Real.pi) (c • f.val.1) sine (n : ℤ) =
    c * (2 * angularMoment (2 * Real.pi) f.val.1 sine (n : ℤ))
  rw [h]
  ring

theorem firstCircleC1Jet_add (a b c d : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    firstCircleC1Jet (a + c) (b + d) α hα = firstCircleC1Jet a b α hα + firstCircleC1Jet c d α hα := by
  apply Subtype.ext
  change finiteAngularC1Jet (Finset.univ : Finset Bool) (fun _ => 1) id
    (fun sine => if sine then b + d else a + c) α hα =
    finiteAngularC1Jet (Finset.univ : Finset Bool) (fun _ => 1) id (fun sine => if sine then b else a) α hα +
    finiteAngularC1Jet (Finset.univ : Finset Bool) (fun _ => 1) id (fun sine => if sine then d else c) α hα
  rw [← finiteAngularC1Jet_add]
  congr 1
  funext sine
  cases sine <;> rfl

theorem firstCircleC1Jet_smul (a b c : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    firstCircleC1Jet (c * a) (c * b) α hα = c • firstCircleC1Jet a b α hα := by
  apply Subtype.ext
  change finiteAngularC1Jet (Finset.univ : Finset Bool) (fun _ => 1) id
    (fun sine => if sine then c * b else c * a) α hα =
    c • finiteAngularC1Jet (Finset.univ : Finset Bool) (fun _ => 1) id (fun sine => if sine then b else a) α hα
  rw [← finiteAngularC1Jet_smul]
  congr 1
  funext sine
  cases sine <;> rfl

theorem firstAngularErrorCoefficient_add (χ : ForceProfileCutoff) (S a b c d : ℝ) (right : Bool) :
    firstAngularErrorCoefficient χ S (a + c) (b + d) right =
      firstAngularErrorCoefficient χ S a b right + firstAngularErrorCoefficient χ S c d right := by
  unfold firstAngularErrorCoefficient
  rw [(hasDerivAt_firstEndSolution χ S (a + c) (b + d) _).deriv,
    (hasDerivAt_firstEndSolution χ S a b _).deriv, (hasDerivAt_firstEndSolution χ S c d _).deriv]
  unfold firstEndSolutionDerivative firstEndCoefficient firstEndOddCoefficient
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem firstAngularErrorCoefficient_smul (χ : ForceProfileCutoff) (S a b c : ℝ) (right : Bool) :
    firstAngularErrorCoefficient χ S (c * a) (c * b) right = c * firstAngularErrorCoefficient χ S a b right := by
  unfold firstAngularErrorCoefficient
  rw [(hasDerivAt_firstEndSolution χ S (c * a) (c * b) _).deriv, (hasDerivAt_firstEndSolution χ S a b _).deriv]
  unfold firstEndSolutionDerivative firstEndCoefficient firstEndOddCoefficient
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem firstDirichletErrorJetMap_add (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g f' g' : CircleC2Jet α) (right : Bool) :
    firstDirichletErrorJetMap χ S hα (f + f') (g + g') right =
      firstDirichletErrorJetMap χ S hα f g right + firstDirichletErrorJetMap χ S hα f' g' right := by
  unfold firstDirichletErrorJetMap firstAngularTraceErrorJet
  rw [← firstCircleC1Jet_add]
  congr 1 <;> rw [circleC2RealCoefficient_add, circleC2RealCoefficient_add, firstAngularErrorCoefficient_add]

theorem firstDirichletErrorJetMap_smul (χ : ForceProfileCutoff) (S c : ℝ) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (right : Bool) :
    firstDirichletErrorJetMap χ S hα (c • f) (c • g) right = c • firstDirichletErrorJetMap χ S hα f g right := by
  unfold firstDirichletErrorJetMap firstAngularTraceErrorJet
  rw [← firstCircleC1Jet_smul]
  congr 1 <;> rw [circleC2RealCoefficient_smul, circleC2RealCoefficient_smul, firstAngularErrorCoefficient_smul]

end Steklov.Realization.Analytic.Neck
