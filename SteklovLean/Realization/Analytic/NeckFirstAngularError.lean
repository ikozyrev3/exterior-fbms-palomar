module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.NeckFirstAngularPair
public import SteklovLean.Realization.Analytic.NeckFirstDNError

@[expose] public section

/-! # The actual first-pair outgoing error is a compatible C¹,α jet
The exponential bound comes from the scalar source/gauge solution, uniformly
in the choice of the cutoff `ForceProfileCutoff`. A cutoff is constructed in `Analytic.ForceProfileCutoffExists`.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def firstCircleC1Jet (ac as : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) : CircleC1Jet α :=
  ⟨finiteAngularC1Jet (Finset.univ : Finset Bool) (fun _ => 1) id
      (fun sine => if sine then as else ac) α hα,
    (mem_circleC1JetSubmodule_iff_derivative _).mpr
      (finiteAngularSource_hasDerivAt _ _ _ _ _ _)⟩

theorem firstCircleC1Jet_values (ac as : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (θ : AddCircle (2 * Real.pi)) :
    values (firstCircleC1Jet ac as α hα).val.1 θ = realCirclePair (2 * Real.pi) 1 ac as θ := by
  have h := finiteAngularSource_values (Finset.univ : Finset Bool) (fun _ => 1) id
    (fun sine => if sine then as else ac) α hα θ
  change values (finiteAngularSource (Finset.univ : Finset Bool) (fun _ => 1) id
    (fun sine => if sine then as else ac) α hα) θ = _
  simpa [show (Finset.univ : Finset Bool) = {false, true} by decide,
    realAngularMode, realCirclePair, add_comm] using! h

theorem firstCircleC1Jet_norm_bound (ac as : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    ‖firstCircleC1Jet ac as α hα‖ ≤ 2 * (|ac| + |as|) := by
  have h := norm_finiteAngularC1Jet_le (Finset.univ : Finset Bool) (fun _ => 1) id
    (by intro i hi; norm_num) (fun sine => if sine then as else ac) α hα
  change ‖finiteAngularC1Jet (Finset.univ : Finset Bool) (fun _ => 1) id
    (fun sine => if sine then as else ac) α hα‖ ≤ _
  simpa [show (Finset.univ : Finset Bool) = {false, true} by decide, mul_add] using! h

def firstAngularErrorCoefficient (χ : ForceProfileCutoff) (S a b : ℝ) (right : Bool) : ℝ :=
  (if right then (1 : ℝ) else -1) * deriv (firstEndSolution χ S a b) (if right then S else -S) -
    (if right then b else a)

def firstAngularErrorWeight (S : ℝ) : ℝ :=
  (84 + 32 * firstGrowingRatio 1) * (1 + S) * Real.exp (-2 * S)

theorem abs_firstAngularErrorCoefficient_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) (right : Bool) :
    |firstAngularErrorCoefficient χ S a b right| ≤ firstAngularErrorWeight S * (|a| + |b|) := by
  have h := firstDN_pair_exponential_error χ hS a b
  cases right <;> simp only [firstAngularErrorCoefficient, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul]
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans h
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans h

def firstAngularTraceErrorJet (χ : ForceProfileCutoff) (S ac as bc bs : ℝ) (right : Bool)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) : CircleC1Jet α :=
  firstCircleC1Jet (firstAngularErrorCoefficient χ S ac bc right)
    (firstAngularErrorCoefficient χ S as bs right) α hα

theorem firstAngularTraceErrorJet_is_actual_error (χ : ForceProfileCutoff) (S ac as bc bs : ℝ)
    (right : Bool) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (θ : AddCircle (2 * Real.pi)) :
    values (firstAngularTraceErrorJet χ S ac as bc bs right α hα).val.1 θ =
      (if right then (1 : ℝ) else -1) *
        (firstAngularClassicalPair χ S ac as bc bs).radial (if right then S else -S, θ) -
      realCirclePair (2 * Real.pi) 1 (if right then bc else ac) (if right then bs else as) θ := by
  have hr : (firstAngularClassicalPair χ S ac as bc bs).radial (if right then S else -S, θ) =
      deriv (firstEndSolution χ S ac bc) (if right then S else -S) * realAngularMode (2 * Real.pi) false 1 θ +
      deriv (firstEndSolution χ S as bs) (if right then S else -S) * realAngularMode (2 * Real.pi) true 1 θ :=
    congrArg₂ (· + ·) (firstHarmonicClassicalField_radial χ S ac bc _ false θ)
      (firstHarmonicClassicalField_radial χ S as bs _ true θ)
  rw [hr]
  have hv := firstCircleC1Jet_values (firstAngularErrorCoefficient χ S ac bc right)
    (firstAngularErrorCoefficient χ S as bs right) α hα θ
  calc
    _ = realCirclePair (2 * Real.pi) 1 (firstAngularErrorCoefficient χ S ac bc right)
        (firstAngularErrorCoefficient χ S as bs right) θ := hv
    _ = _ := by
      simp only [firstAngularErrorCoefficient, realCirclePair, realAngularMode, Bool.false_eq_true, ite_false, ite_true]
      ring_nf

theorem firstAngularTraceErrorJet_exponential_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (ac as bc bs : ℝ) (right : Bool)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    ‖firstAngularTraceErrorJet χ S ac as bc bs right α hα‖ ≤
      2 * firstAngularErrorWeight S * (|ac| + |as| + |bc| + |bs|) := by
  calc
    _ ≤ 2 * (|firstAngularErrorCoefficient χ S ac bc right| +
        |firstAngularErrorCoefficient χ S as bs right|) := firstCircleC1Jet_norm_bound _ _ α hα
    _ ≤ 2 * (firstAngularErrorWeight S * (|ac| + |bc|) +
        firstAngularErrorWeight S * (|as| + |bs|)) := mul_le_mul_of_nonneg_left
      (add_le_add (abs_firstAngularErrorCoefficient_bound χ hS ac bc right)
        (abs_firstAngularErrorCoefficient_bound χ hS as bs right)) (by norm_num)
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
