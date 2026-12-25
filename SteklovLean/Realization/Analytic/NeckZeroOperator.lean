module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import SteklovLean.Realization.Analytic.Holder.IntervalJetExt
public import SteklovLean.Realization.Analytic.Holder.IntervalJetOfFunction
public import SteklovLean.Realization.Analytic.NeckZeroHolder
public import SteklovLean.Realization.Analytic.NeckZeroLinearity

@[expose] public section

/-! # Bounded linear zero-mode particular solution in complete carriers
The waist-based integral yields zero Cauchy data at the waist, not zero end
values. The bound is polynomial in S. The higher-mode import supplies the
canonical norm instance for source-to-jet operators, not a zero-mode inverse.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem zero_source_holder_abs {S : ℝ} {α : ℝ≥0}
    (q : Source (Interval (-S) S) α) (x y : Interval (-S) S) :
    |values q x - values q y| ≤ ‖q‖ * |(x : ℝ) - y| ^ (α : ℝ) := by
  simpa only [Subtype.dist_eq, Real.dist_eq] using values_holder_bound q x y

def zeroModeJet {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) : IntervalJet (show -S ≤ S by linarith) α := by
  let u := finiteZeroSolution hS.le (values q)
  have hu : ContDiff ℝ 2 u := contDiff_two_finiteZeroSolution hS.le (values q).continuous
  have hH : ∀ x y : Interval (-S) S,
      |deriv (deriv u) x - deriv (deriv u) y| ≤
        (‖q‖ + 16 * (1 + S) ^ 2 * ‖q‖) * dist (x : ℝ) y ^ (α : ℝ) := by
    intro x y
    simpa only [Real.dist_eq] using second_deriv_holder hS.le (norm_nonneg q) (norm_nonneg q)
      α.coe_nonneg hα (values q).continuous (abs_values_le_norm q) (zero_source_holder_abs q) x y
  exact jetOfFunction (by linarith) α u hu _ hH

@[simp] theorem zeroModeJet_value {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) (t : Interval (-S) S) :
    jetFunction (zeroModeJet hS α hα q) t = finiteZeroSolution hS.le (values q) t := by
  simp only [zeroModeJet, jetOfFunction_value]

@[simp] theorem zeroModeJet_first {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) (t : Interval (-S) S) :
    jetFirst (zeroModeJet hS α hα q) t = deriv (finiteZeroSolution hS.le (values q)) t := by
  simp only [zeroModeJet, jetOfFunction_first]

@[simp] theorem zeroModeJet_second {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) (t : Interval (-S) S) :
    jetSecond (zeroModeJet hS α hα q) t = deriv (deriv (finiteZeroSolution hS.le (values q))) t := by
  simp only [zeroModeJet, jetOfFunction_second]

theorem zeroModeJet_equation {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) (t : Interval (-S) S) :
    jetSecond (zeroModeJet hS α hα q) t + 2 * neckPotential t * jetFunction (zeroModeJet hS α hα q) t =
      values q t := by
  rw [zeroModeJet_second, zeroModeJet_value]
  exact finiteZeroSolution_equation hS.le (values q).continuous t

theorem zeroModeJet_waist {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) :
    jetFunction (zeroModeJet hS α hα q) 0 = 0 ∧ jetFirst (zeroModeJet hS α hα q) 0 = 0 := by
  have ht : (0 : ℝ) ∈ Interval (-S) S := ⟨by linarith, hS.le⟩
  have h0 := zeroModeJet_value hS α hα q ⟨0, ht⟩
  have h1 := zeroModeJet_first hS α hα q ⟨0, ht⟩
  exact ⟨h0.trans (finiteZeroSolution_waist hS.le _),
    h1.trans (finiteZeroSolution_deriv_waist hS.le (values q).continuous)⟩

theorem zero_component_bounds {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : Source (Interval (-S) S) α) (t : Interval (-S) S) :
    |finiteZeroSolution hS.le (values q) t| ≤ 8 * (1 + S) ^ 2 * ‖q‖ ∧
    |deriv (finiteZeroSolution hS.le (values q)) t| ≤ 8 * (1 + S) ^ 2 * ‖q‖ ∧
    |deriv (deriv (finiteZeroSolution hS.le (values q))) t| ≤ 8 * (1 + S) ^ 2 * ‖q‖ := by
  have h := finiteZeroSolution_c2_bound hS.le (norm_nonneg q) (values q).continuous (abs_values_le_norm q) t
  have h0 := abs_nonneg (finiteZeroSolution hS.le (values q) (t : ℝ))
  have h1 := abs_nonneg (deriv (finiteZeroSolution hS.le (values q)) (t : ℝ))
  have h2 := abs_nonneg (deriv (deriv (finiteZeroSolution hS.le (values q))) (t : ℝ))
  exact ⟨by linarith, by linarith, by linarith⟩

theorem norm_zeroModeJet_le {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) :
    ‖zeroModeJet hS α hα q‖ ≤ (1 + 16 * (1 + S) ^ 2) * ‖q‖ := by
  have hn : ‖zeroModeJet hS α hα q‖ ≤ max (8 * (1 + S) ^ 2 * ‖q‖)
      (max (8 * (1 + S) ^ 2 * ‖q‖)
        (max (8 * (1 + S) ^ 2 * ‖q‖) (‖q‖ + 16 * (1 + S) ^ 2 * ‖q‖))) := by
    unfold zeroModeJet
    apply norm_jetOfFunction_le
    · positivity
    · positivity
    · positivity
    · positivity
    · exact fun t => (zero_component_bounds hS q t).1
    · exact fun t => (zero_component_bounds hS q t).2.1
    · exact fun t => (zero_component_bounds hS q t).2.2
  have hbound : 8 * (1 + S) ^ 2 * ‖q‖ ≤ ‖q‖ + 16 * (1 + S) ^ 2 * ‖q‖ := by
    nlinarith [norm_nonneg q, mul_nonneg (sq_nonneg (1 + S)) (norm_nonneg q)]
  have hm := max_le hbound (max_le hbound (max_le hbound le_rfl))
  nlinarith [hn.trans hm]

theorem zeroModeJet_add {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q r : Source (Interval (-S) S) α) :
    zeroModeJet hS α hα (q + r) = zeroModeJet hS α hα q + zeroModeJet hS α hα r := by
  apply intervalJet_ext (show -S < S by linarith)
  intro t
  change finiteZeroSolution hS.le (values (q + r)) t =
    finiteZeroSolution hS.le (values q) t + finiteZeroSolution hS.le (values r) t
  exact finiteZeroSolution_add hS.le (values q).continuous (values r).continuous t

theorem zeroModeJet_smul {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (c : ℝ) (q : Source (Interval (-S) S) α) : zeroModeJet hS α hα (c • q) = c • zeroModeJet hS α hα q := by
  apply intervalJet_ext (show -S < S by linarith)
  intro t
  change finiteZeroSolution hS.le (values (c • q)) t = c * finiteZeroSolution hS.le (values q) t
  exact finiteZeroSolution_const_mul hS.le (values q) c t

def zeroModeLinear {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    Source (Interval (-S) S) α →ₗ[ℝ] IntervalJet (show -S ≤ S by linarith) α where
  toFun := zeroModeJet hS α hα
  map_add' := zeroModeJet_add hS α hα
  map_smul' := zeroModeJet_smul hS α hα

def zeroModeCLM {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    Source (Interval (-S) S) α →L[ℝ] IntervalJet (show -S ≤ S by linarith) α :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := Source (Interval (-S) S) α) (F := IntervalJet (show -S ≤ S by linarith) α)
    (zeroModeLinear hS α hα) (1 + 16 * (1 + S) ^ 2) (norm_zeroModeJet_le hS α hα)

@[simp] theorem zeroModeCLM_apply {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Source (Interval (-S) S) α) : zeroModeCLM hS α hα q = zeroModeJet hS α hα q := rfl


end Steklov.Realization.Analytic.Neck
