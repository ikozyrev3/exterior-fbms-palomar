module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import SteklovLean.Realization.Analytic.Holder.IntervalJetDerivatives

@[expose] public section

/-! # Constructing compatible interval jets from actual C² functions
A function continuous on ℝ restricts to a bounded continuous function on [a,b].
For a C² function with a proved second-derivative Hölder bound, the two
compatibility equations follow from the fundamental theorem of calculus.
-/

open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

def restrictContinuous (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) : Interval a b →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => f t, hf.comp continuous_subtype_val⟩

@[simp] theorem restrictContinuous_apply (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (t : Interval a b) : restrictContinuous a b f hf t = f t := rfl

theorem intervalIntegral_restrictContinuous {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : Continuous f) (x y : Interval a b) :
    intervalIntegralCLM hab x y (restrictContinuous a b f hf) = ∫ t in (x : ℝ)..y, f t := by
  change (∫ t in (x : ℝ)..y, intervalExtension hab (restrictContinuous a b f hf) t) = _
  apply intervalIntegral.integral_congr
  intro t ht
  have hmem := Set.uIcc_subset_Icc x.property y.property ht
  exact intervalExtension_on_interval hab (restrictContinuous a b f hf) ⟨t, hmem⟩

theorem continuous_second_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (deriv (deriv u)) := by
  have h1 : ContDiff ℝ 1 (deriv u) := hu.deriv'
  exact h1.continuous_deriv_one

/-- The constructor requires genuine C² regularity and an explicit Hölder
inequality; no integral compatibility or existence of jets is assumed. -/
def jetOfFunction {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (H : ℝ)
    (hH : ∀ x y : Interval a b,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ H * dist (x : ℝ) y ^ (α : ℝ)) : IntervalJet hab α := by
  let f0 := restrictContinuous a b u hu.continuous
  let f1 := restrictContinuous a b (deriv u) (hu.continuous_deriv (by norm_num))
  let f2 := ofBounded (restrictContinuous a b (deriv (deriv u)) (continuous_second_deriv hu)) H hH
  refine ⟨(f0, f1, f2), ?_⟩
  intro x y
  constructor
  · change u y - u x = intervalIntegralCLM hab x y f1
    rw [intervalIntegral_restrictContinuous]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hu.differentiable (by norm_num)) t).hasDerivAt)
      ((hu.continuous_deriv (by norm_num)).intervalIntegrable _ _)).symm
  · change deriv u y - deriv u x = intervalIntegralCLM hab x y
      (restrictContinuous a b (deriv (deriv u)) (continuous_second_deriv hu))
    rw [intervalIntegral_restrictContinuous]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hu.differentiable_deriv_two t).hasDerivAt)
      ((continuous_second_deriv hu).intervalIntegrable _ _)).symm

@[simp] theorem jetOfFunction_value {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (H : ℝ)
    (hH : ∀ x y : Interval a b,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ H * dist (x : ℝ) y ^ (α : ℝ))
    (t : Interval a b) : jetFunction (jetOfFunction hab α u hu H hH) t = u t := by
  change intervalExtension hab (restrictContinuous a b u hu.continuous) t = u t
  exact intervalExtension_on_interval hab _ t

@[simp] theorem jetOfFunction_first {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (H : ℝ)
    (hH : ∀ x y : Interval a b,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ H * dist (x : ℝ) y ^ (α : ℝ))
    (t : Interval a b) : jetFirst (jetOfFunction hab α u hu H hH) t = deriv u t := by
  change intervalExtension hab (restrictContinuous a b (deriv u) (hu.continuous_deriv (by norm_num))) t = deriv u t
  exact intervalExtension_on_interval hab _ t

@[simp] theorem jetOfFunction_second {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (H : ℝ)
    (hH : ∀ x y : Interval a b,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ H * dist (x : ℝ) y ^ (α : ℝ))
    (t : Interval a b) : jetSecond (jetOfFunction hab α u hu H hH) t = deriv (deriv u) t := by
  change intervalExtension hab (restrictContinuous a b (deriv (deriv u)) (continuous_second_deriv hu)) t = deriv (deriv u) t
  exact intervalExtension_on_interval hab _ t

theorem norm_jetOfFunction_le {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) {H U0 U1 U2 : ℝ} (hH0 : 0 ≤ H)
    (hU0 : 0 ≤ U0) (hU1 : 0 ≤ U1) (hU2 : 0 ≤ U2)
    (h0 : ∀ t : Interval a b, |u t| ≤ U0)
    (h1 : ∀ t : Interval a b, |deriv u t| ≤ U1)
    (h2 : ∀ t : Interval a b, |deriv (deriv u) t| ≤ U2)
    (hH : ∀ x y : Interval a b,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ H * dist (x : ℝ) y ^ (α : ℝ)) :
    ‖jetOfFunction hab α u hu H hH‖ ≤ max U0 (max U1 (max U2 H)) := by
  have hn0 : ‖restrictContinuous a b u hu.continuous‖ ≤ U0 :=
    (BoundedContinuousFunction.norm_le hU0).2 h0
  have hn1 : ‖restrictContinuous a b (deriv u) (hu.continuous_deriv (by norm_num))‖ ≤ U1 :=
    (BoundedContinuousFunction.norm_le hU1).2 h1
  have hn2 : ‖restrictContinuous a b (deriv (deriv u)) (continuous_second_deriv hu)‖ ≤ U2 :=
    (BoundedContinuousFunction.norm_le hU2).2 h2
  change max _ (max _ ‖ofBounded (restrictContinuous a b (deriv (deriv u))
    (continuous_second_deriv hu)) H hH‖) ≤ _
  apply max_le_max hn0
  apply max_le_max hn1
  exact (norm_ofBounded_le _ hH0 hH).trans (max_le_max hn2 le_rfl)

end Steklov.Realization.Analytic.Holder
