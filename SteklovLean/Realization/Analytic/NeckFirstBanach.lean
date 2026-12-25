module

public import SteklovLean.Realization.Analytic.Holder.IntervalJetExt
public import SteklovLean.Realization.Analytic.Holder.IntervalJetOfFunction
public import SteklovLean.Realization.Analytic.NeckFirstHolder
public import SteklovLean.Realization.Analytic.NeckFirstLinearity

@[expose] public section

/-! # The projected first-mode height in complete carriers
The fixed-cutoff constants are chosen from proved existence theorems. The
source/gauge height satisfies its actual equation and waist gauge, with a
proved norm bound. No inverse or compatibility conclusion is an input.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def coreValueBound (χ : ForceProfileCutoff) : ℝ := Classical.choose (exists_fullCoreSource_bound χ)
def coreDerivativeBound (χ : ForceProfileCutoff) : ℝ := Classical.choose (exists_fullCoreSource_deriv_bound χ)

theorem coreValueBound_nonneg (χ : ForceProfileCutoff) : 0 ≤ coreValueBound χ :=
  (Classical.choose_spec (exists_fullCoreSource_bound χ)).1

theorem coreValueBound_spec (χ : ForceProfileCutoff) (t : ℝ) : |fullCoreSource χ t| ≤ coreValueBound χ :=
  (Classical.choose_spec (exists_fullCoreSource_bound χ)).2 t

theorem coreDerivativeBound_nonneg (χ : ForceProfileCutoff) : 0 ≤ coreDerivativeBound χ :=
  (Classical.choose_spec (exists_fullCoreSource_deriv_bound χ)).1

theorem coreDerivativeBound_spec (χ : ForceProfileCutoff) (t : ℝ) :
    |deriv (fullCoreSource χ) t| ≤ coreDerivativeBound χ :=
  (Classical.choose_spec (exists_fullCoreSource_deriv_bound χ)).2 t

theorem first_source_holder_abs {S : ℝ} {α : ℝ≥0}
    (q : Source (Interval (-S) S) α) (x y : Interval (-S) S) :
    |values q x - values q y| ≤ ‖q‖ * |(x : ℝ) - y| ^ (α : ℝ) := by
  simpa only [Subtype.dist_eq, Real.dist_eq] using values_holder_bound q x y

def firstModeHolderBound (χ : ForceProfileCutoff) (S Q g : ℝ) : ℝ :=
  Q + 4 * Real.pi * Q * coreDerivativeBound χ +
    30 * (1 + S) * ((1 + 4 * Real.pi * coreValueBound χ) * Q + |g|)

def firstModeJet (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q : Source (Interval (-S) S) α) (g : ℝ) :
    IntervalJet (show -S ≤ S by linarith) α := by
  let u := finiteFirstSolution χ hS.le (values q) g
  have hu : ContDiff ℝ 2 u := contDiff_two_finiteFirstSolution χ hS.le (values q).continuous g
  have hH : ∀ x y : Interval (-S) S,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ firstModeHolderBound χ S ‖q‖ g * dist (x : ℝ) y ^ (α : ℝ) := by
    intro x y
    simpa only [Real.dist_eq, firstModeHolderBound] using finiteFirstSolution_second_deriv_holder χ
      (coreValueBound_nonneg χ) (coreDerivativeBound_nonneg χ) hS.le (norm_nonneg q) (norm_nonneg q)
      α.coe_nonneg hα (coreValueBound_spec χ) (coreDerivativeBound_spec χ)
      (values q).continuous (abs_values_le_norm q) (first_source_holder_abs q) g x y
  exact jetOfFunction (by linarith) α u hu _ hH

@[simp] theorem firstModeJet_value (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q : Source (Interval (-S) S) α) (g : ℝ) (t : Interval (-S) S) :
    jetFunction (firstModeJet χ hS α hα q g) t = finiteFirstSolution χ hS.le (values q) g t := by
  simp only [firstModeJet, jetOfFunction_value]

@[simp] theorem firstModeJet_first (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q : Source (Interval (-S) S) α) (g : ℝ) (t : Interval (-S) S) :
    jetFirst (firstModeJet χ hS α hα q g) t = deriv (finiteFirstSolution χ hS.le (values q) g) t := by
  simp only [firstModeJet, jetOfFunction_first]

@[simp] theorem firstModeJet_second (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q : Source (Interval (-S) S) α) (g : ℝ) (t : Interval (-S) S) :
    jetSecond (firstModeJet χ hS α hα q g) t = deriv (deriv (finiteFirstSolution χ hS.le (values q) g)) t := by
  simp only [firstModeJet, jetOfFunction_second]

theorem firstModeJet_equation (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q : Source (Interval (-S) S) α) (g : ℝ) (t : Interval (-S) S) :
    jetSecond (firstModeJet χ hS α hα q g) t +
      (2 * neckPotential t - 1) * jetFunction (firstModeJet χ hS α hα q g) t -
      firstCoefficientCLM χ hS.le α q * fullCoreSource χ t = values q t := by
  rw [firstModeJet_second, firstModeJet_value, firstCoefficientCLM_apply]
  exact finiteFirstSolution_equation χ hS.le (values q).continuous g t

theorem firstModeJet_waist (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q : Source (Interval (-S) S) α) (g : ℝ) :
    jetFunction (firstModeJet χ hS α hα q g) 0 = g := by
  have h := firstModeJet_value χ hS α hα q g ⟨0, by linarith, hS.le⟩
  exact h.trans (finiteFirstSolution_waist χ hS.le _ g)

theorem first_components_bound (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (q : Source (Interval (-S) S) α) (g : ℝ) (t : Interval (-S) S) :
    let M := 6 * (1 + S) * ((1 + 4 * Real.pi * coreValueBound χ) * ‖q‖ + |g|)
    |finiteFirstSolution χ hS.le (values q) g t| ≤ M ∧
    |deriv (finiteFirstSolution χ hS.le (values q) g) t| ≤ M ∧
    |deriv (deriv (finiteFirstSolution χ hS.le (values q) g)) t| ≤ M := by
  have h := finiteFirstSolution_c2_bound χ (coreValueBound_nonneg χ) (coreValueBound_spec χ)
    hS.le (norm_nonneg q) (values q).continuous (abs_values_le_norm q) g t
  have h0 := abs_nonneg (finiteFirstSolution χ hS.le (values q) g (t : ℝ))
  have h1 := abs_nonneg (deriv (finiteFirstSolution χ hS.le (values q) g) (t : ℝ))
  have h2 := abs_nonneg (deriv (deriv (finiteFirstSolution χ hS.le (values q) g)) (t : ℝ))
  exact ⟨by linarith, by linarith, by linarith⟩

theorem norm_firstModeJet_le (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q : Source (Interval (-S) S) α) (g : ℝ) :
    ‖firstModeJet χ hS α hα q g‖ ≤ firstModeHolderBound χ S ‖q‖ g := by
  have hP := coreValueBound_nonneg χ
  have hD := coreDerivativeBound_nonneg χ
  have hQ := norm_nonneg q
  have hL : 0 ≤ 1 + S := by linarith
  have hπ : 0 ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  have hB : 0 ≤ 1 + 4 * Real.pi * coreValueBound χ := add_nonneg (by norm_num) (mul_nonneg hπ hP)
  have hA : 0 ≤ (1 + 4 * Real.pi * coreValueBound χ) * ‖q‖ + |g| :=
    add_nonneg (mul_nonneg hB hQ) (abs_nonneg g)
  let M := 6 * (1 + S) * ((1 + 4 * Real.pi * coreValueBound χ) * ‖q‖ + |g|)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) hL) hA
  have hterm : 0 ≤ 4 * Real.pi * ‖q‖ * coreDerivativeBound χ := mul_nonneg (mul_nonneg hπ hQ) hD
  have hH : 0 ≤ firstModeHolderBound χ S ‖q‖ g :=
    add_nonneg (add_nonneg hQ hterm) (mul_nonneg (mul_nonneg (by norm_num) hL) hA)
  have hn : ‖firstModeJet χ hS α hα q g‖ ≤ max M (max M (max M (firstModeHolderBound χ S ‖q‖ g))) := by
    unfold firstModeJet
    exact norm_jetOfFunction_le _ _ _ _ hH hM hM hM
      (fun t => (first_components_bound χ hS q g t).1)
      (fun t => (first_components_bound χ hS q g t).2.1)
      (fun t => (first_components_bound χ hS q g t).2.2) _
  have hm : M ≤ firstModeHolderBound χ S ‖q‖ g := by
    have heq : firstModeHolderBound χ S ‖q‖ g = ‖q‖ +
        4 * Real.pi * ‖q‖ * coreDerivativeBound χ + 5 * M := by
      change _ = _ + _ + 5 * (6 * (1 + S) *
        ((1 + 4 * Real.pi * coreValueBound χ) * ‖q‖ + |g|))
      unfold firstModeHolderBound
      ring
    rw [heq]
    linarith only [hQ, hterm, hM]
  exact hn.trans (max_le hm (max_le hm (max_le hm le_rfl)))


theorem firstModeJet_add (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (q r : Source (Interval (-S) S) α) (g h : ℝ) :
    firstModeJet χ hS α hα (q + r) (g + h) =
      firstModeJet χ hS α hα q g + firstModeJet χ hS α hα r h := by
  apply intervalJet_ext (show -S < S by linarith)
  intro t
  change finiteFirstSolution χ hS.le (values (q + r)) (g + h) t =
    finiteFirstSolution χ hS.le (values q) g t + finiteFirstSolution χ hS.le (values r) h t
  exact finiteFirstSolution_add χ hS.le (values q).continuous (values r).continuous g h t

theorem firstModeJet_smul (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (c : ℝ) (q : Source (Interval (-S) S) α) (g : ℝ) :
    firstModeJet χ hS α hα (c • q) (c * g) = c • firstModeJet χ hS α hα q g := by
  apply intervalJet_ext (show -S < S by linarith)
  intro t
  change finiteFirstSolution χ hS.le (values (c • q)) (c * g) t =
    c * finiteFirstSolution χ hS.le (values q) g t
  exact finiteFirstSolution_const_mul χ hS.le (values q) c g t

end Steklov.Realization.Analytic.Neck
