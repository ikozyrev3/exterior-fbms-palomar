module

public import SteklovLean.Realization.Analytic.Holder.HigherCircleHolder

@[expose] public section

/-! # Actual finite harmonic sums in the complete circle Hölder carrier -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Steklov.Realization.Analytic.Neck

def finiteAngularSource {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) : Source (AddCircle (2 * Real.pi)) α :=
  ∑ i ∈ s, a i • realAngularModeSource (sine i) (n i) α hα

theorem finiteAngularSource_values {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (θ : AddCircle (2 * Real.pi)) :
    values (finiteAngularSource s n sine a α hα) θ =
      ∑ i ∈ s, a i * realAngularMode (2 * Real.pi) (sine i) (n i : ℤ) θ := by
  let ev : Source (AddCircle (2 * Real.pi)) α →ₗ[ℝ] ℝ :=
    { toFun := fun f => values f θ
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  change ev (∑ i ∈ s, a i • realAngularModeSource (sine i) (n i) α hα) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a i * values (realAngularModeSource (sine i) (n i) α hα) θ = _
  rw [realAngularModeSource_values]

theorem norm_finiteAngularSource_le {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (hn : ∀ i ∈ s, 1 ≤ n i) (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    ‖finiteAngularSource s n sine a α hα‖ ≤ ∑ i ∈ s, (2 * (n i : ℝ) ^ (α : ℝ)) * |a i| := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_realAngularModeSource_le (sine i) (hn i hi) α hα) (abs_nonneg _)

def finiteAngularDerivativeSource {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) : Source (AddCircle (2 * Real.pi)) α :=
  finiteAngularSource s n (fun i => !(sine i))
    (fun i => (if sine i then (n i : ℝ) else -(n i : ℝ)) * a i) α hα

theorem hasDerivAt_realAngularMode (sine : Bool) (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => realAngularMode (2 * Real.pi) sine (n : ℤ) (t : AddCircle (2 * Real.pi)))
      ((if sine then (n : ℝ) else -(n : ℝ)) *
        realAngularMode (2 * Real.pi) (!sine) (n : ℤ) (θ : AddCircle (2 * Real.pi))) θ := by
  cases sine
  · exact hasDerivAt_unitCircleCosine _ _
  · exact hasDerivAt_unitCircleSine _ _

theorem finiteAngularSource_hasDerivAt {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => values (finiteAngularSource s n sine a α hα) (t : AddCircle (2 * Real.pi)))
      (values (finiteAngularDerivativeSource s n sine a α hα) (θ : AddCircle (2 * Real.pi))) θ := by
  simp only [finiteAngularDerivativeSource, finiteAngularSource_values]
  have hd := HasDerivAt.fun_sum (u := s) (fun i (_ : i ∈ s) =>
    (hasDerivAt_realAngularMode (sine i) (n i) θ).const_mul (a i))
  convert! hd using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem norm_finiteAngularDerivativeSource_le {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (hn : ∀ i ∈ s, 1 ≤ n i) (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    ‖finiteAngularDerivativeSource s n sine a α hα‖ ≤
      ∑ i ∈ s, (2 * (n i : ℝ) ^ (α : ℝ) * (n i : ℝ)) * |a i| := by
  apply (norm_finiteAngularSource_le s n (fun i => !(sine i)) hn _ α hα).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_mul]
  have he : |if sine i then (n i : ℝ) else -(n i : ℝ)| = (n i : ℝ) := by
    cases sine i <;> simp
  rw [he]
  ring

def finiteAngularC1Jet {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α :=
  (finiteAngularSource s n sine a α hα, finiteAngularDerivativeSource s n sine a α hα)

theorem norm_finiteAngularC1Jet_le {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (hn : ∀ i ∈ s, 1 ≤ n i) (a : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    ‖finiteAngularC1Jet s n sine a α hα‖ ≤
      ∑ i ∈ s, (2 * (n i : ℝ) ^ (α : ℝ) * (n i : ℝ)) * |a i| := by
  change max ‖finiteAngularSource s n sine a α hα‖ ‖finiteAngularDerivativeSource s n sine a α hα‖ ≤ _
  apply max_le
  · apply (norm_finiteAngularSource_le s n sine hn a α hα).trans
    apply Finset.sum_le_sum
    intro i hi
    have hni : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn i hi
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (n i : ℝ) by positivity) (α : ℝ), abs_nonneg (a i),
      mul_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ (n i : ℝ) by positivity) (α : ℝ)) (abs_nonneg (a i)),
      mul_le_mul_of_nonneg_left hni
        (mul_nonneg (show (0 : ℝ) ≤ 2 * (n i : ℝ) ^ (α : ℝ) by positivity) (abs_nonneg (a i)))]
  · exact norm_finiteAngularDerivativeSource_le s n sine hn a α hα

end Steklov.Realization.Analytic.Holder
