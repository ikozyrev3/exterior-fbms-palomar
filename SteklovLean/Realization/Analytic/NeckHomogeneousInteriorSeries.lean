module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients
public import SteklovLean.Realization.Analytic.NeckAngularC0
public import SteklovLean.Realization.Analytic.NeckFiniteDirichletError
public import SteklovLean.Realization.Analytic.NeckHarmonicWeakGreen
public import SteklovLean.Realization.Analytic.NeckHomogeneousInteriorEstimates

@[expose] public section

/-! # Uniform radial derivative series on every strict interior strip
These are actual derivatives of each modal height. Their equality with the
coordinate derivatives of the reconstructed height is a subsequent step.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem summable_shifted_frequency_damping (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ m * Real.exp (-((k + 2 : ℕ) : ℝ) * r)) := by
  have hs := (summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul m hr)
  convert! hs using 1
  ext k
  congr 1
  congr 1
  ring

def homogeneousHigherRadialOnStrip (S δ : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    C(AngularCylinder (S - δ), ℝ) :=
  ⟨fun p => harmonicDirichletRadial (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine (p.1, p.2),
    (harmonicDirichletRadial (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine).continuous.comp (continuous_subtype_val.prodMap continuous_id)⟩

def homogeneousHigherSecondOnStrip (S δ : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    C(AngularCylinder (S - δ), ℝ) :=
  ⟨fun p => harmonicDirichletSecond (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine (p.1, p.2),
    (harmonicDirichletSecond (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine).continuous.comp (continuous_subtype_val.prodMap continuous_id)⟩

theorem homogeneousHigherRadialOnStrip_norm_bound {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖homogeneousHigherRadialOnStrip S δ f g sine k‖ ≤
      (2 / δ + ((k + 2 : ℕ) : ℝ) ^ 2 * δ) * (Real.pi * (‖f‖ + ‖g‖)) *
        Real.exp (-((k + 2 : ℕ) : ℝ) * δ / 4) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  have ht : (p.1 : ℝ) ∈ Set.Icc (-S + δ) (S - δ) := ⟨by linarith [p.1.property.1], p.1.property.2⟩
  let a := circleC2RealCoefficient f sine (k + 2)
  let b := circleC2RealCoefficient g sine (k + 2)
  have hab : |a| + |b| ≤ Real.pi * (‖f‖ + ‖g‖) := by
    have hf := circleC2RealCoefficient_coarse_bound hα f sine (k + 2) (by omega)
    have hg := circleC2RealCoefficient_coarse_bound hα g sine (k + 2) (by omega)
    change |circleC2RealCoefficient f sine (k + 2)| +
      |circleC2RealCoefficient g sine (k + 2)| ≤ _
    calc
      _ ≤ Real.pi * ‖f‖ + Real.pi * ‖g‖ := add_le_add hf hg
      _ = _ := (mul_add _ _ _).symm
  change ‖modeDirichletDerivative ((k + 2 : ℕ) : ℝ) S a b p.1 * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) p.2‖ ≤ _
  rw [Real.norm_eq_abs, ← (hasDerivAt_modeDirichlet ((k + 2 : ℕ) : ℝ) S a b p.1).deriv, abs_mul]
  calc
    _ ≤ |deriv (modeDirichlet ((k + 2 : ℕ) : ℝ) S a b) p.1| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (abs_nonneg _)
    _ ≤ (2 / δ + ((k + 2 : ℕ) : ℝ) ^ 2 * δ) * (|a| + |b|) * Real.exp (-((k + 2 : ℕ) : ℝ) * δ / 4) :=
      abs_deriv_modeDirichlet_interior_decay (by exact_mod_cast (show 2 ≤ k + 2 by omega)) hS hδ ht a b
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by positivity)) (Real.exp_pos _).le

theorem homogeneousHigherSecondOnStrip_norm_bound {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖homogeneousHigherSecondOnStrip S δ f g sine k‖ ≤
      ((k + 2 : ℕ) : ℝ) ^ 2 * (Real.pi * (‖f‖ + ‖g‖)) * Real.exp (-((k + 2 : ℕ) : ℝ) * δ / 2) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  have ht : (p.1 : ℝ) ∈ Set.Icc (-S + δ) (S - δ) := ⟨by linarith [p.1.property.1], p.1.property.2⟩
  let n : ℝ := ((k + 2 : ℕ) : ℝ)
  let a := circleC2RealCoefficient f sine (k + 2)
  let b := circleC2RealCoefficient g sine (k + 2)
  have hab : |a| + |b| ≤ Real.pi * (‖f‖ + ‖g‖) := by
    have hf := circleC2RealCoefficient_coarse_bound hα f sine (k + 2) (by omega)
    have hg := circleC2RealCoefficient_coarse_bound hα g sine (k + 2) (by omega)
    change |circleC2RealCoefficient f sine (k + 2)| +
      |circleC2RealCoefficient g sine (k + 2)| ≤ _
    calc
      _ ≤ Real.pi * ‖f‖ + Real.pi * ‖g‖ := add_le_add hf hg
      _ = _ := (mul_add _ _ _).symm
  have hd : (n ^ 2 - 2 * neckPotential p.1) * modeDirichlet n S a b p.1 =
      deriv (deriv (modeDirichlet n S a b)) p.1 := by
    have he := modeJacobi_dirichlet n S a b p.1
    unfold modeJacobi at he
    linarith
  change ‖(n ^ 2 - 2 * neckPotential p.1) * (modeDirichlet n S a b p.1 * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) p.2)‖ ≤ _
  rw [Real.norm_eq_abs, ← mul_assoc, hd, abs_mul]
  calc
    _ ≤ |deriv (deriv (modeDirichlet n S a b)) p.1| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (abs_nonneg _)
    _ ≤ n ^ 2 * (|a| + |b|) * Real.exp (-n * δ / 2) :=
      abs_second_deriv_modeDirichlet_interior_decay (by dsimp [n]; exact_mod_cast (show 2 ≤ k + 2 by omega)) hS hδ.le ht a b
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (sq_nonneg n)) (Real.exp_pos _).le

theorem summable_norm_homogeneousHigherRadialOnStrip {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) :
    Summable (fun k => ‖homogeneousHigherRadialOnStrip S δ f g sine k‖) := by
  have h0 := (summable_shifted_frequency_damping 0 (show 0 < δ / 4 by positivity)).mul_left
    ((2 / δ) * (Real.pi * (‖f‖ + ‖g‖)))
  have h2 := (summable_shifted_frequency_damping 2 (show 0 < δ / 4 by positivity)).mul_left
    (δ * (Real.pi * (‖f‖ + ‖g‖)))
  have hs : Summable (fun k : ℕ => (2 / δ + ((k + 2 : ℕ) : ℝ) ^ 2 * δ) *
      (Real.pi * (‖f‖ + ‖g‖)) * Real.exp (-((k + 2 : ℕ) : ℝ) * δ / 4)) := by
    convert! h0.add h2 using 1
    ext k
    simp only [pow_zero, one_mul]
    rw [show -((k + 2 : ℕ) : ℝ) * (δ / 4) = -((k + 2 : ℕ) : ℝ) * δ / 4 by ring]
    ring
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (homogeneousHigherRadialOnStrip_norm_bound hS hδ hα f g sine) hs

theorem summable_norm_homogeneousHigherSecondOnStrip {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) :
    Summable (fun k => ‖homogeneousHigherSecondOnStrip S δ f g sine k‖) := by
  have hs : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ 2 * (Real.pi * (‖f‖ + ‖g‖)) *
      Real.exp (-((k + 2 : ℕ) : ℝ) * δ / 2)) := by
    convert! (summable_shifted_frequency_damping 2 (show 0 < δ / 2 by positivity)).mul_left
      (Real.pi * (‖f‖ + ‖g‖)) using 1
    ext k
    rw [show -((k + 2 : ℕ) : ℝ) * (δ / 2) = -((k + 2 : ℕ) : ℝ) * δ / 2 by ring]
    ring
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (homogeneousHigherSecondOnStrip_norm_bound hS hδ hα f g sine) hs

end Steklov.Realization.Analytic.Neck
