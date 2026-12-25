module

public import SteklovLean.Realization.Analytic.NeckDerivativeInterpolation
public import SteklovLean.Realization.Analytic.NeckHigherMaximum

@[expose] public section

/-! # Frequency-uniform first-derivative estimate for higher neck modes
At frequency k≥2 the interval scale 1/k combines the O(Q/k²) height and O(Q)
second-derivative bounds into O(Q/k) first-derivative control, including both
endpoints. Constants are independent of neck length S≥1.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem abs_deriv_mode_zero_dirichlet_le {k S Q : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    {u q : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k u t = q t)
    (hq : ∀ t ∈ Set.Icc (-S) S, |q t| ≤ Q)
    (hleft : u (-S) = 0) (hright : u S = 0) :
    ∀ t ∈ Set.Icc (-S) S, |deriv u t| ≤ 7 * Q / k := by
  have hk0 : 0 < k := by linarith
  have hden : 0 < k ^ 2 - 2 := by nlinarith
  have hh : 0 < 1 / k := div_pos (by norm_num) hk0
  have hh1 : 1 / k ≤ 1 := (div_le_iff₀ hk0).2 (by linarith)
  have hS0 : 0 < S := by linarith
  have h0 := abs_mode_zero_dirichlet_le hk hS0 hQ hu heq hq hleft hright
  have h2 := abs_second_deriv_mode_zero_dirichlet_le hk hS0 hQ hu heq hq hleft hright
  intro t ht
  obtain ⟨a, ha, hb, hta⟩ := exists_neck_subinterval hh (show 1 / k ≤ 2 * S by linarith) ht
  have hsub : ∀ x ∈ Set.Icc a (a + 1 / k), x ∈ Set.Icc (-S) S := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint := interval_deriv_interpolation (show a < a + 1 / k by linarith)
    (show 0 ≤ 3 * Q by positivity) hu
    (fun x hx => h0 x (hsub x hx)) (fun x hx => h2 x (hsub x hx)) hta
  have hlen : a + 1 / k - a = 1 / k := by ring
  rw [hlen] at hint
  have hterm : 2 * (Q / (k ^ 2 - 2)) / (1 / k) ≤ 4 * Q / k := by
    have hid : 2 * (Q / (k ^ 2 - 2)) / (1 / k) = 2 * Q * k / (k ^ 2 - 2) := by
      field_simp
    rw [hid]
    apply (div_le_div_iff₀ hden hk0).2
    nlinarith [mul_nonneg hQ (show 0 ≤ k ^ 2 - 4 by nlinarith)]
  calc
    |deriv u t| ≤ 2 * (Q / (k ^ 2 - 2)) / (1 / k) + 3 * Q * (1 / k) := hint
    _ ≤ 4 * Q / k + 3 * Q * (1 / k) := by linarith
    _ = 7 * Q / k := by ring

theorem abs_deriv_finiteModeSolution_zero_boundary_le {k S Q : ℝ}
    (hk : 2 ≤ k) (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (t : Set.Icc (-S) S) : |deriv (finiteModeSolution k (by linarith : 0 ≤ S) q 0 0) t| ≤ 7 * Q / k := by
  have hS0 : 0 < S := by linarith
  apply abs_deriv_mode_zero_dirichlet_le hk hS hQ (contDiff_two_finiteModeSolution hk hS0.le hq 0 0)
    (q := extendNeckSource hS0.le q)
    (fun x hx => (finiteModeSolution_equation hk hS0.le hq 0 0 ⟨x, hx⟩).trans
      (extendNeckSource_on_neck hS0.le q ⟨x, hx⟩).symm)
    (fun x _ => abs_extendNeckSource_le hS0.le hbound x)
    (finiteModeSolution_left hk hS0 q 0 0) (finiteModeSolution_right hk hS0 q 0 0) t t.property


end Steklov.Realization.Analytic.Neck
