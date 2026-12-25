module

public import SteklovLean.Realization.Analytic.NeckDerivativeInterpolation
public import SteklovLean.Realization.Analytic.NeckHomogeneousBarrier

@[expose] public section

/-! # Explicit local derivative damping for actual higher Dirichlet fields
The first derivative is estimated by interpolation on a genuine interior
interval; the second derivative uses the actual homogeneous ODE.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem abs_second_deriv_modeDirichlet_le {k : ℝ} (hk : 2 ≤ k) (S a b t : ℝ) :
    |deriv (deriv (modeDirichlet k S a b)) t| ≤ k ^ 2 * |modeDirichlet k S a b t| := by
  have he := modeJacobi_dirichlet k S a b t
  unfold modeJacobi at he
  have hd : deriv (deriv (modeDirichlet k S a b)) t =
      (k ^ 2 - 2 * neckPotential t) * modeDirichlet k S a b t := by linarith
  rw [hd, abs_mul, abs_of_pos (modeCoercivePotential_pos hk t)]
  exact mul_le_mul_of_nonneg_right (by linarith [neckPotential_nonneg t]) (abs_nonneg _)

theorem abs_second_deriv_modeDirichlet_interior_decay {k S δ t : ℝ}
    (hk : 2 ≤ k) (hS : 0 < S) (hδ : 0 ≤ δ) (ht : t ∈ Set.Icc (-S + δ) (S - δ)) (a b : ℝ) :
    |deriv (deriv (modeDirichlet k S a b)) t| ≤ k ^ 2 * (|a| + |b|) * Real.exp (-k * δ / 2) := by
  exact (abs_second_deriv_modeDirichlet_le hk S a b t).trans
    ((mul_le_mul_of_nonneg_left (abs_modeDirichlet_interior_decay hk hS hδ ht a b) (sq_nonneg k)).trans_eq (by ring))

theorem abs_deriv_modeDirichlet_interior_decay {k S δ t : ℝ}
    (hk : 2 ≤ k) (hS : 0 < S) (hδ : 0 < δ) (ht : t ∈ Set.Icc (-S + δ) (S - δ)) (a b : ℝ) :
    |deriv (modeDirichlet k S a b) t| ≤
      (2 / δ + k ^ 2 * δ) * (|a| + |b|) * Real.exp (-k * δ / 4) := by
  let U := (|a| + |b|) * Real.exp (-k * δ / 4)
  have hsub (x : ℝ) (hx : x ∈ Set.Icc (t - δ / 2) (t + δ / 2)) :
      x ∈ Set.Icc (-S + δ / 2) (S - δ / 2) :=
    ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
  have he : -k * (δ / 2) / 2 = -k * δ / 4 := by ring
  have h0 (x : ℝ) (hx : x ∈ Set.Icc (t - δ / 2) (t + δ / 2)) : |modeDirichlet k S a b x| ≤ U := by
    simpa only [he] using abs_modeDirichlet_interior_decay hk hS (by positivity : 0 ≤ δ / 2) (hsub x hx) a b
  have h2 (x : ℝ) (hx : x ∈ Set.Icc (t - δ / 2) (t + δ / 2)) :
      |deriv (deriv (modeDirichlet k S a b)) x| ≤ k ^ 2 * U :=
    (abs_second_deriv_modeDirichlet_le hk S a b x).trans (mul_le_mul_of_nonneg_left (h0 x hx) (sq_nonneg k))
  have h := interval_deriv_interpolation (show t - δ / 2 < t + δ / 2 by linarith)
    (show 0 ≤ k ^ 2 * U by dsimp [U]; positivity) (contDiff_two_modeDirichlet k S a b) h0 h2
    (show t ∈ Set.Icc (t - δ / 2) (t + δ / 2) by constructor <;> linarith)
  have hlen : t + δ / 2 - (t - δ / 2) = δ := by ring
  rw [hlen] at h
  exact h.trans_eq (by dsimp [U]; ring)

end Steklov.Realization.Analytic.Neck
