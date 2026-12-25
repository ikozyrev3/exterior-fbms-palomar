module

public import SteklovLean.Realization.Analytic.NeckHomogeneousInteriorEstimates
public import SteklovLean.Realization.Analytic.NeckHomogeneousMaximum

@[expose] public section

/-! # Uniform first radial bound including the ends of a long neck
A length-1/k interval inside the neck gives O(k) control from the actual
maximum principle and second-derivative equation.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem abs_deriv_modeDirichlet_global {k S t : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S)
    (ht : t ∈ Set.Icc (-S) S) (a b : ℝ) :
    |deriv (modeDirichlet k S a b) t| ≤ 3 * k * (|a| + |b|) := by
  have hk0 : 0 < k := by linarith
  have hlen : 1 / k ≤ 2 * S := by
    have hki : 1 / k ≤ 1 := (div_le_one hk0).mpr (by linarith)
    linarith
  obtain ⟨l, hl, hr, ht'⟩ := exists_neck_subinterval (one_div_pos.mpr hk0) hlen ht
  have hsub (x : ℝ) (hx : x ∈ Set.Icc l (l + 1 / k)) : x ∈ Set.Icc (-S) S :=
    ⟨hl.trans hx.1, hx.2.trans hr⟩
  have h0 (x : ℝ) (hx : x ∈ Set.Icc l (l + 1 / k)) :
      |modeDirichlet k S a b x| ≤ |a| + |b| := by
    apply (abs_modeDirichlet_le_endMax hk (by linarith) a b ⟨x, hsub x hx⟩).trans
    exact max_le (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a])
  have h2 (x : ℝ) (hx : x ∈ Set.Icc l (l + 1 / k)) :
      |deriv (deriv (modeDirichlet k S a b)) x| ≤ k^2 * (|a| + |b|) :=
    (abs_second_deriv_modeDirichlet_le hk S a b x).trans (mul_le_mul_of_nonneg_left (h0 x hx) (sq_nonneg k))
  have hi := interval_deriv_interpolation (show l < l + 1 / k by linarith [one_div_pos.mpr hk0])
    (show 0 ≤ k^2 * (|a| + |b|) by positivity) (contDiff_two_modeDirichlet k S a b) h0 h2 ht'
  have he : 2 * (|a| + |b|) / (l + 1 / k - l) + k^2 * (|a| + |b|) * (l + 1 / k - l) =
      3 * k * (|a| + |b|) := by
    rw [show l + 1 / k - l = 1 / k by ring]
    field_simp; ring
  exact hi.trans_eq he

end Steklov.Realization.Analytic.Neck
