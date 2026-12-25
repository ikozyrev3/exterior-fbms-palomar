module

public import SteklovLean.Realization.Analytic.NeckHigherMaximum

@[expose] public section

/-! Flat Dirichlet maximum estimates use only continuity and the actual interior equation. -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Neck
open Set

theorem flat_zero_dirichlet_upper {k S Q : ℝ} (hk : 0 < k) (hS : 0 < S) (hQ : 0 ≤ Q)
    {u q : ℝ → ℝ} (hu : ContinuousOn u (Icc (-S) S))
    (heq : ∀ t ∈ Ioo (-S) S, deriv (deriv u) t-k^2*u t = q t)
    (hq : ∀ t ∈ Icc (-S) S, |q t| ≤ Q)
    (hleft : u (-S) = 0) (hright : u S = 0) :
    ∀ t ∈ Icc (-S) S, u t ≤ Q/k^2 := by
  have hden : 0 < k^2 := sq_pos_of_pos hk
  have hM : 0 ≤ Q/k^2 := div_nonneg hQ hden.le
  obtain ⟨c,hc,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -S ≤ S by linarith)) hu
  intro t ht
  by_contra hn
  have hval : Q/k^2 < u c := lt_of_lt_of_le (lt_of_not_ge hn) (hmax ht)
  have hcl : -S < c := by
    by_contra hn
    have he : c = -S := by linarith [hc.1]
    rw [he,hleft] at hval
    linarith
  have hcr : c < S := by
    by_contra hn
    have he : c = S := by linarith [hc.2]
    rw [he,hright] at hval
    linarith
  have hsecond := second_deriv_nonpos_of_localMax
    (hmax.isLocalMax (Icc_mem_nhds hcl hcr)) ((hu c hc).continuousAt (Icc_mem_nhds hcl hcr))
  have hsource := (abs_le.mp (hq c hc)).1
  have hlarge := (div_lt_iff₀ hden).mp hval
  have hode := heq c ⟨hcl,hcr⟩
  nlinarith

theorem abs_flat_zero_dirichlet_le {k S Q : ℝ} (hk : 0 < k) (hS : 0 < S) (hQ : 0 ≤ Q)
    {u q : ℝ → ℝ} (hu : ContinuousOn u (Icc (-S) S))
    (heq : ∀ t ∈ Ioo (-S) S, deriv (deriv u) t-k^2*u t = q t)
    (hq : ∀ t ∈ Icc (-S) S, |q t| ≤ Q)
    (hleft : u (-S) = 0) (hright : u S = 0) :
    ∀ t ∈ Icc (-S) S, |u t| ≤ Q/k^2 := by
  have hupper := flat_zero_dirichlet_upper hk hS hQ hu heq hq hleft hright
  have hd : deriv (deriv (-u)) = -deriv (deriv u) := by
    rw [deriv.neg']
    exact deriv.neg'
  have hlower := flat_zero_dirichlet_upper hk hS hQ hu.neg (q := fun t => -q t)
    (fun t ht => by
      rw [hd]
      change -deriv (deriv u) t-k^2*(-u t) = -q t
      linarith [heq t ht])
    (fun t ht => by simpa only [abs_neg] using hq t ht)
    (by change -u (-S) = 0; rw [hleft,neg_zero])
    (by change -u S = 0; rw [hright,neg_zero])
  intro t ht
  have hl := hlower t ht
  change -u t ≤ _ at hl
  exact abs_le.mpr ⟨by linarith,hupper t ht⟩

theorem flat_zero_dirichlet_eq_zero {k S : ℝ} (hk : 0 < k) (hS : 0 < S)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (-S) S))
    (heq : ∀ t ∈ Ioo (-S) S, deriv (deriv u) t-k^2*u t = 0)
    (hleft : u (-S) = 0) (hright : u S = 0) :
    ∀ t ∈ Icc (-S) S, u t = 0 := by
  have h := abs_flat_zero_dirichlet_le hk hS (le_refl (0 : ℝ)) hu
    (q := fun _ => 0) heq (fun _ _ => by simp) hleft hright
  intro t ht
  have hb := h t ht
  exact abs_eq_zero.mp (le_antisymm (by simpa only [zero_div] using hb) (abs_nonneg _))

end Steklov.Realization.Analytic.Neck
