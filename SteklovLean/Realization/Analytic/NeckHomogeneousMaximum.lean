module

public import SteklovLean.Realization.Analytic.NeckHigherMaximum

@[expose] public section

/-! # Length-independent endpoint control for actual higher homogeneous modes -/
open scoped Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem mode_homogeneous_upper {k S M : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k u t = 0)
    (hleft : u (-S) ≤ M) (hright : u S ≤ M) :
    ∀ t ∈ Set.Icc (-S) S, u t ≤ M := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -S ≤ S by linarith)) hu.continuous.continuousOn
  intro t ht
  by_contra hn
  have hval : M < u c := lt_of_lt_of_le (lt_of_not_ge hn) (hmax ht)
  have hcl : -S < c := by
    by_contra hn
    have he : c = -S := by linarith [hc.1]
    rw [he] at hval
    linarith
  have hcr : c < S := by
    by_contra hn
    have he : c = S := by linarith [hc.2]
    rw [he] at hval
    linarith
  have hs := second_deriv_nonpos_of_localMax (hmax.isLocalMax (Icc_mem_nhds hcl hcr)) hu.continuous.continuousAt
  have hp := mul_pos (modeCoercivePotential_pos hk c) (show 0 < u c by linarith)
  have h := heq c hc
  unfold modeJacobi at h
  nlinarith

theorem abs_mode_homogeneous_le {k S M : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k u t = 0)
    (hleft : |u (-S)| ≤ M) (hright : |u S| ≤ M) :
    ∀ t ∈ Set.Icc (-S) S, |u t| ≤ M := by
  have hp := mode_homogeneous_upper hk hS hM hu heq (le_abs_self _ |>.trans hleft) (le_abs_self _ |>.trans hright)
  have hn := mode_homogeneous_upper hk hS hM hu.neg
    (fun t ht => by rw [modeJacobi_neg k hu, heq t ht, neg_zero])
    (neg_le_abs _ |>.trans hleft) (neg_le_abs _ |>.trans hright)
  intro t ht
  exact abs_le.mpr ⟨by linarith [hn t ht], hp t ht⟩

theorem abs_modeDirichlet_le_endMax {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    (a b : ℝ) (t : Set.Icc (-S) S) : |modeDirichlet k S a b t| ≤ max |a| |b| := by
  apply abs_mode_homogeneous_le hk hS (le_trans (abs_nonneg a) (le_max_left _ _))
    (contDiff_two_modeDirichlet k S a b) (fun t _ => modeJacobi_dirichlet k S a b t)
  · rw [modeDirichlet_left hk hS]
    exact le_max_left _ _
  · rw [modeDirichlet_right hk hS]
    exact le_max_right _ _
  · exact t.property

end Steklov.Realization.Analytic.Neck
