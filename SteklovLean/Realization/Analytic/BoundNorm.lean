module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-! Normed spaces from bounds. The norms of the article on sheets with holes are given by a relation `B u M`, read as "the norm of `u` is at most
`M`". If `B` is monotone in `M`, subadditive, homogeneous and separating, then `inf {M ≥ 0 | B u M}` is a norm. -/
noncomputable section
open Filter Topology
namespace Steklov.Realization.Analytic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `B u M` behaves like `‖u‖ ≤ M`. -/
structure IsNormBound (B : V → ℝ → Prop) : Prop where
  finite : ∀ u, ∃ M, 0 ≤ M ∧ B u M
  mono : ∀ {u M M'}, B u M → M ≤ M' → B u M'
  add : ∀ {u v M M'}, B u M → B v M' → B (u + v) (M + M')
  smul : ∀ (c : ℝ) {u M}, B u M → B (c • u) (|c| * M)
  separating : ∀ {u}, (∀ ε : ℝ, 0 < ε → B u ε) → u = 0

/-- The norm defined by the bounds. -/
def boundNorm (B : V → ℝ → Prop) (u : V) : ℝ := sInf {M | 0 ≤ M ∧ B u M}

namespace IsNormBound
variable {B : V → ℝ → Prop} (h : IsNormBound B)
include h

omit h in
theorem bddBelow (u : V) : BddBelow {M | 0 ≤ M ∧ B u M} := ⟨0, fun _ hM => hM.1⟩
omit h in
theorem norm_nonneg (u : V) : 0 ≤ boundNorm B u := Real.sInf_nonneg fun _ hM => hM.1
omit h in
theorem norm_le {u : V} {M : ℝ} (hM : 0 ≤ M) (hu : B u M) : boundNorm B u ≤ M := csInf_le (bddBelow u) ⟨hM, hu⟩

theorem bound_of_lt {u : V} {M : ℝ} (hM : boundNorm B u < M) : B u M := by
  obtain ⟨M', h1, h2⟩ := exists_lt_of_csInf_lt (h.finite u) hM
  exact h.mono h1.2 h2.le

theorem norm_add (u v : V) : boundNorm B (u + v) ≤ boundNorm B u + boundNorm B v := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h.bound_of_lt (lt_add_of_pos_right (boundNorm B u) (half_pos hε))
  have h2 := h.bound_of_lt (lt_add_of_pos_right (boundNorm B v) (half_pos hε))
  have := norm_le (by linarith [norm_nonneg (B := B) u, norm_nonneg (B := B) v]) (h.add h1 h2)
  linarith

theorem norm_smul_le (c : ℝ) (u : V) : boundNorm B (c • u) ≤ |c| * boundNorm B u := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < |c| + 1 := by positivity
  have h1 := h.bound_of_lt (lt_add_of_pos_right (boundNorm B u) (div_pos hε hc))
  have h2 := norm_le (mul_nonneg (abs_nonneg c) (by have := norm_nonneg (B := B) u; positivity)) (h.smul c h1)
  have h3 : |c| * (ε / (|c| + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hc]
    linarith [mul_comm ε |c|]
  linarith

theorem norm_smul (c : ℝ) (u : V) : boundNorm B (c • u) = |c| * boundNorm B u := by
  refine le_antisymm (h.norm_smul_le c u) ?_
  by_cases hc : c = 0
  · rw [hc, abs_zero, zero_mul]
    exact norm_nonneg _
  · have h1 := h.norm_smul_le c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc, abs_inv] at h1
    have hc0 : 0 < |c| := abs_pos.mpr hc
    calc |c| * boundNorm B u ≤ |c| * (|c|⁻¹ * boundNorm B (c • u)) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = _ := mul_inv_cancel_left₀ hc0.ne' _

theorem norm_eq_zero_iff (u : V) : boundNorm B u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    exact h.separating fun ε hε => h.bound_of_lt (by rwa [hu])
  · rintro rfl
    have := h.norm_smul 0 0
    rwa [zero_smul, abs_zero, zero_mul] at this

/-- The axioms of a normed space for the norm of the bounds. -/
theorem core [Norm V] (hn : ∀ u : V, ‖u‖ = boundNorm B u) : NormedSpace.Core ℝ V where
  norm_nonneg u := by rw [hn]; exact norm_nonneg u
  norm_smul c u := by rw [hn, hn]; exact h.norm_smul c u
  norm_triangle u v := by rw [hn, hn, hn]; exact h.norm_add u v
  norm_eq_zero_iff u := by rw [hn]; exact h.norm_eq_zero_iff u

end IsNormBound

/-- Completeness: it suffices that every sequence that is Cauchy for the bounds has a limit for the bounds. -/
theorem complete_of_bounds {W : Type*} [NormedAddCommGroup W] {B : W → ℝ → Prop} (h1 : ∀ {u : W} {M : ℝ}, ‖u‖ < M → B u M)
    (h2 : ∀ {u : W} {M : ℝ}, 0 ≤ M → B u M → ‖u‖ ≤ M)
    (h : ∀ u : ℕ → W, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, B (u n - u m) ε) → ∃ v, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, B (u n - v) ε) :
    CompleteSpace W := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨v, hv⟩ := h u fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun n hn m hm => h1 (by rw [← dist_eq_norm]; exact hN n hn m hm)⟩
  refine ⟨v, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hv (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact (h2 (half_pos hε).le (hN n hn)).trans_lt (half_lt_self hε)⟩

end Steklov.Realization.Analytic
