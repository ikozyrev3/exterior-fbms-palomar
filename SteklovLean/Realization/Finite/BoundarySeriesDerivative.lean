module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Differentiation at the left endpoint of an absolutely controlled
series. The derivatives are actual derivatives of the summands. -/
theorem hasDerivWithinAt_tsum_Ici_of_bounds {a b : ℝ} (hab : a < b)
    {f f' : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hf : ∀ n t, t ∈ Icc a b → HasDerivAt (f n) (f' n t) t)
    (hb : ∀ n t, t ∈ Icc a b → ‖f' n t‖ ≤ u n)
    (hc : ∀ n, ContinuousWithinAt (f' n) (Icc a b) a)
    (hs : Summable (fun n => f n a)) :
    HasDerivWithinAt (fun t => ∑' n, f n t) (∑' n, f' n a) (Ici a) a := by
  have hD (t : ℝ) (ht : t ∈ Icc a b) : Summable (fun n => f' n t) :=
    hu.of_norm_bounded (fun n => hb n t ht)
  have hF (t : ℝ) (ht : t ∈ Icc a b) : Summable (fun n => f n t) := by
    have hdiff (n : ℕ) : ‖f n t - f n a‖ ≤ u n * ‖t-a‖ :=
      (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hf n x hx).differentiableAt)
        (fun x hx => by rw [(hf n x hx).deriv]; exact hb n x hx)
        ⟨le_rfl,hab.le⟩ ht
    have hh := (hu.mul_right ‖t-a‖).of_norm_bounded hdiff
    simpa only [sub_add_cancel] using hh.add hs
  have hcont : ContinuousWithinAt (fun t => ∑' n, f n t) (Icc a b) a := by
    -- The same summable derivative bound controls the increment at a.
    have h : ∀ t ∈ Icc a b, ‖(∑' n, f n t) - ∑' n, f n a‖ ≤ (∑' n, u n) * ‖t-a‖ := by
      intro t ht
      rw [← (hF t ht).tsum_sub hs, ← tsum_mul_right]
      apply tsum_of_norm_bounded (hu.mul_right _).hasSum
      intro n
      exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hf n x hx).differentiableAt)
        (fun x hx => by rw [(hf n x hx).deriv]; exact hb n x hx)
        ⟨le_rfl,hab.le⟩ ht
    rw [ContinuousWithinAt]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun t : ℝ => (∑' n, u n) * ‖t-a‖) (𝓝[Icc a b] a) (𝓝 0) := by
      have hh : Continuous (fun t : ℝ => (∑' n, u n) * ‖t-a‖) := by fun_prop
      simpa using (hh.tendsto a).mono_left
        (show 𝓝[Icc a b] a ≤ _ from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 ht).2 ε hε] with t ht' ht''
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact (h t ht').trans_lt ht''
  have hlim : Tendsto (fun t => deriv (fun x => ∑' n, f n x) t)
      (𝓝[>] a) (𝓝 (∑' n, f' n a)) := by
    have hh : Tendsto (fun t => ∑' n, f' n t) (𝓝[>] a) (𝓝 (∑' n, f' n a)) := by
      apply tendsto_tsum_of_dominated_convergence hu
      · intro n
        have hh : 𝓝[>] a ≤ 𝓝[Icc a b] a := by
          rw [nhdsWithin_Icc_eq_nhdsGE hab]
          exact nhdsWithin_mono _ Ioi_subset_Ici_self
        exact (hc n).mono_left hh
      · filter_upwards [Ioo_mem_nhdsGT hab] with t ht n
        exact hb n t ⟨ht.1.le,ht.2.le⟩
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo a b).isPreconnected
      (g := f) (g' := f') (fun n x hx => hf n x ⟨hx.1.le,hx.2.le⟩)
      (fun n x hx => hb n x ⟨hx.1.le,hx.2.le⟩)
      ht (hF t ⟨ht.1.le,ht.2.le⟩) ht
    exact hder.deriv.symm
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a b)
  · intro t ht
    exact (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo a b).isPreconnected
      (g := f) (g' := f') (fun n x hx => hf n x ⟨hx.1.le,hx.2.le⟩)
      (fun n x hx => hb n x ⟨hx.1.le,hx.2.le⟩)
      ht (hF t ⟨ht.1.le,ht.2.le⟩) ht).differentiableAt.differentiableWithinAt
  · exact hcont.mono Ioo_subset_Icc_self
  · exact Ioo_mem_nhdsGT hab
  · exact hlim

end SteklovLean.Realization.Finite


