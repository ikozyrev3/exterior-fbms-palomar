module

public import SteklovLean.SmoothFieldFiniteRegularity

@[expose] public section

/-! Smoothness along the zero-time slice and local composition for a
fixed actual solution family. Neither property is supplied as flow data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldLocalComposition
open SmoothFieldFamilyUniqueness SmoothFieldFiniteRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every fixed continuous local solution family of a smooth field is
smooth at all its zero-time initial points. -/
theorem infty_at_zero_slice {f : E → E} {U : Set E} {x₀ : E} {δ : ℝ}
    {α : E × ℝ → E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hδ : 0 < δ)
    (hc : ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ))
    (h0 : ∀ x ∈ ball x₀ δ, α (x, 0) = x)
    (hd : ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
      α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t)
    {x : E} (hx : x ∈ ball x₀ δ) : ContDiffAt ℝ ∞ α (x, (0 : ℝ)) := by
  have hxU : x ∈ U := by simpa only [h0 x hx] using (hd x hx 0 (mem_ball_self hδ)).1
  obtain ⟨r, β, hr, hβ, hn, hβ0, hβd⟩ := exists_infty_at_initial hU hf hxU
  have hW : ball x₀ δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (x, (0 : ℝ)) :=
    prod_mem_nhds (isOpen_ball.mem_nhds hx) (ball_mem_nhds _ hδ)
  have hW' : ball x r ×ˢ ball (0 : ℝ) r ∈ 𝓝 (x, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hr) (ball_mem_nhds _ hr)
  have heq : α =ᶠ[𝓝 (x, (0 : ℝ))] β := by
    apply eventuallyEq_families ((hf.contDiffAt (hU.mem_nhds hxU)).of_le (by simp))
      (hc.continuousAt hW) (hβ.continuousAt hW') (h0 x hx) (hβ0 x (mem_ball_self hr))
    · filter_upwards [isOpen_ball.mem_nhds hx, ball_mem_nhds x hr] with y hy hy'
      rw [h0 y hy, hβ0 y hy']
    · filter_upwards [hW] with p hp
      exact (hd p.1 hp.1 p.2 hp.2).2
    · filter_upwards [hW'] with p hp
      exact (hβd p.1 hp.1 p.2 hp.2).2
  exact hn.congr_of_eventuallyEq heq


end SteklovLean.SmoothFieldLocalComposition


