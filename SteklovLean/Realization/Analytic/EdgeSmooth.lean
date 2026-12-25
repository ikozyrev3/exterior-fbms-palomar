module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import SteklovLean.Realization.Analytic.NearIdentity

@[expose] public section

/-! **prop:operator, smoothness up to the edge of a half centre.** `inverse_smooth_within`: a continuous inverse of a map near the identity is smooth on the closed half domain.
`within_of_interior`: bounds for the derivatives in the interior hold up to the edge. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets
open Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

theorem inverse_smooth_within {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U W : Set E} {Q f : E → E} (hU : UniqueDiffOn ℝ U) (hW : UniqueDiffOn ℝ W)
    (sQ : ContDiffOn ℝ 3 Q U) (dQ : ∀ x ∈ U, ‖fderivWithin ℝ Q U x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) (cf : ContinuousOn f W) (mf : MapsTo f W U) (hf : ∀ p ∈ W, Q (f p) = p) :
    ContDiffOn ℝ 3 f W := by
  obtain ⟨_, _, inv⟩ := near_inverse_jets (E := E) 0
  let I : (E →L[ℝ] E) → E →L[ℝ] E := ContinuousLinearMap.inverse
  have d (p) (hp : p ∈ W) : HasFDerivWithinAt f (I (fderivWithin ℝ Q U (f p))) W p := by
    obtain ⟨L, hL⟩ := near_equiv ((dQ _ (mf hp)).trans (by norm_num))
    have h1 : HasFDerivWithinAt Q (L : E →L[ℝ] E) U (f p) := by rw [hL]; exact (sQ.differentiableOn (by norm_num) _ (mf hp)).hasFDerivWithinAt
    have h2 : Tendsto f (𝓝[W] p) (𝓝[U] (f p)) := (cf p hp).tendsto_nhdsWithin mf
    have h3 := HasFDerivWithinAt.of_local_left_inverse h2 h1 hp (eventually_mem_nhdsWithin.mono hf)
    rw [← hL]
    simp only [I, ContinuousLinearMap.inverse_equiv]
    exact h3
  have s1 : ContDiffOn ℝ 2 (fderivWithin ℝ Q U) U := sQ.fderivWithin hU (by norm_num)
  have step (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 2) (h : ContDiffOn ℝ n f W) : ContDiffOn ℝ (n + 1) f W := by
    refine contDiffOn_succ_of_fderivWithin (fun p hp => (d p hp).differentiableWithinAt) (fun h => absurd h (by simp)) ?_
    have h1 : ContDiffOn ℝ n (fun p => fderivWithin ℝ Q U (f p)) W := (s1.of_le hn).comp h mf
    have h2 : ContDiffOn ℝ n (fun p => I (fderivWithin ℝ Q U (f p))) W := fun p hp =>
      ContDiffAt.comp_contDiffWithinAt (g := I) (f := fun p => fderivWithin ℝ Q U (f p)) p ((inv _ ((dQ _ (mf hp)).trans (by norm_num))).1.of_le (by exact_mod_cast le_top)) (h1 p hp)
    exact h2.congr fun p hp => (d p hp).fderivWithin (hW p hp)
  have a0 : ContDiffOn ℝ (0 : ℕ) f W := contDiffOn_zero.mpr cf
  have a1 := step 0 (by norm_num) a0
  have a2 := step 1 (by norm_num) (a1.of_le (by norm_num))
  have a3 := step 2 (by norm_num) (a2.of_le (by norm_num))
  exact a3.of_le (by norm_num)

theorem within_of_interior {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {f : E → F} {n : ℕ} {M : ℝ} (hs : UniqueDiffOn ℝ s)
    (hc : s ⊆ closure (interior s)) (hf : ContDiffOn ℝ n f s) (b : ∀ j ≤ n, ∀ x ∈ interior s, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    ∀ j ≤ n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M := by
  intro j hj x hx
  have c : ContinuousWithinAt (fun y => ‖iteratedFDerivWithin ℝ j f s y‖) (interior s) x := ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hs).norm x hx).mono interior_subset
  have : (𝓝[interior s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hc hx)
  refine le_of_tendsto c ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hf.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).of_le (by exact_mod_cast hj)) (interior_subset hy)]
  exact b j hj y hy

/-- An open part of the side lies in the closure of its interior. -/
theorem side_closure (half : Bool) {O : Set ℂ} (hO : IsOpen O) : side half ∩ O ⊆ closure (interior (side half ∩ O)) := by
  have ne : (interior (side half)).Nonempty := by
    cases half
    · exact ⟨0, mem_interior_iff_mem_nhds.mpr univ_mem⟩
    · exact ⟨1, mem_interior_iff_mem_nhds.mpr (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)) fun y hy => (le_of_lt hy : 0 ≤ y.re))⟩
  intro x hx
  rw [interior_inter, hO.interior_eq, inter_comm]
  refine hO.inter_closure ⟨hx.2, ?_⟩
  rw [(side_convex half).closure_interior_eq_closure_of_nonempty_interior ne]
  exact subset_closure hx.1

end Steklov.Realization.Analytic.Jets
