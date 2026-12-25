module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Uniform summable jet bounds descend to the sum on the closed carrier,
including its boundary. Only the interior uses open-set differentiation. -/
theorem closedConvex_tsum_jet_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U S : Set E} (ho : IsOpen U) (hc : Convex ℝ U) (hcl : closure U = S)
    (hu : UniqueDiffOn ℝ S) (k : ℕ) (f : ℕ → E → F) (b : ℕ → ℕ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hb : ∀ j, Summable (b j))
    (hm : ∀ j i, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ b j i) :
    ContDiffOn ℝ k (fun x => ∑' i, f i x) S ∧
      ∀ x ∈ S, ‖iteratedFDerivWithin ℝ k (fun y => ∑' i, f i y) S x‖ ≤ ∑' i, b k i := by
  have hsub : U ⊆ S := hcl ▸ subset_closure
  induction k generalizing F b with
  | zero =>
    have h0 (i : ℕ) (x : E) (hx : x ∈ S) : ‖f i x‖ ≤ b 0 i := by
      simpa only [norm_iteratedFDeriv_zero] using hm 0 i x hx
    refine ⟨contDiffOn_zero.mpr (continuousOn_tsum
      (fun i => (hf i).continuous.continuousOn) (hb 0) h0),?_⟩
    intro x hx
    rw [norm_iteratedFDerivWithin_zero]
    have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i x)) (fun i => h0 i x hx) (hb 0)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun i => h0 i x hx) (hb 0))
  | succ k ih =>
    let g := fun i => fderiv ℝ (f i)
    let G := fun x => ∑' i, g i x
    let P := fun x => ∑' i, f i x
    have hg (i : ℕ) : ContDiff ℝ ∞ (g i) := (hf i).fderiv_right (by simp)
    have hn (j i : ℕ) (x : E) (hx : x ∈ S) :
        ‖iteratedFDeriv ℝ j (g i) x‖ ≤ b (j+1) i := by
      rw [show g i = fderiv ℝ (f i) from rfl,norm_iteratedFDeriv_fderiv]
      exact hm _ _ x hx
    obtain ⟨hG,hbound⟩ := ih (f := g) (b := fun j => b (j+1)) hg (fun j => hb _) hn
    have h0 (i : ℕ) (x : E) (hx : x ∈ S) : ‖f i x‖ ≤ b 0 i := by
      simpa only [norm_iteratedFDeriv_zero] using hm 0 i x hx
    have hP : ContinuousOn P S := continuousOn_tsum
      (fun i => (hf i).continuous.continuousOn) (hb 0) h0
    have hd (x : E) (hx : x ∈ U) : HasFDerivAt P (G x) x := by
      apply hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := g) (hb 1) ho hc.isPreconnected
        (fun i y _ => ((hf i).differentiable (by simp) y).hasFDerivAt) _ hx _ hx
      · intro i y hy
        simpa only [norm_iteratedFDeriv_zero] using hn 0 i y (hsub hy)
      · exact Summable.of_norm_bounded (hb 0) (fun i => h0 i x (hsub hx))
    have hw (x : E) (hx : x ∈ S) : HasFDerivWithinAt P (G x) S x := by
      have ht : Tendsto (fun y => fderiv ℝ P y) (𝓝[U] x) (𝓝 (G x)) := by
        apply ((hG.continuousOn x hx).mono hsub).tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hd y hy).fderiv.symm
      rw [← hcl]
      apply hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc ho _ ht
      rw [hcl]
      exact fun y hy => (hP y hy).mono hsub
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
      exact ⟨by simp,G,hG,hw⟩
    · intro x hx
      have he : EqOn (fderivWithin ℝ P S) G S := fun y hy => (hw y hy).fderivWithin (hu y hy)
      rw [← norm_iteratedFDerivWithin_fderivWithin hu hx,iteratedFDerivWithin_congr he hx]
      exact hbound x hx

end SteklovLean.Realization.Finite
