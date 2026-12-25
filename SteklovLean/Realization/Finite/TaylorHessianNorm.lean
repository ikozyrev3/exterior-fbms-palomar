module

public import SteklovLean.Realization.Finite.GraphSlopeFromHessian

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
open Set
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Subtract the affine first jet at the origin. This changes neither
second derivatives nor Taylor remainders. -/
def centeredAffineRemainder (f : E → F) (x : E) : F :=
  f x - (f 0 + fderiv ℝ f 0 x)

theorem centeredAffineRemainder_hasFDerivAt (f : E → F) {x : E}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (centeredAffineRemainder f) (fderiv ℝ f x - fderiv ℝ f 0) x := by
  have h := hf.hasFDerivAt.sub ((hasFDerivAt_const (𝕜 := ℝ) (f 0) x).add
    (fderiv ℝ f 0).hasFDerivAt)
  change HasFDerivAt (centeredAffineRemainder f) _ x at h
  simpa only [zero_add] using h

theorem centeredAffineRemainder_fderiv {T : Set E} (ht : IsOpen T)
    (f : E → F) (hf : DifferentiableOn ℝ f T) :
    EqOn (fderiv ℝ (centeredAffineRemainder f))
      (fun x => fderiv ℝ f x - fderiv ℝ f 0) T := by
  intro x hx
  exact (centeredAffineRemainder_hasFDerivAt f ((hf x hx).differentiableAt (ht.mem_nhds hx))).fderiv


/-- Removing the affine jet makes the entire original scaled norm
quadratically small on a convex patch of radius r. -/
theorem centeredAffineRemainder_scaled_bound
    {T : Set E} (ht : IsOpen T) (hc : Convex ℝ T) (h0 : (0 : E) ∈ T)
    {a r H : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hH : 0 ≤ H)
    (hd : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*r)
    (f : E → F) (hf : DifferentiableOn ℝ f T)
    (hf' : DifferentiableOn ℝ (fderiv ℝ f) T) {k : ℕ}
    (hh : ScaledHolder.MemScaledHolder T (k+1) a r (fderiv ℝ (fderiv ℝ f)))
    (hhN : ScaledHolder.scaledHolderNorm T (k+1) a r (fderiv ℝ (fderiv ℝ f)) ≤ H) :
    ScaledHolder.MemScaledHolder T (k+3) a r (centeredAffineRemainder f) ∧
      ScaledHolder.scaledHolderNorm T (k+3) a r (centeredAffineRemainder f) ≤ 9*H*r^2 := by
  letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let g := fun x => fderiv ℝ f x - fderiv ℝ f 0
  have hg (x) (hx : x ∈ T) : HasFDerivAt g (fderiv ℝ (fderiv ℝ f) x) x := by
    simpa only [sub_zero] using
      (((hf' x hx).differentiableAt (ht.mem_nhds hx)).hasFDerivAt.sub_const (fderiv ℝ f 0))
  have hgD : DifferentiableOn ℝ g T := fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  have hge : EqOn (fderiv ℝ g) (fderiv ℝ (fderiv ℝ f)) T := fun x hx => (hg x hx).fderiv
  have hhg := hh.congr hge.symm
  have hhgN : ScaledHolder.scaledHolderNorm T (k+1) a r (fderiv ℝ g) ≤ H := by
    unfold ScaledHolder.scaledHolderNorm
    rw [ScaledHolder.eScaledHolderNorm_congr T (k+1) a r hge]
    exact hhN
  obtain ⟨hm,hn⟩ := scaledHolder_from_centered_derivative ht hc h0 ha ha1 hr hH hd
    g hgD (by simp [g]) hhg hhgN
  have he := centeredAffineRemainder_fderiv ht f hf
  have hm' := hm.congr he.symm
  have hn' : ScaledHolder.scaledHolderNorm T (k+2) a r
      (fderiv ℝ (centeredAffineRemainder f)) ≤ 3*H*r := by
    unfold ScaledHolder.scaledHolderNorm
    rw [ScaledHolder.eScaledHolderNorm_congr T (k+2) a r he]
    exact hn
  obtain ⟨hm'',hn''⟩ := scaledHolder_from_centered_derivative ht hc h0 ha ha1 hr
    (by positivity : 0 ≤ 3*H*r) hd (centeredAffineRemainder f)
    (fun x hx => (centeredAffineRemainder_hasFDerivAt f
      ((hf x hx).differentiableAt (ht.mem_nhds hx))).differentiableAt.differentiableWithinAt)
    (by simp [centeredAffineRemainder]) hm' hn'
  exact ⟨hm'',hn''.trans_eq (by ring)⟩


end SteklovLean.Realization.Finite


