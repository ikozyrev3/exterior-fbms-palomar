module

public import SteklovLean.Realization.Finite.NativeErrorHolder
public import SteklovLean.Realization.Finite.NativeLogHolder
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

/-! Affine subtraction at a pole outside a punctured coordinate patch. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smooth centre may lie outside the open patch. Bounds are taken on
an ambient convex set containing the centre and the patch. -/
theorem affineRemainderAt_scaled_holder_external {s t : Set E} (ho : IsOpen s)
    (hst : s ⊆ t) (hc : Convex ℝ s) (hct : Convex ℝ t) {z : E} (hz : z ∈ t) {r α H : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hα : 0 < α) (hα1 : α < 1) (hH : 0 ≤ H)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r)
    (hdist : ∀ x ∈ t, dist x z ≤ 2*r)
    (f : E → F) (hf : ∀ x ∈ t, ContDiffAt ℝ ∞ f x) (k : ℕ)
    (hb : ∀ j ≤ k+2, ∀ x ∈ t, ‖iteratedFDeriv ℝ j f x‖ ≤ H) :
    ScaledHolder.MemScaledHolder s k α r (affineRemainderAt f z) ∧
      ScaledHolder.scaledHolderNorm s k α r (affineRemainderAt f z) ≤
        (((k:ℝ)+1)+(2:ℝ)^(1-α))*4*H*r^2 := by
  have hdf (x : E) (hx : x ∈ t) : DifferentiableAt ℝ f x :=
    (hf x hx).differentiableAt (by simp)
  have hdd (x : E) (hx : x ∈ t) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf x hx).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hess (x : E) (hx : x ∈ t) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb 2 (by omega) x hx
  have hgrad (x : E) (hx : x ∈ t) : ‖fderiv ℝ f x - fderiv ℝ f z‖ ≤ 2*H*r := by
    have hh := hct.norm_image_sub_le_of_norm_fderiv_le hdd hess hz hx
    have hd := hdist x hx
    rw [dist_eq_norm] at hd
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hd hH])
  have hdiff (x : E) (hx : x ∈ t) : DifferentiableAt ℝ (affineRemainderAt f z) x :=
    (affineRemainderAt_hasFDerivAt f z (hdf x hx)).differentiableAt
  have hval (x : E) (hx : x ∈ t) : ‖affineRemainderAt f z x‖ ≤ 4*H*r^2 := by
    have hh := hct.norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun y hy => by rw [(affineRemainderAt_hasFDerivAt f z (hdf y hy)).fderiv]; exact hgrad y hy)
      hz hx
    have hd := hdist x hx
    rw [dist_eq_norm] at hd
    have hz' : affineRemainderAt f z z = 0 := by simp [affineRemainderAt]
    rw [hz', sub_zero] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*H*r)])
  have hsmall (j : ℕ) (hj : j ≤ k+1) (x : E) (hx : x ∈ s) :
      r^j * ‖iteratedFDerivWithin ℝ j (affineRemainderAt f z) s x‖ ≤ 4*H*r^2 := by
    rw [iteratedFDerivWithin_of_isOpen j ho hx]
    rcases j with _|_|j
    · simpa [norm_iteratedFDeriv_zero] using hval x (hst hx)
    · rw [pow_one, norm_iteratedFDeriv_one,
        (affineRemainderAt_hasFDerivAt f z (hdf x (hst hx))).fderiv]
      have hh := mul_le_mul_of_nonneg_left (hgrad x (hst hx)) hr.le
      nlinarith [mul_nonneg hH (sq_nonneg r)]
    · rw [norm_iteratedFDeriv_affineRemainderAt f z x]
      · have hp : r^(j+2) ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 (by omega)
        have hh := hb (j+2) (by omega) x (hst hx)
        exact (mul_le_mul hp hh (norm_nonneg _) (sq_nonneg _)).trans
          (by nlinarith [mul_nonneg hH (sq_nonneg r)])
      · filter_upwards [ho.mem_nhds hx] with y hy
        exact hf y (hst hy)
  have hd : ContDiffOn ℝ (k+1) (affineRemainderAt f z) s := by
    intro x hx
    exact ((affineRemainderAt_contDiffAt f z x (hf x (hst hx))).of_le
      (by simp)).contDiffWithinAt
  obtain ⟨hm, hn⟩ := ScaledHolder.scaled_holder_from_jets_uniform hc ho hα hα1 hr
    (by positivity : 0 ≤ 4*H*r^2) hdiam hd hsmall
  exact ⟨hm, hn.trans_eq (by ring)⟩


/-- The complete normalized error after subtracting its smooth jet at the
pole, including when the pole is outside the punctured patch. The ambient
convex set supplies the line segments used in Taylor's estimate. -/
theorem exists_nativeError_externalCentre_holder_bound (k : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    {κ Λ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s t : Set ArticlePoleCoordinates,
      IsOpen s → Convex ℝ s → s ⊆ t → Convex ℝ t → t ⊆ K →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) →
      ∀ z ∈ t, (∀ x ∈ t, dist x z ≤ 2*r) →
      (∀ q ∈ s, κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ 1 ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ Λ*r ∧
        Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
          Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I)) →
      ScaledHolder.MemScaledHolder s k α r (nativeErrorWithSmoothJetRemoved p z) ∧
      ScaledHolder.scaledHolderNorm s k α r (nativeErrorWithSmoothJetRemoved p z) ≤
        C * (1+|Real.log κ|+|Real.log r|)*r^2 := by
  let A : ℕ → ℝ := fun j => Classical.choose (nativeScaledRemainder_compact_bound j hK)
  have hA (j : ℕ) : 0 < A j ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ K, ‖iteratedFDeriv ℝ j (nativeScaledRemainder p) q‖ ≤ A j :=
    Classical.choose_spec (nativeScaledRemainder_compact_bound j hK)
  let H := 1 + ∑ j ∈ Finset.range (k+3), A j
  have hH : 0 < H := by
    have hh : 0 ≤ ∑ j ∈ Finset.range (k+3), A j :=
      Finset.sum_nonneg (fun j _ => (hA j).1.le)
    dsimp [H]
    linarith
  have hAH (j : ℕ) (hj : j ≤ k+2) : A j ≤ H := by
    have hh : A j ≤ ∑ i ∈ Finset.range (k+3), A i :=
      Finset.single_le_sum (fun i _ => (hA i).1.le) (Finset.mem_range.mpr (by omega))
    dsimp [H]
    linarith
  obtain ⟨B,hB,hb⟩ := exists_nativeScaledLogTerm_radius_holder_bound k hK
    (Λ := Λ) hκ hα hα1
  let D := (((k:ℝ)+1)+(2:ℝ)^(1-α))*4*H
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨B+D, by positivity, ?_⟩
  intro p hp r hr hr1 s t hs hc hst hct ht hdiam z hz hdist hsep
  have hf (x : ArticlePoleCoordinates) (hx : x ∈ t) :
      ContDiffAt ℝ ∞ (nativeScaledRemainder p) x :=
    (nativeScaledRemainder_contDiffAt p x hp.1.1).comp x
      (show ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates => (p,y)) x by fun_prop)
  have hbound (j : ℕ) (hj : j ≤ k+2) (x : ArticlePoleCoordinates) (hx : x ∈ t) :
      ‖iteratedFDeriv ℝ j (nativeScaledRemainder p) x‖ ≤ H :=
    ((hA j).2 p hp x (ht hx)).trans (hAH j hj)
  obtain ⟨hm,hn⟩ := affineRemainderAt_scaled_holder_external hs hst hc hct hz
    hr hr1 hα hα1 hH.le hdiam hdist (nativeScaledRemainder p) hf k hbound
  obtain ⟨hm',hn'⟩ := hb p hp r hr s hs hc (hst.trans ht) hdiam hsep
  rw [nativeErrorWithSmoothJetRemoved_eq]
  refine ⟨hm'.add hm hs.uniqueDiffOn, ?_⟩
  have hh := ScaledHolder.scaledHolderNorm_add_le hs.uniqueDiffOn hm' hm
  have hl : 1 ≤ 1+|Real.log κ|+|Real.log r| := by
    linarith [abs_nonneg (Real.log κ), abs_nonneg (Real.log r)]
  have hn'' : ScaledHolder.scaledHolderNorm s k α r
      (affineRemainderAt (nativeScaledRemainder p) z) ≤ D*r^2 := by
    simpa only [D, mul_assoc] using hn
  calc
    _ ≤ _ := hh
    _ ≤ B*(1+|Real.log κ|+|Real.log r|)*r^2 + D*r^2 := add_le_add hn' hn''
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ D*r^2)
      nlinarith only [hh']

end
end SteklovLean.Realization.Finite


