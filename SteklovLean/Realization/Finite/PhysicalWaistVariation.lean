module

public import SteklovLean.Realization.Finite.DoublingResidualNormalization
public import SteklovLean.Realization.Finite.LimitingResidualSmoothness

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The ORIGINAL full/half waist ratio at every original bridge label. -/
def doublingChartWaistRatio (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (e : ZMod gamma ⊕ ZMod b) (v : DoublingInputVariations gamma b) : ℝ :=
  Sum.elim (doublingFullWeight (polygonDoublingInputChart gamma b v))
    (doublingBoundaryWeight (polygonDoublingInputChart gamma b v)) e

/-- Genuine joint smoothness of the original affine waist ratios. -/
theorem doublingChartWaistRatio_contDiff (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (e : ZMod gamma ⊕ ZMod b) : ContDiff ℝ ∞ (doublingChartWaistRatio gamma b e) := by
  have hp := doublingCoordinateProjections_contDiff (I := ZMod gamma) (J := ZMod b)
  cases e with
  | inl i =>
    change ContDiff ℝ ∞ (fun v : DoublingInputVariations gamma b => doublingFullWeight (polygonDoublingInputChart gamma b v) i)
    exact (hp.2.2.1 i).comp (polygonDoublingInputChart_contDiff gamma b)
  | inr j =>
    change ContDiff ℝ ∞ (fun v : DoublingInputVariations gamma b => doublingBoundaryWeight (polygonDoublingInputChart gamma b v) j)
    exact (hp.2.2.2.1 j).comp (polygonDoublingInputChart_contDiff gamma b)

/-- Actual source physical waist a_e=tau*omega_i or tau*kappa_j, with
ORIGINAL tau=exp(varsigma/d) and both native bridge-label families retained. -/
def doublingChartPhysicalWaist (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (d : ℝ) (e : ZMod gamma ⊕ ZMod b) (v : DoublingInputVariations gamma b) : ℝ :=
  finiteDoublingWaistScale (doublingVarsigma (polygonDoublingInputChart gamma b v)) d*
    doublingChartWaistRatio gamma b e v


/-- ONE original input ball has positive full/half waist ratios and a
uniform Lipschitz bound for their ACTUAL logarithms, derived from genuine
smoothness, compactness and the convex mean-value theorem. -/
theorem doublingChartWaistRatio_log_uniform_lipschitz (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r → ∀ e, 0 < doublingChartWaistRatio gamma b e v) ∧
      (∀ v w : DoublingInputVariations gamma b, ‖v‖ ≤ r → ‖w‖ ≤ r → ∀ e,
        |Real.log (doublingChartWaistRatio gamma b e v)-Real.log (doublingChartWaistRatio gamma b e w)| ≤ C*‖v-w‖) := by
  have hp0 (e : ZMod gamma ⊕ ZMod b) : 0 < doublingChartWaistRatio gamma b e 0 := by
    cases e with
    | inl i =>
      change 0 < doublingFullWeight (polygonDoublingInputChart gamma b 0) i
      rw [polygonDoublingInputChart_zero]
      exact (regularPolygonDoublingCoordinates_positive gamma b).1 i
    | inr j =>
      change 0 < doublingBoundaryWeight (polygonDoublingInputChart gamma b 0) j
      rw [polygonDoublingInputChart_zero]
      exact (regularPolygonDoublingCoordinates_positive gamma b).2 j
  have hnear : ∀ᶠ v : DoublingInputVariations gamma b in 𝓝 0,
      ∀ e, 0 < doublingChartWaistRatio gamma b e v :=
    Filter.eventually_all.mpr (fun e => (doublingChartWaistRatio_contDiff gamma b e).continuous.continuousAt.eventually
      (Ioi_mem_nhds (hp0 e)))
  obtain ⟨epsilon,hepsilon,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := epsilon/2
  have hr : 0 < r := by dsimp [r]; positivity
  let K := Metric.closedBall (0 : DoublingInputVariations gamma b) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hp (v : DoublingInputVariations gamma b) (hv : v ∈ K) (e : ZMod gamma ⊕ ZMod b) :
      0 < doublingChartWaistRatio gamma b e v := by
    apply hball (show dist v 0 < epsilon from ?_) e
    rw [dist_zero_right]
    have hh : ‖v‖ ≤ r := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv
    dsimp [r] at hh
    linarith
  have hsm (e : ZMod gamma ⊕ ZMod b) (v : DoublingInputVariations gamma b) (hv : v ∈ K) :
      ContDiffAt ℝ ∞ (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v :=
    (doublingChartWaistRatio_contDiff gamma b e).contDiffAt.log (hp v hv e).ne'
  have hbounds : ∀ e : ZMod gamma ⊕ ZMod b, ∃ C : ℝ, 0 < C ∧ ∀ v ∈ K,
      ‖fderiv ℝ (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖ ≤ C := by
    intro e
    have hc : ContinuousOn (fun v : DoublingInputVariations gamma b =>
        ‖fderiv ℝ (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖) K := by
      intro v hv
      exact ((hsm e v hv).continuousAt_fderiv (by simp)).norm.continuousWithinAt
    obtain ⟨C,hC⟩ := hK.bddAbove_image hc
    refine ⟨max C 0+1,by positivity,?_⟩
    intro v hv
    exact (hC (mem_image_of_mem _ hv)).trans (by linarith [le_max_left C 0])
  choose A hA hbound using hbounds
  let C := (∑ e : ZMod gamma ⊕ ZMod b, A e)+1
  have hC : 0 < C := by
    have hh := Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) => (hA e).le)
    dsimp [C]; linarith
  refine ⟨r,C,hr,hC,?_,?_⟩
  · intro v hv e
    exact hp v (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv) e
  · intro v w hv hw e
    have hvK : v ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv
    have hwK : w ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hw
    have hb : ∀ x ∈ K, ‖fderiv ℝ (fun y => Real.log (doublingChartWaistRatio gamma b e y)) x‖ ≤ C := by
      intro x hx
      have hle : A e ≤ ∑ q : ZMod gamma ⊕ ZMod b, A q :=
        Finset.single_le_sum (fun q _ => (hA q).le) (Finset.mem_univ e)
      exact (hbound e x hx).trans (by dsimp [C]; linarith)
    have hh := (convex_closedBall (0 : DoublingInputVariations gamma b) r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hsm e x hx).differentiableAt (by simp)) hb hwK hvK
    exact hh


end SteklovLean.Realization.Finite


