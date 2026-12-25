module

public import SteklovLean.Realization.Finite.UniformLocalHorizontalProjection

@[expose] public section

/-! Uniform image neighbourhoods for the actual horizontal projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite

/-- A right inverse for multiplication by a positive scalar, with its
explicit norm bound. -/
def scalarIdRightInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : 0 < c) :
    (c • ContinuousLinearMap.id ℝ E).NonlinearRightInverse where
  toFun := fun y => c⁻¹ • y
  nnnorm := ⟨c⁻¹, (inv_nonneg.mpr hc.le)⟩
  bound' y := by
    change ‖c⁻¹ • y‖ ≤ c⁻¹ * ‖y‖
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  right_inv' y := by simp [smul_smul, hc.ne']

/-- The image of each actual horizontal ball contains a common target
ball. All bounds are uniform in the compact marked family. -/
theorem uniform_horizontal_image
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [ProperSpace P] [ProperSpace E]
    (H : P × E → E) (c : P → ℝ) (hc : Continuous c)
    (K : Set (P × E)) (hK : IsCompact K) {m : ℝ} (hm : 0 < m)
    (hH : ∀ z ∈ K, ContDiffAt ℝ ∞ H z)
    (hder : ∀ z ∈ K, horizontalPartialDerivative H z = c z.1 • ContinuousLinearMap.id ℝ E)
    (hlo : ∀ z ∈ K, m ≤ c z.1) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ z ∈ K,
      Set.InjOn (fun x => H (z.1,x)) (Metric.ball z.2 ε) ∧
      Metric.closedBall (H z) η ⊆ (fun x => H (z.1,x)) '' Metric.ball z.2 ε := by
  obtain ⟨ε,hε,hest⟩ := uniform_horizontal_linearization H c hc K hK hm hH hder hlo
  refine ⟨ε, m*ε/8, hε, by positivity, ?_⟩
  intro z hz
  let f := fun x => H (z.1,x)
  have hc0 : 0 < c z.1 := hm.trans_le (hlo z hz)
  have hap : ApproximatesLinearOn f (c z.1 • ContinuousLinearMap.id ℝ E)
      (Metric.ball z.2 ε) ⟨m/2, by positivity⟩ := by
    intro x hx y hy
    change ‖H (z.1,x) - H (z.1,y) - c z.1 • (x-y)‖ ≤ (m/2)*‖x-y‖
    exact hest z hz y hy x hx
  have hinj : Set.InjOn f (Metric.ball z.2 ε) := by
    intro x hx y hy he
    have hh := hest z hz y hy x hx
    change ‖f x - f y - c z.1 • (x-y)‖ ≤ m/2*‖x-y‖ at hh
    rw [he, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0] at hh
    have hl := mul_le_mul_of_nonneg_right (hlo z hz) (norm_nonneg (x-y))
    have hn : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  refine ⟨hinj, ?_⟩
  have hsub : Metric.closedBall z.2 (ε/2) ⊆ Metric.ball z.2 ε :=
    Metric.closedBall_subset_ball (by linarith)
  have hsur := hap.surjOn_closedBall_of_nonlinearRightInverse
    (scalarIdRightInverse (E := E) (c z.1) hc0) (by linarith : 0 ≤ ε/2) hsub
  have hr : m*ε/8 ≤ (((↑((scalarIdRightInverse (E := E) (c z.1) hc0).nnnorm) : ℝ)⁻¹ - m/2) * (ε/2)) := by
    change m*ε/8 ≤ (((c z.1)⁻¹)⁻¹ - m/2) * (ε/2)
    rw [inv_inv]
    nlinarith [hlo z hz]
  intro y hy
  obtain ⟨x,hx,he⟩ := hsur (show y ∈ Metric.closedBall (f z.2) _ from
    (Metric.closedBall_subset_closedBall hr) hy)
  exact ⟨x,hsub hx,he⟩

/-- Specialization to the genuine marked annulus horizontal projection. -/
theorem articleHorizontalProjection_compact_image
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hmark : ∀ z ∈ K, 0 < z.1.1 ∧ z.1.1 < 1 ∧
      z.2 = (Real.artanh z.1.1,z.1.2)) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ z ∈ K, m ≤ z.1.1) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ z ∈ K,
      Set.InjOn (fun x => articleJointHorizontalProjection (z.1,x)) (Metric.ball z.2 ε) ∧
      Metric.closedBall (articleJointHorizontalProjection z) η ⊆
        (fun x => articleJointHorizontalProjection (z.1,x)) '' Metric.ball z.2 ε := by
  apply uniform_horizontal_image articleJointHorizontalProjection Prod.fst continuous_fst
    K hK hm _ _ hlo
  · intro z hz
    obtain ⟨hc,hc1,he⟩ := hmark z hz
    rcases z with ⟨⟨c,θ⟩,q⟩
    dsimp at he
    subst q
    exact articleJointHorizontalProjection_contDiffAt hc hc1
  · intro z hz
    obtain ⟨hc,hc1,he⟩ := hmark z hz
    rcases z with ⟨⟨c,θ⟩,q⟩
    dsimp at he
    subst q
    exact articleJointHorizontalProjection_partial hc hc1

/-- The marked chart sends its original centre to zero. -/
theorem articleJointHorizontalProjection_center {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    articleJointHorizontalProjection ((c,θ),(Real.artanh c,θ)) = 0 := by
  simp [articleJointHorizontalProjection, articleHorizontalProjection, articleAnnulusVerticalParam,
    articleAnnulusVerticalCoordinates, articleActualAnnulusChart_center hc hc1]

/-- On the original physical chart, distances to the marked centre are
uniformly comparable with horizontal distances to the origin. -/
theorem articleHorizontalProjection_compact_radius
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hmark : ∀ z ∈ K, 0 < z.1.1 ∧ z.1.1 < 1 ∧
      z.2 = (Real.artanh z.1.1,z.1.2)) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ z ∈ K, m ≤ z.1.1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ q ∈ Metric.ball z.2 ε,
      (m/2)*‖q-z.2‖ ≤ ‖articleJointHorizontalProjection (z.1,q)‖ ∧
      ‖articleJointHorizontalProjection (z.1,q)‖ ≤ (z.1.1+m/2)*‖q-z.2‖ := by
  obtain ⟨ε,hε,h⟩ := articleHorizontalProjection_compact_bilipschitz hK hmark hm hlo
  refine ⟨ε,hε,?_⟩
  intro z hz q hq
  have hz' : articleJointHorizontalProjection (z.1,z.2) = 0 := by
    obtain ⟨hc,hc1,he⟩ := hmark z hz
    rcases z with ⟨⟨c,θ⟩,x⟩
    dsimp at he
    subst x
    exact articleJointHorizontalProjection_center hc hc1
  simpa only [hz', sub_zero] using h z hz z.2 (Metric.mem_ball_self hε) q hq

end SteklovLean.Realization.Finite


