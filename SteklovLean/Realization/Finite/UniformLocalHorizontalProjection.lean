module

public import SteklovLean.Realization.Finite.NativeAnnulusChartParameters

@[expose] public section

/-! Uniform local inversion estimates for the horizontal projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

section
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizontalPartialDerivative (H : P × E → E) (z : P × E) : E →L[ℝ] E :=
  fderiv ℝ (fun q => H (z.1,q)) z.2

theorem horizontalPartialDerivative_continuousAt {H : P × E → E} {z : P × E}
    (hH : ContDiffAt ℝ ∞ H z) : ContinuousAt (horizontalPartialDerivative H) z := by
  have hh : ContDiffAt ℝ ∞ (horizontalPartialDerivative H) z := by
    unfold horizontalPartialDerivative
    have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun (v : P × E) (q : E) => H (v.1,q)))
        (z,z.2) := by
      exact hH.comp _ (show ContDiffAt ℝ ∞ (fun w : (P × E) × E => (w.1.1,w.2))
        (z,z.2) by fun_prop)
    exact hc.fderiv_succ (show ContDiffAt ℝ ∞ (fun v : P × E => v.2) z by fun_prop)
  exact hh.continuousAt

/-- On a common ball the actual horizontal map is quantitatively close to
its scalar linearization. The estimate is uniform over compact marked
parameters. -/
theorem uniform_horizontal_linearization
    [ProperSpace P] [ProperSpace E]
    (H : P × E → E) (c : P → ℝ) (hc : Continuous c)
    (K : Set (P × E)) (hK : IsCompact K) {m : ℝ} (hm : 0 < m)
    (hH : ∀ z ∈ K, ContDiffAt ℝ ∞ H z)
    (hder : ∀ z ∈ K, horizontalPartialDerivative H z = c z.1 • ContinuousLinearMap.id ℝ E)
    (_hlo : ∀ z ∈ K, m ≤ c z.1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ x ∈ Metric.ball z.2 ε, ∀ y ∈ Metric.ball z.2 ε,
      ‖H (z.1,y) - H (z.1,x) - c z.1 • (y-x)‖ ≤ (m/2)*‖y-x‖ := by
  let D := fun z : P × E => horizontalPartialDerivative H z -
    c z.1 • ContinuousLinearMap.id ℝ E
  let S : Set (P × E) := {z | ContDiffAt ℝ 1 H z ∧ ‖D z‖ < m/2}
  have hsub : K ⊆ interior S := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    have hd : ContinuousAt D z :=
      (horizontalPartialDerivative_continuousAt (hH z hz)).sub
        ((hc.comp continuous_fst).continuousAt.smul continuousAt_const)
    have hd0 : D z = 0 := by dsimp [D]; rw [hder z hz, sub_self]
    have hnear : ∀ᶠ w in 𝓝 z, ‖D w‖ < m/2 := by
      apply hd.norm.eventually_lt_const
      change ‖D z‖ < m/2
      rw [hd0, norm_zero]
      linarith
    have hsm : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 H w :=
      ((hH z hz).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    exact hsm.and hnear
  obtain ⟨ε,hε,hεsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hsub
  refine ⟨ε, hε, ?_⟩
  intro z hz x hx y hy
  have hmem (u : E) (hu : u ∈ Metric.ball z.2 ε) : (z.1,u) ∈ S := by
    apply interior_subset (hεsub ?_)
    apply Metric.mem_cthickening_of_dist_le (z.1,u) z ε K hz
    simpa [Prod.dist_eq] using (le_of_lt (show dist u z.2 < ε from hu))
  have hdif (u : E) (hu : u ∈ Metric.ball z.2 ε) :
      DifferentiableAt ℝ (fun q => H (z.1,q)) u := by
    have hh := (hmem u hu).1
    exact ((hh.differentiableAt (by norm_num)).comp u
      (differentiableAt_const z.1 |>.prodMk differentiableAt_id))
  have hbd (u : E) (hu : u ∈ Metric.ball z.2 ε) :
      ‖fderiv ℝ (fun q => H (z.1,q)) u - c z.1 • ContinuousLinearMap.id ℝ E‖ ≤ m/2 :=
    (hmem u hu).2.le
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le' hdif hbd hx hy

/-- The same quantitative estimate implies injectivity and controls the
inverse on each actual horizontal image. -/
theorem uniform_horizontal_bilipschitz
    [ProperSpace P] [ProperSpace E]
    (H : P × E → E) (c : P → ℝ) (hc : Continuous c)
    (K : Set (P × E)) (hK : IsCompact K) {m : ℝ} (hm : 0 < m)
    (hH : ∀ z ∈ K, ContDiffAt ℝ ∞ H z)
    (hder : ∀ z ∈ K, horizontalPartialDerivative H z = c z.1 • ContinuousLinearMap.id ℝ E)
    (hlo : ∀ z ∈ K, m ≤ c z.1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ x ∈ Metric.ball z.2 ε, ∀ y ∈ Metric.ball z.2 ε,
      (m/2)*‖y-x‖ ≤ ‖H (z.1,y)-H (z.1,x)‖ ∧
      ‖H (z.1,y)-H (z.1,x)‖ ≤ (c z.1 + m/2)*‖y-x‖ := by
  obtain ⟨ε,hε,hest⟩ := uniform_horizontal_linearization H c hc K hK hm hH hder hlo
  refine ⟨ε,hε,?_⟩
  intro z hz x hx y hy
  have h := hest z hz x hx y hy
  have hc0 : 0 ≤ c z.1 := (hm.le.trans (hlo z hz))
  have h1 := norm_sub_norm_le (c z.1 • (y-x)) (H (z.1,y)-H (z.1,x))
  have h2 := norm_sub_le (H (z.1,y)-H (z.1,x)-c z.1 • (y-x)) (-(c z.1 • (y-x)))
  rw [norm_sub_rev (c z.1 • (y-x)) (H (z.1,y)-H (z.1,x)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0] at h1
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc0] at h2
  constructor
  · have := mul_le_mul_of_nonneg_right (hlo z hz) (norm_nonneg (y-x))
    linarith
  · linarith

end

/-- The actual horizontal projection, with the annulus and marked angle
as parameters. -/
def articleJointHorizontalProjection (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  articleHorizontalProjection (articleAnnulusVerticalParam z.1.1 z.1.2) z.2

theorem articleJointHorizontalProjection_contDiffAt {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ articleJointHorizontalProjection ((c,θ),(Real.artanh c,θ)) := by
  have hh := articleActualAnnulusChart_joint_contDiffAt (θ := θ) (p := 0) hc hc1 rfl rfl
  have hm : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((z.1.1,z.1.2),((0:ℝ),z.2))) ((c,θ),(Real.artanh c,θ)) := by fun_prop
  have hh' : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      articleActualAnnulusChart z.1.1 z.1.2 0 z.2.1 z.2.2)
      ((c,θ),(Real.artanh c,θ)) := by
    exact hh.comp ((c,θ),(Real.artanh c,θ))
      (g := fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
        articleActualAnnulusChart z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
      (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((z.1.1,z.1.2),((0:ℝ),z.2))) hm
  exact (articleAnnulusVerticalCoordinates_contDiff.contDiffAt.comp _ hh').fst

theorem articleJointHorizontalProjection_partial {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    horizontalPartialDerivative articleJointHorizontalProjection ((c,θ),(Real.artanh c,θ)) =
      c • ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  (articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ).fderiv

/-- Uniform bilipschitz bounds for the actual horizontal projection near
any compact family of marked annulus boundary points. -/
theorem articleHorizontalProjection_compact_bilipschitz
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hmark : ∀ z ∈ K, 0 < z.1.1 ∧ z.1.1 < 1 ∧
      z.2 = (Real.artanh z.1.1,z.1.2)) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ z ∈ K, m ≤ z.1.1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ x ∈ Metric.ball z.2 ε, ∀ y ∈ Metric.ball z.2 ε,
      (m/2)*‖y-x‖ ≤ ‖articleJointHorizontalProjection (z.1,y)-articleJointHorizontalProjection (z.1,x)‖ ∧
      ‖articleJointHorizontalProjection (z.1,y)-articleJointHorizontalProjection (z.1,x)‖ ≤
        (z.1.1 + m/2)*‖y-x‖ := by
  apply uniform_horizontal_bilipschitz articleJointHorizontalProjection Prod.fst continuous_fst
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

end SteklovLean.Realization.Finite


