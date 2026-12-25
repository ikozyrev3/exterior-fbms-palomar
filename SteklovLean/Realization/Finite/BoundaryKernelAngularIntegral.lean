module

public import SteklovLean.Realization.Finite.BoundaryKernelLogIntegral

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- A general weighted parameter-integral theorem. Joint continuity on the
closed radial interval and the open angular interval PROVES the local
integrable domination by compactness; it is not an extra domination premise. -/
theorem radial_weighted_integral_hasDerivAt
    {F F' : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 1)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
    (hF' : ContinuousOn F' (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => F (r, x)) (F' (r, t)) t)
    {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (fun t => ∫ r : ℝ in 0..1, w r * F (r, t))
      (∫ r : ℝ in 0..1, w r * F' (r, theta)) theta := by
  let l := theta / 2
  let u := (theta + 2 * Real.pi) / 2
  have hl : 0 < l := by dsimp [l]; linarith
  have hlt : l < theta := by dsimp [l]; linarith
  have htu : theta < u := by dsimp [u]; linarith
  have hu : u < 2 * Real.pi := by dsimp [u]; linarith
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc l u ⊆ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro p hp
    exact ⟨hp.1, lt_of_lt_of_le hl hp.2.1, lt_of_le_of_lt hp.2.2 hu⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image (hF'.mono hsub).norm
  have hbound (r t : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (ht' : t ∈ Ioo l u) :
      ‖F' (r,t)‖ ≤ max M 0 := by
    exact (hM (mem_image_of_mem _ ⟨hr, ht'.1.le, ht'.2.le⟩)).trans (le_max_left _ _)
  have hslice {G : ℝ × ℝ → ℝ}
      (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
      {t : ℝ} (ht' : t ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
      IntervalIntegrable (fun r => w r * G (r,t)) volume 0 1 := by
    apply hw.mul_continuousOn
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, ht'⟩)
  have hInt {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
      Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hg
  have hdom := hInt (hw.norm.mul_const (max M 0))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := fun t r => w r * F (r,t))
    (F' := fun t r => w r * F' (r,t)) (bound := fun r => ‖w r‖ * max M 0)
    (Ioo_mem_nhds hlt htu) ?_ (hInt (hslice hF ⟨ht, ht2⟩))
    (hInt (hslice hF' ⟨ht, ht2⟩)).aestronglyMeasurable ?_ hdom ?_
  · simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hmain.2
  · filter_upwards [Ioo_mem_nhds ht ht2] with t ht'
    exact (hInt (hslice hF ht')).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    intro t ht'
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound r t ⟨hr.1.le, hr.2⟩ ht') (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    intro t ht'
    exact (hd r ⟨hr.1.le, hr.2⟩ t ⟨lt_trans hl ht'.1, lt_trans ht'.2 hu⟩).const_mul (w r)

/-- Joint continuity of the ACTUAL source logarithm on the radial/angular
product where the denominators have been proved positive. -/
theorem boundaryRadialLog_joint_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => boundaryRadialLog p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro p hp
  exact (boundaryRadialLog_contDiffAt p.1 p.2
    (boundaryRadialLogDenominator_closed_pos hp.1 hp.2.1 hp.2.2).ne').continuousAt.continuousWithinAt

theorem boundaryRadialLogFirstDerivative_joint_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => boundaryRadialLogFirstDerivative p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
  unfold boundaryRadialLogFirstDerivative
  apply ContinuousOn.div
  · fun_prop
  · unfold boundaryRadialLogDenominator; fun_prop
  · intro p hp
    exact (boundaryRadialLogDenominator_closed_pos hp.1 hp.2.1 hp.2.2).ne'

theorem boundaryRadialLogSecondDerivative_joint_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => boundaryRadialLogSecondDerivative p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
  unfold boundaryRadialLogSecondDerivative
  apply ContinuousOn.div
  · fun_prop
  · unfold boundaryRadialLogDenominator; fun_prop
  · intro p hp
    exact pow_ne_zero _ (boundaryRadialLogDenominator_closed_pos hp.1 hp.2.1 hp.2.2).ne'

/-- First angular differentiation under the original weighted log integral,
including singular weights at radius zero when 0<a<1. -/
theorem boundaryKernel_weighted_log_hasDerivAt {a theta : ℝ} (ha : 0 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (fun t => ∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLog r t)
      (∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLogFirstDerivative r theta) theta := by
  exact radial_weighted_integral_hasDerivAt (boundaryKernel_radial_weight_normalized ha).1
    boundaryRadialLog_joint_continuousOn boundaryRadialLogFirstDerivative_joint_continuousOn
    (fun r hr t ht' => boundaryRadialLog_hasDerivAt r t
      (boundaryRadialLogDenominator_closed_pos hr ht'.1 ht'.2).ne') ht ht2

/-- Second justified angular exchange: this differentiates the PROVED
first-derivative integral, not a proposed curvature for K_a. -/
theorem boundaryKernel_weighted_first_hasDerivAt {a theta : ℝ} (ha : 0 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (fun t => ∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLogFirstDerivative r t)
      (∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLogSecondDerivative r theta) theta := by
  exact radial_weighted_integral_hasDerivAt (boundaryKernel_radial_weight_normalized ha).1
    boundaryRadialLogFirstDerivative_joint_continuousOn boundaryRadialLogSecondDerivative_joint_continuousOn
    (fun r hr t ht' => boundaryRadialLogFirstDerivative_hasDerivAt r t
      (boundaryRadialLogDenominator_closed_pos hr ht'.1 ht'.2).ne') ht ht2

/-- Derived expression for the first angular derivative, using the original
logarithmic integral. Differentiability is established below. -/
def boundaryKernelFirstDerivative (a theta : ℝ) : ℝ :=
  boundaryRadialLogFirstDerivative 1 theta -
    ∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLogFirstDerivative r theta

def boundaryKernelSecondDerivative (a theta : ℝ) : ℝ :=
  boundaryRadialLogSecondDerivative 1 theta -
    ∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLogSecondDerivative r theta

/-- Exact local equality with the original weighted logarithmic integral. -/
theorem boundaryShiftKernel_eventually_weighted_log {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    boundaryShiftKernel a =ᶠ[𝓝 theta] (fun t => boundaryRadialLog 1 t -
      ∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLog r t) := by
  filter_upwards [Ioo_mem_nhds ht ht2] with t ht'
  rw [boundaryShiftKernel_eq_log_integral ha ht'.1 ht'.2]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  ring

/-- Actual first derivative of the ORIGINAL conditional Fourier kernel for
a>=0, with the a=0 logarithmic germ treated explicitly. -/
theorem boundaryShiftKernel_hasDerivAt {a theta : ℝ} (ha : 0 ≤ a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (boundaryShiftKernel a) (boundaryKernelFirstDerivative a theta) theta := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    have hh := (boundaryRadialLog_hasDerivAt 1 theta
      (boundaryRadialLogDenominator_one_pos ht ht2).ne').congr_of_eventuallyEq
      (boundaryShiftKernel_zero_eventually_log ht ht2)
    simpa [boundaryKernelFirstDerivative] using hh
  · exact ((boundaryRadialLog_hasDerivAt 1 theta
      (boundaryRadialLogDenominator_one_pos ht ht2).ne').sub
      (boundaryKernel_weighted_log_hasDerivAt hp ht ht2)).congr_of_eventuallyEq
        (boundaryShiftKernel_eventually_weighted_log (by linarith) ht ht2)

/-- Actual derivative of the proved first-derivative expression. -/
theorem boundaryKernelFirstDerivative_hasDerivAt {a theta : ℝ} (ha : 0 ≤ a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (boundaryKernelFirstDerivative a) (boundaryKernelSecondDerivative a theta) theta := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    have heq : boundaryKernelFirstDerivative 0 = boundaryRadialLogFirstDerivative 1 := by
      funext t
      simp [boundaryKernelFirstDerivative]
    rw [heq]
    simpa [boundaryKernelSecondDerivative] using
      boundaryRadialLogFirstDerivative_hasDerivAt 1 theta
        (boundaryRadialLogDenominator_one_pos ht ht2).ne'
  · exact (boundaryRadialLogFirstDerivative_hasDerivAt 1 theta
      (boundaryRadialLogDenominator_one_pos ht ht2).ne').sub
      (boundaryKernel_weighted_first_hasDerivAt hp ht ht2)

/-- True second derivative of the ORIGINAL K_a; the needed germ equality
of its actual first derivative is proved from actual first derivatives. -/
theorem boundaryShiftKernel_hasSecondDerivAt {a theta : ℝ} (ha : 0 ≤ a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (deriv (boundaryShiftKernel a)) (boundaryKernelSecondDerivative a theta) theta := by
  apply (boundaryKernelFirstDerivative_hasDerivAt ha ht ht2).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht ht2] with t ht'
  exact (boundaryShiftKernel_hasDerivAt ha ht'.1 ht'.2).deriv

/-- The SOURCE curvature identity for the ACTUAL second derivative. -/
theorem boundaryShiftKernel_second_eq_neg_curvature_integral {a theta : ℝ} (ha : 0 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    deriv (deriv (boundaryShiftKernel a)) theta =
      -(∫ r : ℝ in 0..1, boundaryKernelWeightedCurvature a theta r) := by
  rw [(boundaryShiftKernel_hasSecondDerivAt ha.le ht ht2).deriv]
  have hC : ContinuousOn (fun r => boundaryRadialLogSecondDerivative r theta) (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact boundaryRadialLogSecondDerivative_joint_continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, ht, ht2⟩)
  obtain ⟨hw, hnorm⟩ := boundaryKernel_radial_weight_normalized ha
  have hJ := hw.mul_continuousOn hC
  have hconst := hw.mul_const (boundaryRadialLogSecondDerivative 1 theta)
  have hEq : (∫ r : ℝ in 0..1, boundaryKernelWeightedCurvature a theta r) =
      (∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLogSecondDerivative r theta) -
      boundaryRadialLogSecondDerivative 1 theta := by
    calc
      _ = ∫ r : ℝ in 0..1, (a * r ^ (a - 1)) * boundaryRadialLogSecondDerivative r theta -
          (a * r ^ (a - 1)) * boundaryRadialLogSecondDerivative 1 theta := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
        intro r hr
        rw [boundaryKernelWeightedCurvature_eq_formula a ⟨hr.1.le, hr.2.le⟩ ht ht2]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub hJ hconst, intervalIntegral.integral_mul_const, hnorm, one_mul]
  rw [hEq]
  unfold boundaryKernelSecondDerivative
  ring

/-- Full concavity assertion of the source boundary-kernel lemma, for every
a>=0 and every angle in the original open nonsingular period. -/
theorem boundaryShiftKernel_second_neg {a theta : ℝ} (ha : 0 ≤ a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    deriv (deriv (boundaryShiftKernel a)) theta < 0 := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    exact boundaryShiftKernel_zero_second_neg ht ht2
  · rw [boundaryShiftKernel_second_eq_neg_curvature_integral hp ht ht2]
    exact neg_neg_of_pos (boundaryKernelWeightedCurvature_integral_pos hp ht ht2)

/-- Actual second derivative of any affine average of two source kernels.
Both differentiations are justified locally, including zero indices. -/
theorem boundaryShiftKernel_average_hasSecondDerivAt {a b C theta : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (deriv (fun t => C + (1 / 2 : ℝ) *
      (boundaryShiftKernel a t + boundaryShiftKernel b t)))
      ((1 / 2 : ℝ) * (boundaryKernelSecondDerivative a theta +
        boundaryKernelSecondDerivative b theta)) theta := by
  have hh := ((boundaryKernelFirstDerivative_hasDerivAt ha ht ht2).add
    (boundaryKernelFirstDerivative_hasDerivAt hb ht ht2)).const_mul (1 / 2 : ℝ)
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht ht2] with t ht'
  exact ((((boundaryShiftKernel_hasDerivAt ha ht'.1 ht'.2).add
    (boundaryShiftKernel_hasDerivAt hb ht'.1 ht'.2)).const_mul (1 / 2 : ℝ)).const_add C).deriv

theorem boundaryShiftKernel_average_second_neg {a b C theta : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    deriv (deriv (fun t => C + (1 / 2 : ℝ) *
      (boundaryShiftKernel a t + boundaryShiftKernel b t))) theta < 0 := by
  have hna := boundaryShiftKernel_second_neg ha ht ht2
  have hnb := boundaryShiftKernel_second_neg hb ht ht2
  rw [(boundaryShiftKernel_hasSecondDerivAt ha ht ht2).deriv] at hna
  rw [(boundaryShiftKernel_hasSecondDerivAt hb ht ht2).deriv] at hnb
  rw [(boundaryShiftKernel_average_hasSecondDerivAt ha hb ht ht2).deriv]
  linarith

/-- The original c=4/5 example has ACTUAL strictly negative second derivative. -/
theorem boundaryArticleKernel_four_fifths_second_neg {theta : ℝ}
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    deriv (deriv (boundaryArticleKernel (4 / 5))) theta < 0 := by
  have he : boundaryArticleKernel (4 / 5) = (fun t => -10 / 7 + (1 / 2 : ℝ) *
      (boundaryShiftKernel (1 / 5) t + boundaryShiftKernel (7 / 5) t)) :=
    funext boundaryArticleKernel_four_fifths
  rw [he]
  exact boundaryShiftKernel_average_second_neg (by norm_num) (by norm_num) ht ht2

/-- Literal K_* from the source, reusing the original conditional kernels. -/
def boundaryStarKernel (theta : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (boundaryShiftKernel 0 theta + boundaryShiftKernel (Real.sqrt 2) theta)

/-- The ACTUAL K_* second derivative is strictly negative on (0,2pi). -/
theorem boundaryStarKernel_second_neg {theta : ℝ}
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    deriv (deriv boundaryStarKernel) theta < 0 := by
  have he : boundaryStarKernel = (fun t => (0 : ℝ) + (1 / 2 : ℝ) *
      (boundaryShiftKernel 0 t + boundaryShiftKernel (Real.sqrt 2) t)) := by
    funext t
    simp only [boundaryStarKernel, zero_add]
  rw [he]
  exact boundaryShiftKernel_average_second_neg le_rfl (Real.sqrt_nonneg _) ht ht2


end SteklovLean.Realization.Finite


