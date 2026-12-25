module

public import SteklovLean.Realization.Finite.BoundaryKernelAngularIntegral

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Successive angular derivatives of the ORIGINAL radial resolvent,
constructed by genuine Fréchet differentiation in the angular direction. -/
def boundaryResolventAngularJet : ℕ → ℝ × ℝ → ℝ
  | 0 => fun p => boundaryRadialResolvent p.1 p.2
  | n + 1 => fun p => fderiv ℝ (boundaryResolventAngularJet n) p ((0 : ℝ), (1 : ℝ))

/-- Every finite angular jet is jointly smooth wherever the ORIGINAL
radial denominator is nonzero, including neighborhoods of radial endpoints. -/
theorem boundaryResolventAngularJet_contDiffAt (n : ℕ) (p : ℝ × ℝ)
    (hd : boundaryRadialLogDenominator p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (boundaryResolventAngularJet n) p := by
  induction n with
  | zero =>
    change ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => boundaryRadialResolvent p.1 p.2) p
    unfold boundaryRadialResolvent
    apply ContDiffAt.div
    · fun_prop
    · unfold boundaryRadialLogDenominator; fun_prop
    · exact hd
  | succ n ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Joint continuity of EVERY actual angular resolvent jet on the closed
radial interval and original nonsingular angular interval. -/
theorem boundaryResolventAngularJet_continuousOn (n : ℕ) :
    ContinuousOn (boundaryResolventAngularJet n)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro p hp
  exact (boundaryResolventAngularJet_contDiffAt n p
    (boundaryRadialLogDenominator_closed_pos hp.1 hp.2.1 hp.2.2).ne').continuousAt.continuousWithinAt

/-- Actual angular differentiation of each jet, rather than a formal
recurrence of candidate expressions. -/
theorem boundaryResolventAngularJet_hasDerivAt (n : ℕ) (r theta : ℝ)
    (hd : boundaryRadialLogDenominator r theta ≠ 0) :
    HasDerivAt (fun t => boundaryResolventAngularJet n (r,t))
      (boundaryResolventAngularJet (n + 1) (r,theta)) theta := by
  have hh := ((boundaryResolventAngularJet_contDiffAt n (r,theta) hd).differentiableAt
    (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ => (r,t)) ((0 : ℝ), (1 : ℝ)) theta :=
    (hasDerivAt_const theta r).prodMk (hasDerivAt_id theta)
  exact hh.comp_hasDerivAt theta hp


/-- Integral of a genuine angular resolvent jet against the original
weight. It is identified with derivatives of K_a below, not assumed so. -/
def boundaryKernelAngularIntegral (n : ℕ) (a theta : ℝ) : ℝ :=
  ∫ r : ℝ in 0..1, -(r ^ a) * boundaryResolventAngularJet n (r,theta)

/-- Every finite angular derivative may be passed through the ORIGINAL
resolvent integral for the FULL a>-1 range, including negative a. Local
uniform domination follows from the previously proved compactness theorem. -/
theorem boundaryKernelAngularIntegral_hasDerivAt (n : ℕ) {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (boundaryKernelAngularIntegral n a)
      (boundaryKernelAngularIntegral (n + 1) a theta) theta := by
  exact radial_weighted_integral_hasDerivAt (boundaryKernel_radial_moment ha).1.neg
    (boundaryResolventAngularJet_continuousOn n) (boundaryResolventAngularJet_continuousOn (n + 1))
    (fun r hr t ht' => boundaryResolventAngularJet_hasDerivAt n r t
      (boundaryRadialLogDenominator_closed_pos hr ht'.1 ht'.2).ne') ht ht2

/-- Exact integral formula for EVERY ACTUAL iterated angular derivative
of the ORIGINAL conditionally convergent Fourier kernel K_a, for all a>-1.
The induction transfers local equality of genuine derivatives at each step. -/
theorem boundaryShiftKernel_iteratedDeriv_eq_integral (n : ℕ) {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    iteratedDeriv n (boundaryShiftKernel a) theta = boundaryKernelAngularIntegral n a theta := by
  induction n generalizing theta with
  | zero => exact boundaryShiftKernel_eq_radialIntegral ha ht ht2
  | succ n ih =>
    have he : iteratedDeriv n (boundaryShiftKernel a) =ᶠ[𝓝 theta] boundaryKernelAngularIntegral n a := by
      filter_upwards [Ioo_mem_nhds ht ht2] with t ht'
      exact ih ht'.1 ht'.2
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (boundaryKernelAngularIntegral_hasDerivAt n ha ht ht2).deriv

/-- Actual differentiability of every iterated angular derivative of K_a;
no derivative of its conditionally convergent Fourier series is assumed. -/
theorem boundaryShiftKernel_iteratedDeriv_hasDerivAt (n : ℕ) {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (iteratedDeriv n (boundaryShiftKernel a))
      (boundaryKernelAngularIntegral (n + 1) a theta) theta := by
  apply (boundaryKernelAngularIntegral_hasDerivAt n ha ht ht2).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht ht2] with t ht'
  exact boundaryShiftKernel_iteratedDeriv_eq_integral n ha ht'.1 ht'.2

/-- The original conditional kernel is genuinely C-infinity in angle on
its full nonsingular interval for EVERY a>-1, including negative indices. -/
theorem boundaryShiftKernel_contDiffOn {a : ℝ} (ha : -1 < a) :
    ContDiffOn ℝ ∞ (boundaryShiftKernel a) (Ioo (0 : ℝ) (2 * Real.pi)) := by
  have hW (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
      HasDerivAt (iteratedDerivWithin n (boundaryShiftKernel a) (Ioo (0 : ℝ) (2 * Real.pi)))
        (boundaryKernelAngularIntegral (n + 1) a t) t := by
    apply (boundaryShiftKernel_iteratedDeriv_hasDerivAt n ha ht.1 ht.2).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv (n := (⊤ : ℕ∞)) isOpen_Ioo.uniqueDiffOn).mpr
  exact ⟨fun n _ t ht => (hW n t ht).continuousAt.continuousWithinAt,
    fun n _ t ht => (hW n t ht).differentiableAt.differentiableWithinAt⟩

theorem boundaryShiftKernel_contDiffAt {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    ContDiffAt ℝ ∞ (boundaryShiftKernel a) theta :=
  (boundaryShiftKernel_contDiffOn ha).contDiffAt (Ioo_mem_nhds ht ht2)

/-- Joint index/angle continuity of EVERY ACTUAL angular derivative of the
original K_a, including all negative indices a>-1. The majorant for each
finite order is proved on a compact radial/angular rectangle. -/
theorem boundaryShiftKernel_iteratedDeriv_joint_continuousAt (n : ℕ) {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv n (boundaryShiftKernel p.1) p.2) (a,theta) := by
  let b := (a - 1) / 2
  let l := theta / 2
  let u := (theta + 2 * Real.pi) / 2
  have hb : -1 < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  have hl : 0 < l := by dsimp [l]; linarith
  have hlt : l < theta := by dsimp [l]; linarith
  have htu : theta < u := by dsimp [u]; linarith
  have hu : u < 2 * Real.pi := by dsimp [u]; linarith
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc l u ⊆ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro p hp
    exact ⟨hp.1, lt_of_lt_of_le hl hp.2.1, lt_of_le_of_lt hp.2.2 hu⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((boundaryResolventAngularJet_continuousOn n).mono hsub).norm
  have hN : Ioi b ×ˢ Ioo l u ∈ 𝓝 ((a,theta) : ℝ × ℝ) :=
    (isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hba, hlt, htu⟩
  have hh := intervalIntegral.continuousAt_of_dominated_interval
    (F := fun p : ℝ × ℝ => fun r : ℝ => -(r ^ p.1) * boundaryResolventAngularJet n (r,p.2))
    (x₀ := (a,theta)) (bound := fun r : ℝ => r ^ b * max M 0)
    (a := 0) (b := 1) ?_ ?_ ((boundaryKernel_radial_moment hb).1.mul_const (max M 0)) ?_
  · apply hh.congr_of_eventuallyEq
    filter_upwards [hN] with p hp
    exact boundaryShiftKernel_iteratedDeriv_eq_integral n (lt_trans hb hp.1)
      (lt_trans hl hp.2.1) (lt_trans hp.2.2 hu)
  · filter_upwards [hN] with p hp
    have hC : ContinuousOn (fun r => boundaryResolventAngularJet n (r,p.2)) (uIcc 0 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (boundaryResolventAngularJet_continuousOn n).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr, lt_trans hl hp.2.1, lt_trans hp.2.2 hu⟩)
    have hi := (boundaryKernel_radial_moment (lt_trans hb hp.1)).1.neg.mul_continuousOn hC
    simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Pi.neg_apply] using hi.1.aestronglyMeasurable
  · filter_upwards [hN] with p hp
    filter_upwards [] with r hr
    have hr' : r ∈ Ioc (0 : ℝ) 1 := by
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
    have hrpow : 0 ≤ r ^ p.1 := (Real.rpow_pos_of_pos hr'.1 _).le
    have hres : ‖boundaryResolventAngularJet n (r,p.2)‖ ≤ max M 0 :=
      (hM (mem_image_of_mem (fun q : ℝ × ℝ => ‖boundaryResolventAngularJet n q‖)
        (show (r,p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc l u from
          ⟨⟨hr'.1.le, hr'.2⟩, hp.2.1.le, hp.2.2.le⟩))).trans (le_max_left _ _)
    rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hrpow]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hr'.1 hr'.2 hp.1.le)
      hres (norm_nonneg _) (Real.rpow_pos_of_pos hr'.1 _).le
  · filter_upwards [] with r hr
    have hr' : r ∈ Ioc (0 : ℝ) 1 := by
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
    have hpow : ContinuousAt (fun p : ℝ × ℝ => r ^ p.1) (a,theta) :=
      (Real.continuousAt_const_rpow hr'.1.ne').comp continuousAt_fst
    have hres : ContinuousAt (fun p : ℝ × ℝ => boundaryResolventAngularJet n (r,p.2)) (a,theta) := by
      have hm : ContinuousAt (fun p : ℝ × ℝ => (r,p.2)) (a,theta) :=
        continuousAt_const.prodMk continuousAt_snd
      exact (boundaryResolventAngularJet_contDiffAt n (r,theta)
        (boundaryRadialLogDenominator_closed_pos ⟨hr'.1.le, hr'.2⟩ ht ht2).ne').continuousAt.comp (f := fun p : ℝ × ℝ => (r,p.2)) hm
    exact hpow.neg.mul hres


end SteklovLean.Realization.Finite


