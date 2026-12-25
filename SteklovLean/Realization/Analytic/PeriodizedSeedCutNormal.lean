module

public import SteklovLean.Realization.Analytic.PeriodizedSeedCutValues

@[expose] public section

/-! Exact exterior radial normal trace of the cutoff seed, with a genuine
neighborhood separation margin for periodization even when R=1. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem filledRadialCutoffDerivative_zero_closed_inner {r : ℝ} (hr : |r|≤1)
    (n : ℕ) (hn : 0<n) : filledRadialCutoffDerivative n r=0 := by
  have hc : IsClosed {x : ℝ | filledRadialCutoffDerivative n x=0} :=
    isClosed_eq (filledRadialCutoffDerivative_continuous n) continuous_const
  have hs : Ioo (-1:ℝ) 1⊆{x : ℝ | filledRadialCutoffDerivative n x=0} := by
    intro x hx
    exact filledRadialCutoffDerivative_zero_inside (abs_lt.mpr hx) n hn
  apply closure_minimal hs hc
  rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)]
  exact abs_le.mp hr

theorem holeFixedCutoffValue_hasDerivWithinAt_cut {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun r ↦ holeFixedCutoffValue R f.val.1 r θ)
      (-values (poissonNormalHolderCLM hα hα1 f).val.1 θ/R) (Ici R) R := by
  have hc : filledRadialCutoffDerivative 0 R=1 := by
    change filledRadialCutoffProfile R=1
    apply filledRadialCutoffProfile.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos hR,filledRadialCutoffProfile] using hR1
  have hD : HasDerivAt (filledRadialCutoffDerivative 0) 0 R := by
    have h := ((filledRadialCutoffProfile.contDiff : ContDiff ℝ ∞ (filledRadialCutoffProfile : ℝ→ℝ)).differentiable (by simp)).differentiableAt.hasDerivAt (x := R)
    have he : deriv (filledRadialCutoffProfile : ℝ→ℝ) R=0 := by
      simpa only [filledRadialCutoffDerivative,iteratedDeriv_one] using
        filledRadialCutoffDerivative_zero_closed_inner (r := R)
          (by simpa only [abs_of_pos hR] using hR1) 1 (by norm_num)
    rw [he] at h
    exact h
  have h := hD.hasDerivWithinAt.mul (holeExteriorPoissonValue_hasDerivWithinAt_boundary hR hα hα1 f θ)
  exact h.congr_deriv (by rw [hc]; ring)

theorem verticalPeriodization_eq_of_norm_lt_period_sub_two {L : ℝ} (hL : 3<L)
    (f : ℂ→ℝ) (hf : ∀ z, 2≤‖z‖ → f z=0) (z : ℂ) (hz : ‖z‖<L-2) :
    verticalPeriodization L f z=f z := by
  unfold verticalPeriodization
  rw [tsum_eq_single (0:ℤ) (by
    intro n hn
    apply hf
    have hn1 : (1:ℝ)≤|(n : ℝ)| := by
      have hni : n≤-1 ∨ 1≤n := by omega
      rcases hni with hni|hni
      · have hr : (n : ℝ)≤-1 := by exact_mod_cast hni
        linarith [neg_le_abs (n : ℝ)]
      · have hr : (1:ℝ)≤(n : ℝ) := by exact_mod_cast hni
        exact hr.trans (le_abs_self _)
    have he : ‖((((n : ℝ)*L : ℝ) : ℂ)*Complex.I)‖=|(n : ℝ)| *L := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by linarith : 0<L)]
    have hs := norm_sub_le (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) z
    rw [add_sub_cancel_left,he] at hs
    have hm := mul_le_mul_of_nonneg_right hn1 (by linarith : 0≤L)
    linarith)]
  simp only [Int.cast_zero,zero_mul,Complex.ofReal_zero,add_zero]

theorem verticalPeriodization_eventuallyEq_inner {L : ℝ} (hL : 3<L)
    (f : ℂ→ℝ) (hf : ∀ z, 2≤‖z‖ → f z=0) (z : ℂ) (hz : ‖z‖≤1) :
    verticalPeriodization L f =ᶠ[nhds z] f := by
  have ho : {w : ℂ | ‖w‖<L-2}∈nhds z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by change ‖z‖<L-2; linarith)
  filter_upwards [ho] with w hw
  exact verticalPeriodization_eq_of_norm_lt_period_sub_two hL f hf w hw

theorem holeCartesianFixedCutoffComplexValue_radial {R r : ℝ} (hr : 0<r)
    {α : ℝ≥0} (f : CircleC2Jet α) (θ : AddCircle (2*Real.pi)) :
    holeCartesianFixedCutoffComplexValue R f (holePolarPoint r 1 θ)=holeFixedCutoffValue R f.val.1 r θ := by
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have he : Complex.equivRealProdCLM (holePolarPoint r 1 (θ : AddCircle (2*Real.pi)))=realPolarPoint r θ := by
    change (r*1*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)),
      r*1*circleSine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))=realPolarPoint r θ
    rw [circleFirstCosine_real,circleFirstSine_real]
    simp only [mul_one,realPolarPoint]
  unfold holeCartesianFixedCutoffComplexValue
  rw [he,holeCartesianFixedCutoffValue_polar R f.val.1 hr]

theorem verticalPeriodizedSeed_cut_hasDerivWithinAt {L R : ℝ} (hL : 3<L)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun r ↦ verticalPeriodization L (holeCartesianFixedCutoffComplexValue R f)
      (holePolarPoint r 1 θ)) (-values (poissonNormalHolderCLM hα hα1 f).val.1 θ/R) (Ici R) R := by
  have hn : ‖holePolarPoint R 1 θ‖≤1 := by
    rw [holePolarPoint_norm hR.le (by norm_num : (0:ℝ)≤1),mul_one]
    exact hR1
  have hc : Continuous (fun r : ℝ ↦ holePolarPoint r 1 θ) := by
    change Continuous (fun r : ℝ ↦ Complex.equivRealProdCLM.symm
      (r*1*circleCosine (2*Real.pi) 1 θ,r*1*circleSine (2*Real.pi) 1 θ))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  have he := (verticalPeriodization_eventuallyEq_inner hL (holeCartesianFixedCutoffComplexValue R f)
    (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero_closed f z hz) _ hn).comp_tendsto (hc.tendsto R)
  have hg : (fun r ↦ verticalPeriodization L (holeCartesianFixedCutoffComplexValue R f) (holePolarPoint r 1 θ))
      =ᶠ[nhds R] (fun r ↦ holeFixedCutoffValue R f.val.1 r θ) := by
    filter_upwards [he,(isOpen_Ioi.mem_nhds hR)] with r her hr
    exact her.trans (holeCartesianFixedCutoffComplexValue_radial hr f θ)
  exact (holeFixedCutoffValue_hasDerivWithinAt_cut hR hR1 hα hα1 f θ).congr_of_eventuallyEq
    (hg.filter_mono nhdsWithin_le_nhds) hg.eq_of_nhds


theorem filledDoubling_physical_angular_period_gt_three {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) :
    3<2*Real.pi*filledDoublingScale d t0.val := by
  have hk := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t0.property)
  have hm := mul_le_mul_of_nonneg_left hk (by positivity : 0≤2*Real.pi)
  nlinarith [Real.pi_gt_three]

theorem physicalCentrePeriodization_cover_complex {k : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (f : ℂ→ℝ) (z : ℂ) :
    physicalCentrePeriodization k base f (filledDoublingCentreCover k base (Complex.equivRealProdCLM z))=
      verticalPeriodization (2*Real.pi*k) f z := by
  unfold physicalCentrePeriodization
  have hc := filledDoublingCentreCoordinates_cover hk base (Complex.equivRealProdCLM z)
  have he : (⟨k*((filledDoublingCentreCover k base (Complex.equivRealProdCLM z)).1-base.1),
      k*((filledDoublingCentreCover k base (Complex.equivRealProdCLM z)).2-base.2)⟩ : ℂ)=z :=
    Complex.equivRealProdCLM.injective hc
  rw [he]


end Steklov.Realization.Analytic
