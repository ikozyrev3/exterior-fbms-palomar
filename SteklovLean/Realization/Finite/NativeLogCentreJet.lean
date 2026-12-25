module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import SteklovLean.Realization.Finite.NativeScaledLogJets

@[expose] public section

/-! First jet of the vanishing quadratic logarithmic term. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- A quadratic logarithmic bound gives a zero first derivative at the
centre, even when the function has no second derivative there. -/
theorem hasFDerivAt_zero_of_quadratic_log_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z : E} {C : ℝ} (_hC : 0 ≤ C) (hz : f z = 0)
    (hb : ∀ᶠ x in 𝓝 z, |f x| ≤ C*(1+|Real.log ‖x-z‖|)*‖x-z‖^2) :
    HasFDerivAt f (0 : E →L[ℝ] ℝ) z := by
  apply hasFDerivAt_iff_tendsto.mpr
  have ht : Tendsto (fun x : E => ‖x-z‖) (𝓝 z) (𝓝 0) := by
    simpa using ((continuous_id.sub continuous_const).norm.continuousAt :
      ContinuousAt (fun x : E => ‖x-z‖) z).tendsto
  have hl : Tendsto (fun x : E => ‖x-z‖ * Real.log ‖x-z‖) (𝓝 z) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.continuousAt.tendsto.comp ht)
  have ha : Tendsto (fun x : E => C * (‖x-z‖ + |‖x-z‖ * Real.log ‖x-z‖|))
      (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (ht.add hl.abs))
  apply squeeze_zero' (Filter.Eventually.of_forall (fun x => by positivity)) _ ha
  filter_upwards [hb] with x hx
  simp only [zero_apply, sub_zero, hz, Real.norm_eq_abs]
  by_cases he : ‖x-z‖ = 0
  · simp [he]
  have he' : 0 < ‖x-z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  rw [abs_mul, abs_of_nonneg he'.le]
  calc
    _ ≤ ‖x-z‖⁻¹ * (C*(1+|Real.log ‖x-z‖|)*‖x-z‖^2) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by field_simp


/-- On the unit relative disk the original exponential points coincide
only at the actual centre. -/
theorem native_exp_ne_of_relativePlane {q : ArticlePoleCoordinates}
    (hq : 0 < ‖articlePoleRelativePlaneCLM q‖)
    (hq1 : ‖articlePoleRelativePlaneCLM q‖ ≤ 1) :
    Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I) := by
  let w := articlePoleRelativeDisplacement q
  have hw : ‖w‖ = ‖articlePoleRelativePlaneCLM q‖ :=
    (LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr w).symm
  have hn : ‖w‖ ≠ 0 := ne_of_gt (hw.symm ▸ hq)
  have hi : |w.im| < Real.pi :=
    (Complex.abs_im_le_norm w).trans_lt
      (lt_of_le_of_lt (hw.le.trans hq1) (by linarith [Real.pi_gt_three]))
  intro he
  have hh : Complex.exp w = 1 := by
    have he' : w = ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) -
        ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I) := by
      dsimp [w, articlePoleRelativeDisplacement]
      push_cast
      ring
    rw [he', Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
  have him : w.im = 0 := by
    have hh' := congrArg Complex.im hh
    simp only [Complex.exp_im, Complex.one_im] at hh'
    have hs : Real.sin w.im = 0 := (mul_eq_zero.mp hh').resolve_left (Real.exp_ne_zero _)
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hi).1 (abs_lt.mp hi).2).mp hs
  have hre : w.re = 0 := by
    have hh' := congrArg norm hh
    simpa [Complex.norm_exp, Real.exp_eq_one_iff] using hh'
  have hw0 : w = 0 := Complex.ext (by simpa using hre) (by simpa using him)
  exact hn (by rw [hw0, norm_zero])

theorem nativeScaledLogTerm_zero_of_relative {p : ℝ × ℝ} {q : ArticlePoleCoordinates}
    (hq : articlePoleRelativePlaneCLM q = 0) : nativeScaledLogTerm p q = 0 := by
  simp [nativeScaledLogTerm, hq, poleCoshCosFactor_zero]

/-- At any point on the lifted diagonal, the singular summand has
zero value and zero first derivative. -/
theorem nativeScaledLogTerm_hasFDerivAt_centre (p : ℝ × ℝ)
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (z : ArticlePoleCoordinates)
    (hz : articlePoleRelativePlaneCLM z = 0) :
    HasFDerivAt (nativeScaledLogTerm p) (0 : ArticlePoleCoordinates →L[ℝ] ℝ) z := by
  obtain ⟨C,hC,hb⟩ := exists_nativeScaledLogTerm_jet_bound 0 (K := Metric.closedBall z 1)
    (isCompact_closedBall _ _)
  apply hasFDerivAt_iff_tendsto.mpr
  simp only [nativeScaledLogTerm_zero_of_relative hz, zero_apply, sub_zero, Real.norm_eq_abs]
  -- Divide by the native displacement only after keeping the vanishing
  -- relative-plane factor. This avoids requiring injectivity of the map.
  have hu : Tendsto (fun x : ArticlePoleCoordinates => ‖articlePoleRelativePlaneCLM x‖)
      (𝓝 z) (𝓝 0) := by
    simpa [hz] using (articlePoleRelativePlaneCLM.continuous.norm.continuousAt :
      ContinuousAt (fun x => ‖articlePoleRelativePlaneCLM x‖) z).tendsto
  have hl : Tendsto (fun x : ArticlePoleCoordinates =>
      ‖articlePoleRelativePlaneCLM x‖ * Real.log ‖articlePoleRelativePlaneCLM x‖)
      (𝓝 z) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.continuousAt.tendsto.comp hu)
  have hlim : Tendsto (fun x : ArticlePoleCoordinates =>
      (C * ‖articlePoleRelativePlaneCLM‖) *
        (‖articlePoleRelativePlaneCLM x‖ +
          |‖articlePoleRelativePlaneCLM x‖ * Real.log ‖articlePoleRelativePlaneCLM x‖|))
      (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hu.add hl.abs))
  apply squeeze_zero' (Filter.Eventually.of_forall (fun x => by positivity)) _ hlim
  filter_upwards [Metric.closedBall_mem_nhds z (by norm_num : (0:ℝ)<1),
    hu.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with y hy hy1
  by_cases he : articlePoleRelativePlaneCLM y = 0
  · simp [nativeScaledLogTerm_zero_of_relative he]
    positivity
  have he' : 0 < ‖articlePoleRelativePlaneCLM y‖ := norm_pos_iff.mpr he
  have hn' : 0 < ‖y-z‖ := by
    by_contra hh
    have : y = z := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_not_gt hh) (norm_nonneg _)))
    exact he (this ▸ hz)
  have hh := hb p hp y hy he' hy1.le (native_exp_ne_of_relativePlane he' hy1.le)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, div_one] at hh
  simp only [abs_mul, abs_of_nonneg he'.le]
  calc
    _ ≤ ‖y-z‖⁻¹ * (C*(1+|Real.log ‖articlePoleRelativePlaneCLM y‖|)*
        ‖articlePoleRelativePlaneCLM y‖^2) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by
      have hn'' : ‖articlePoleRelativePlaneCLM y‖ / ‖y-z‖ ≤ ‖articlePoleRelativePlaneCLM‖ := by
        exact (div_le_iff₀ hn').mpr (by
          have h := articlePoleRelativePlaneCLM.le_opNorm (y-z)
          rw [map_sub, hz, sub_zero] at h
          exact h)
      have hmul := mul_le_mul_of_nonneg_left hn''
        (by positivity : 0 ≤ C * (1+|Real.log ‖articlePoleRelativePlaneCLM y‖|) *
          ‖articlePoleRelativePlaneCLM y‖)

      calc
        _ = (C*(1+|Real.log ‖articlePoleRelativePlaneCLM y‖|) *
          ‖articlePoleRelativePlaneCLM y‖) *
            (‖articlePoleRelativePlaneCLM y‖ / ‖y-z‖) := by ring
        _ ≤ _ := hmul
        _ = _ := by ring


end SteklovLean.Realization.Finite


