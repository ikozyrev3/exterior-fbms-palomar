module

public import SteklovLean.Realization.Analytic.ArticleDoublingCentreGeometry
public import SteklovLean.Realization.Analytic.DoublingRankOneModel
public import SteklovLean.Realization.Analytic.FilledGreenSingularDecomposition
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingFullCentreAngles

@[expose] public section

/-! The full/full regular-constant candidate extracted from the explicit
filled-sheet Green kernel. The radial zero Fourier mode gives the nonzero
limit; the other modes and physical-radius correction vanish after multiplying
by `d`. Identification with the normalized monopole matrix is separate.
-/

noncomputable section
open Filter Topology

namespace Steklov.Realization.Analytic

/-- The article's full-centre height `T+xᵢ`, with `T=a+10 log(1/d)`. -/
def articleDoublingFullCentreHeight
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (d : ℝ) (i : Fin γ) : ℝ :=
  filledDoublingT d + data.shift d i

/-- Candidate log-pole regular values on full centres, including the physical
conformal-radius correction `−log λ(T+xᵢ)` on the diagonal. The regular part
is extracted from the explicit full filled Green kernel. -/
def articleDoublingFullFullRegularConstant
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (angles : Steklov.Realization.Analytic.Interface.ExactDoublingFullCentreAngles γ)
    (d : ℝ) (i j : Fin γ) : ℝ :=
  filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d)
      (articleDoublingFullCentreHeight data d i)
      (articleDoublingFullCentreHeight data d j)
      (angles.angle d i - angles.angle d j) -
    if i = j then Real.log (filledDoublingScale d
      (articleDoublingFullCentreHeight data d i)) else 0

/-- The exact full-centre displacement estimate implies convergence of each
displacement to zero. -/
theorem tendsto_articleDoublingFullCentreShift_zero
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (i : Fin γ) :
    Tendsto (fun d : ℝ => data.shift d i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hupper : Tendsto (fun d : ℝ => data.C * (d * Real.log (1 / d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_article_d_log_inv_d_zero.const_mul data.C
  have hlower : Tendsto (fun d : ℝ => -(data.C * (d * Real.log (1 / d))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, neg_one_mul] using hupper.const_mul (-1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [data.shift_bound] with d hd
    exact (abs_le.mp (hd i)).1
  · filter_upwards [data.shift_bound] with d hd
    exact (abs_le.mp (hd i)).2

/-- The full-centre heights in the exact article regime diverge. -/
theorem tendsto_articleDoublingFullCentreHeight_atTop
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (i : Fin γ) :
    Tendsto (fun d : ℝ => articleDoublingFullCentreHeight data d i)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hlogInv : Tendsto (fun d : ℝ => Real.log (1 / d))
      (𝓝[>] (0 : ℝ)) atTop := by
    have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact h.congr' (by
      filter_upwards [] with d
      simp [one_div])
  have hlog : Tendsto (fun d : ℝ => 10 * Real.log (1 / d))
      (𝓝[>] (0 : ℝ)) atTop := hlogInv.const_mul_atTop (by norm_num)
  have hshift := tendsto_articleDoublingFullCentreShift_zero data i
  have hbase := hlog.atTop_add hshift
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    have h' : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
      h.filter_mono (show 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from
        nhdsWithin_le_nhds)
    have h := h'
    filter_upwards [h] with d hd
    exact le_of_lt hd
  have hle : (fun d : ℝ => 10 * Real.log (1 / d) + data.shift d i) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => articleDoublingFullCentreHeight data d i) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
    have hA := filledDoublingA_nonneg hdsmall
    unfold articleDoublingFullCentreHeight filledDoublingT
    linarith
  exact tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hle hbase

/-- The rescaled full-centre height tends to zero, despite the unscaled height
diverging logarithmically. -/
theorem tendsto_d_mul_articleDoublingFullCentreHeight_zero
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (i : Fin γ) :
    Tendsto (fun d : ℝ => d * articleDoublingFullCentreHeight data d i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    have h' : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
      h.filter_mono (show 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from
        nhdsWithin_le_nhds)
    filter_upwards [h'] with d hd
    exact le_of_lt hd
  have hAupper : Tendsto (fun d : ℝ => d * Real.log 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.mul_const (Real.log 3)
  have hA : Tendsto (fun d : ℝ => d * filledDoublingA d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAupper
    · filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
      have hdpos : 0 < d := by simpa using hd
      exact mul_nonneg hdpos.le (filledDoublingA_nonneg hdsmall)
    · filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
      have hdpos : 0 < d := by simpa using hd
      exact mul_le_mul_of_nonneg_left
        (filledDoublingA_le_log_three hdpos.le hdsmall) hdpos.le
  have hlog := tendsto_article_d_log_inv_d_zero
  have hlog' : Tendsto (fun d : ℝ => 10 * (d * Real.log (1 / d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hlog.const_mul (10 : ℝ)
  have hshift := tendsto_articleDoublingFullCentreShift_zero data i
  have hshift' : Tendsto (fun d : ℝ => d * data.shift d i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hid.mul hshift
  have hsum := hA.add (hlog'.add hshift')
  have heq : (fun d : ℝ => d * articleDoublingFullCentreHeight data d i) =
      (fun d => d * filledDoublingA d + 10 * (d * Real.log (1 / d)) +
        d * data.shift d i) := by
    funext d
    simp [articleDoublingFullCentreHeight, filledDoublingT]
    ring
  have hsum' : Tendsto (fun d : ℝ => d * filledDoublingA d +
      10 * (d * Real.log (1 / d)) + d * data.shift d i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_assoc, zero_add, add_zero] using hsum
  exact heq ▸ hsum'

/-- The limiting neck parameter is the article's `c_* = sqrt(2)/2`. -/
theorem tendsto_filledDoublingC_zero :
    Tendsto (fun d : ℝ => filledDoublingC d)
      (𝓝[>] (0 : ℝ)) (𝓝 doublingModelCStar) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have harg : Tendsto (fun d : ℝ => (1 - d) / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h := (hconst.sub hid).div_const (2 : ℝ)
    simpa using h
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp harg)
  have hstar : Real.sqrt ((1 : ℝ) / 2) = doublingModelCStar := by
    unfold doublingModelCStar
    rw [show (1 : ℝ) / 2 = 2 / 4 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  convert hsqrt using 1
  · funext d
    rfl
  · exact congrArg 𝓝 hstar.symm

/-- The bounded neck base is negligible on the `d` scale. -/
theorem tendsto_d_mul_filledDoublingA_zero :
    Tendsto (fun d : ℝ => d * filledDoublingA d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    have h' : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
      h.filter_mono (show 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from
        nhdsWithin_le_nhds)
    filter_upwards [h'] with d hd
    exact le_of_lt hd
  have hupper : Tendsto (fun d : ℝ => d * Real.log 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.mul_const (Real.log 3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
    have hdpos : 0 < d := by simpa using hd
    exact mul_nonneg hdpos.le (filledDoublingA_nonneg hdsmall)
  · filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
    have hdpos : 0 < d := by simpa using hd
    exact mul_le_mul_of_nonneg_left
      (filledDoublingA_le_log_three hdpos.le hdsmall) hdpos.le

/-- Each full-centre height eventually lies in the filled-sheet regime above
the Robin base. -/
theorem eventually_articleDoublingFullCentreHeight_ge_A
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (i : Fin γ) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      filledDoublingA d ≤ articleDoublingFullCentreHeight data d i := by
  have hlogInv : Tendsto (fun d : ℝ => Real.log (1 / d))
      (𝓝[>] (0 : ℝ)) atTop := by
    have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact h.congr' (by
      filter_upwards [] with d
      simp [one_div])
  have hlog : Tendsto (fun d : ℝ => 10 * Real.log (1 / d))
      (𝓝[>] (0 : ℝ)) atTop := hlogInv.const_mul_atTop (by norm_num)
  have hshift := tendsto_articleDoublingFullCentreShift_zero data i
  have hsum := hlog.atTop_add hshift
  filter_upwards [hsum.eventually_ge_atTop (0 : ℝ), self_mem_nhdsWithin]
    with d hd hdpos
  have hdp : 0 < d := by simpa using hdpos
  change 0 ≤ 10 * Real.log (1 / d) + data.shift d i at hd
  unfold articleDoublingFullCentreHeight filledDoublingT
  linarith

/-- Hyperbolic tangent tends to one at positive infinity. -/
theorem tendsto_tanh_atTop_one : Tendsto Real.tanh atTop (𝓝 1) := by
  have hdouble : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hexp : Tendsto (fun x : ℝ => Real.exp (2 * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hdouble
  have hden : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    hexp.atTop_add tendsto_const_nhds
  have hfrac : Tendsto (fun x : ℝ => 2 / (Real.exp (2 * x) + 1))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (2 : ℝ)
  have hformula (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hx : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [hx]
    have hsq : Real.exp (2 * x) = Real.exp x ^ 2 := by
      rw [show 2 * x = x + x by ring, Real.exp_add, pow_two]
    rw [hsq]
    field_simp [Real.exp_ne_zero x]
    ring
  have heq : Real.tanh = fun x : ℝ => 1 - 2 / (Real.exp (2 * x) + 1) :=
    funext hformula
  rw [heq]
  simpa using tendsto_const_nhds.sub hfrac

/-- The radial zero Fourier mode on two full centres has the rank-one
coefficient prescribed by the article's positive-genus matrix. -/
theorem tendsto_d_mul_filledZeroGreen_full_centres
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (i j : Fin γ) :
    Tendsto (fun d : ℝ => d * filledZeroGreen (filledDoublingC d) d
      (filledDoublingA d) (articleDoublingFullCentreHeight data d i)
      (articleDoublingFullCentreHeight data d j))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
  let ti : ℝ → ℝ := fun d => articleDoublingFullCentreHeight data d i
  let tj : ℝ → ℝ := fun d => articleDoublingFullCentreHeight data d j
  have hti : Tendsto ti (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_articleDoublingFullCentreHeight_atTop data i
  have htj : Tendsto tj (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_articleDoublingFullCentreHeight_atTop data j
  have hminTop : Tendsto (fun d : ℝ => min (ti d) (tj d))
      (𝓝[>] (0 : ℝ)) atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hti.eventually_ge_atTop B, htj.eventually_ge_atTop B]
      with d hi hj
    exact le_min hi hj
  have hmaxTop : Tendsto (fun d : ℝ => max (ti d) (tj d))
      (𝓝[>] (0 : ℝ)) atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hti.eventually_ge_atTop B] with d hi
    exact hi.trans (le_max_left _ _)
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have htiD : Tendsto (fun d : ℝ => d * ti d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_d_mul_articleDoublingFullCentreHeight_zero data i
  have htjD : Tendsto (fun d : ℝ => d * tj d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_d_mul_articleDoublingFullCentreHeight_zero data j
  have hminD : Tendsto (fun d : ℝ => d * min (ti d) (tj d))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htiD
    · filter_upwards [self_mem_nhdsWithin, hminTop.eventually_ge_atTop (0 : ℝ)]
        with d hd hmin
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      exact mul_nonneg hdp hmin
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      exact mul_le_mul_of_nonneg_left (min_le_left (ti d) (tj d)) hdp
  have hmaxD : Tendsto (fun d : ℝ => d * max (ti d) (tj d))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsum := htiD.add htjD
    have hsum' : Tendsto (fun d : ℝ => d * ti d + d * tj d)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum'
    · filter_upwards [self_mem_nhdsWithin, hmaxTop.eventually_ge_atTop (0 : ℝ)]
        with d hd hmax
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      exact mul_nonneg hdp hmax
    · filter_upwards [self_mem_nhdsWithin, hti.eventually_ge_atTop 0,
        htj.eventually_ge_atTop 0] with d hd hi hj
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      have hbound : max (ti d) (tj d) ≤ ti d + tj d := by
        apply max_le
        · linarith
        · linarith
      simpa only [mul_add] using mul_le_mul_of_nonneg_left hbound hdp
  have htanhMin := tendsto_tanh_atTop_one.comp hminTop
  have htanhMax := tendsto_tanh_atTop_one.comp hmaxTop
  have hsharpEq : (fun d : ℝ => d * Neck.sharpField (min (ti d) (tj d))) =ᶠ[
      𝓝[>] (0 : ℝ)] (fun d =>
        (d * min (ti d) (tj d)) * Real.tanh (min (ti d) (tj d)) - d) := by
    filter_upwards [] with d
    simp only [Neck.sharpField]
    ring
  have hsharp : Tendsto (fun d : ℝ => d * Neck.sharpField (min (ti d) (tj d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hminD.mul htanhMin
    have h' := h.sub hid
    simpa only [zero_mul, sub_self] using (tendsto_congr' hsharpEq).mpr h'
  have hcoeff : Tendsto (fun d : ℝ => 2 * filledDoublingC d +
      d * filledDoublingA d)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
    have hc2 : Tendsto (fun d : ℝ => 2 * filledDoublingC d)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) :=
      tendsto_const_nhds.mul tendsto_filledDoublingC_zero
    simpa only [add_zero] using hc2.add tendsto_d_mul_filledDoublingA_zero
  have hradial : Tendsto (fun d : ℝ =>
      -d * Neck.sharpField (min (ti d) (tj d)) +
        (2 * filledDoublingC d + d * filledDoublingA d) *
          Real.tanh (min (ti d) (tj d)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
    have hsum := hsharp.neg.add (hcoeff.mul htanhMin)
    simpa only [Function.comp_apply, neg_mul, neg_zero, zero_add, mul_one] using hsum
  have hwhole := hradial.mul htanhMax
  have heq : (fun d : ℝ => d * filledZeroGreen (filledDoublingC d) d
      (filledDoublingA d) (ti d) (tj d)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => (-d * Neck.sharpField (min (ti d) (tj d)) +
        (2 * filledDoublingC d + d * filledDoublingA d) *
          Real.tanh (min (ti d) (tj d))) * Real.tanh (max (ti d) (tj d))) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hdp : d ≠ 0 := ne_of_gt (by simpa using hd)
    simp only [filledZeroGreen, filledRadialField_basis, Neck.zeroField]
    field_simp [hdp]
  exact (tendsto_congr' heq).mpr (by
    simpa only [Function.comp_apply, mul_one] using hwhole)

/-- Away from the direct logarithmic singularity, every nonzero mode and the
reflected correction are uniformly bounded once the reflected height is at
least one. -/
theorem abs_filledGreenLogRegularPart_sub_zeroGreen_le_of_reflected_height
    {c d a t s : ℝ} (hc : 1/2 ≤ c) (hc1 : c ≤ 1) (hd : d ≤ 1/2)
    (ha : 0 ≤ a) (hw : Neck.zeroField a = c)
    (ht : a ≤ t) (hs : a ≤ s) (hD : 1 ≤ t + s - 2 * a)
    (θ : AddCircle (2 * Real.pi)) :
    |filledGreenLogRegularPartOnCircle c d a t s θ -
      filledZeroGreen c d a t s| ≤
      14 + 2 * (∑' n : ℕ, 14 / ((n + 2 : ℕ) : ℝ) ^ 2) +
        Real.log 2 + 2 := by
  obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk_surjective θ
  rw [← hψ, filledGreenLogRegularPartOnCircle_coe]
  let X := 2 * filledFirstGreen c a t s * Real.cos ψ
  let Y := 2 * filledGreenAngularRemainder c d a t s (ψ : AddCircle (2 * Real.pi))
  let Z := Real.log ‖1 - Complex.exp (⟨-(t + s - 2 * a), ψ⟩ : ℂ)‖
  let W := (Real.exp (-|t - s|) + Real.exp (-(t + s - 2 * a))) * Real.cos ψ
  have hX : |X| ≤ 14 := by
    dsimp [X]
    have hg := abs_filledFirstGreen_bound hc ha hw ht hs
    have he : Real.exp (-|t - s|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (t - s)))
    have hcos := Real.abs_cos_le_one ψ
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hg' : |filledFirstGreen c a t s| ≤ 7 := by nlinarith
    have hprod := mul_le_mul hg' hcos (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7)
    nlinarith
  have hM : 0 ≤ ∑' n : ℕ, 14 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    apply tsum_nonneg
    intro n
    positivity
  have hY : |Y| ≤ 2 * (∑' n : ℕ, 14 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    dsimp [Y]
    have hr := abs_filledGreenAngularRemainder_le hc hc1 hd ht hs
      (ψ : AddCircle (2 * Real.pi))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)
  have hZ : |Z| ≤ Real.log 2 := by
    dsimp [Z]
    exact abs_log_argument_far_le_log_two hD
  have hW : |W| ≤ 2 := by
    dsimp [W]
    have hcos := Real.abs_cos_le_one ψ
    have h1 : Real.exp (-|t - s|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (t - s)))
    have h2 : Real.exp (-(t + s - 2 * a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith : -(t + s - 2 * a) ≤ 0)
    have hsum0 : 0 ≤ Real.exp (-|t - s|) + Real.exp (-(t + s - 2 * a)) :=
      add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hprod := mul_le_mul (show Real.exp (-|t - s|) +
        Real.exp (-(t + s - 2 * a)) ≤ 2 by linarith) hcos
      (abs_nonneg (Real.cos ψ)) (by norm_num : (0 : ℝ) ≤ 2)
    rw [abs_mul]
    rw [abs_of_nonneg hsum0]
    nlinarith
  have htriangle : |X + Y + Z + W| ≤ |X| + |Y| + |Z| + |W| := by
    have h₁ := abs_add_le (X + Y + Z) W
    have h₂ := abs_add_le (X + Y) Z
    have h₃ := abs_add_le X Y
    nlinarith
  have hdecomp : filledGreenLogRegularPart c d a t s ψ -
      filledZeroGreen c d a t s = X + Y + Z + W := by
    simp only [filledGreenLogRegularPart]
    dsimp [X, Y, Z, W]
    ring
  rw [hdecomp]
  exact htriangle.trans (by linarith)

/-- The reflected radial separation between any two full centres diverges.
-/
theorem tendsto_articleDoublingFullCentreReflectedHeight_atTop
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (i j : Fin γ) :
    Tendsto (fun d : ℝ =>
      articleDoublingFullCentreHeight data d i +
        articleDoublingFullCentreHeight data d j - 2 * filledDoublingA d)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hlogInv : Tendsto (fun d : ℝ => Real.log (1 / d))
      (𝓝[>] (0 : ℝ)) atTop := by
    have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact h.congr' (by
      filter_upwards [] with d
      simp [one_div])
  have hlog : Tendsto (fun d : ℝ => 20 * Real.log (1 / d))
      (𝓝[>] (0 : ℝ)) atTop := hlogInv.const_mul_atTop (by norm_num)
  have hshift := (tendsto_articleDoublingFullCentreShift_zero data i).add
    (tendsto_articleDoublingFullCentreShift_zero data j)
  have hsum := hlog.atTop_add hshift
  have heq : (fun d : ℝ =>
      articleDoublingFullCentreHeight data d i +
        articleDoublingFullCentreHeight data d j - 2 * filledDoublingA d) =
      (fun d => 20 * Real.log (1 / d) +
        (data.shift d i + data.shift d j)) := by
    funext d
    simp [articleDoublingFullCentreHeight, filledDoublingT]
    ring
  exact heq ▸ hsum

/-- The physical conformal-radius correction is negligible after multiplying
by `d` at every full centre. -/
theorem tendsto_d_mul_log_filledDoublingScale_fullCentre
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (i : Fin γ) :
    Tendsto (fun d : ℝ => d * Real.log (filledDoublingScale d
      (articleDoublingFullCentreHeight data d i)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let t : ℝ → ℝ := fun d => articleDoublingFullCentreHeight data d i
  have htTop : Tendsto t (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_articleDoublingFullCentreHeight_atTop data i
  have htd : Tendsto (fun d : ℝ => d * t d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_d_mul_articleDoublingFullCentreHeight_zero data i
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    have h' : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
      h.filter_mono (show 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from
        nhdsWithin_le_nhds)
    filter_upwards [h'] with d hd
    exact le_of_lt hd
  have hlogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let M : ℝ := Real.log 2
  have hupper : Tendsto (fun d : ℝ => d * (t d + M))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hconst : Tendsto (fun d : ℝ => d * M)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using hid.mul_const M
    have h := htd.add hconst
    have heq : (fun d : ℝ => d * (t d + M)) =
        (fun d => d * t d + d * M) := by
      funext d
      ring
    have heq' : (fun d : ℝ => d * (t d + M)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun d => d * t d + d * M) := Filter.Eventually.of_forall (fun d => congrFun heq d)
    simpa only [zero_add, add_zero] using (tendsto_congr' heq').mpr h
  have hbound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      |Real.log (filledDoublingScale d (t d))| ≤ t d + M := by
    filter_upwards [eventually_articleDoublingFullCentreHeight_ge_A data i,
      htTop.eventually_ge_atTop (0 : ℝ), hsmall, self_mem_nhdsWithin]
      with d hbase ht0 hd hdpos
    have hdpos' : 0 < d := by simpa using hdpos
    have hscaleLo : filledDoublingC d ≤ filledDoublingScale d (t d) :=
      filledDoublingScale_lower hdpos'.le hd hbase
    have hscaleHi : filledDoublingScale d (t d) ≤ Real.exp (t d) :=
      filledDoublingScale_le_exp hdpos'.le hd hbase
    have hscalePos : 0 < filledDoublingScale d (t d) :=
      lt_of_lt_of_le (filledDoublingC_pos hd) hscaleLo
    have hcHalf : (1 / 2 : ℝ) ≤ filledDoublingC d := filledDoublingC_lower hd
    have hlogLo : Real.log (1 / 2) ≤ Real.log (filledDoublingScale d (t d)) :=
      Real.log_le_log (by norm_num) (hcHalf.trans hscaleLo)
    have hlogHalf : Real.log (1 / 2) = -Real.log 2 := by
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have hlogHi : Real.log (filledDoublingScale d (t d)) ≤ t d := by
      calc
        Real.log (filledDoublingScale d (t d)) ≤ Real.log (Real.exp (t d)) :=
          Real.log_le_log hscalePos hscaleHi
        _ = t d := Real.log_exp _
    rw [abs_le]
    constructor <;> dsimp [M] <;> linarith [hlogLo, hlogHalf, hlogHi, hlogTwo]
  have habs : Tendsto (fun d : ℝ => d * |Real.log (filledDoublingScale d (t d))|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact mul_nonneg (le_of_lt (by simpa using hd)) (abs_nonneg _)
    · filter_upwards [self_mem_nhdsWithin, hbound] with d hd hbd
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      exact mul_le_mul_of_nonneg_left hbd hdp
  have hsigned : Tendsto (fun d : ℝ => d *
      Real.log (filledDoublingScale d (t d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlow : Tendsto (fun d : ℝ => -(d *
        |Real.log (filledDoublingScale d (t d))|))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero, neg_one_mul, mul_zero] using habs.const_mul (-1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow habs
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      have h := mul_le_mul_of_nonneg_left
        (neg_abs_le (Real.log (filledDoublingScale d (t d)))) hdp
      simpa only [mul_neg] using h
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hdp
  simpa only [t] using hsigned

/-- The candidate full/full regular-constant entries extracted from the
explicit filled Green kernel converge to `2 c_*`, including the physical
diagonal correction. The identification with the article's normalized
monopole matrix remains a separate step.
-/
theorem articleDoublingFullFullRegularConstant_tendsto
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets (Fin γ))
    (angles : Steklov.Realization.Analytic.Interface.ExactDoublingFullCentreAngles γ)
    (i j : Fin γ) :
    Tendsto (fun d : ℝ => d * articleDoublingFullFullRegularConstant data angles d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
  let ti : ℝ → ℝ := fun d => articleDoublingFullCentreHeight data d i
  let tj : ℝ → ℝ := fun d => articleDoublingFullCentreHeight data d j
  let θ : ℝ → AddCircle (2 * Real.pi) :=
    fun d => angles.angle d i - angles.angle d j
  have hzero : Tendsto (fun d : ℝ => d * filledZeroGreen (filledDoublingC d) d
      (filledDoublingA d) (ti d) (tj d))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
    simpa only [ti, tj] using tendsto_d_mul_filledZeroGreen_full_centres data i j
  let C : ℝ := 14 + 2 * (∑' n : ℕ, 14 / ((n + 2 : ℕ) : ℝ) ^ 2) +
    Real.log 2 + 2
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    have hM : 0 ≤ ∑' n : ℕ, 14 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      apply tsum_nonneg
      intro n
      positivity
    positivity
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    have h' : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
      h.filter_mono (show 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from
        nhdsWithin_le_nhds)
    filter_upwards [h'] with d hd
    exact le_of_lt hd
  have hDtop := tendsto_articleDoublingFullCentreReflectedHeight_atTop data i j
  have hDbound := hDtop.eventually_ge_atTop (1 : ℝ)
  have hremBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      |filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d)
        (ti d) (tj d) (θ d) - filledZeroGreen (filledDoublingC d) d
          (filledDoublingA d) (ti d) (tj d)| ≤ C := by
    filter_upwards [eventually_articleDoublingFullCentreHeight_ge_A data i,
      eventually_articleDoublingFullCentreHeight_ge_A data j,
      hDbound, hsmall, self_mem_nhdsWithin]
      with d htiA htjA hD hdc hd
    have hdpos : 0 < d := by simpa using hd
    have hcLo : (1 / 2 : ℝ) ≤ filledDoublingC d := filledDoublingC_lower hdc
    have hcHi : filledDoublingC d ≤ 1 :=
      (filledDoublingC_upper hdpos.le).trans (by norm_num)
    have ha : 0 ≤ filledDoublingA d := filledDoublingA_nonneg hdc
    have hw : Neck.zeroField (filledDoublingA d) = filledDoublingC d :=
      zeroField_filledDoublingA hdpos.le hdc
    simpa only [C] using
      abs_filledGreenLogRegularPart_sub_zeroGreen_le_of_reflected_height
        hcLo hcHi hdc ha hw htiA htjA (by linarith) (θ d)
  have hrem : Tendsto (fun d : ℝ => d *
      (filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d)
        (ti d) (tj d) (θ d) - filledZeroGreen (filledDoublingC d) d
          (filledDoublingA d) (ti d) (tj d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have hupper : Tendsto (fun d : ℝ => d * C)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using hid.mul_const C
    have hlower : Tendsto (fun d : ℝ => -(d * C))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero, zero_mul, neg_zero, neg_one_mul] using hupper.const_mul (-1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [self_mem_nhdsWithin, hremBound] with d hd hbd
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      have habs := abs_le.mp hbd
      have h := mul_le_mul_of_nonneg_left habs.1 hdp
      simpa only [mul_neg] using h
    · filter_upwards [self_mem_nhdsWithin, hremBound] with d hd hbd
      have hdp : 0 ≤ d := le_of_lt (by simpa using hd)
      exact mul_le_mul_of_nonneg_left (abs_le.mp hbd).2 hdp
  have hregularPart : Tendsto (fun d : ℝ => d *
      filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d)
        (ti d) (tj d) (θ d))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
    have hsum := hzero.add hrem
    have heq : (fun d : ℝ => d *
        filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d)
          (ti d) (tj d) (θ d)) =
      (fun d => d * filledZeroGreen (filledDoublingC d) d (filledDoublingA d)
          (ti d) (tj d) + d * (filledGreenLogRegularPartOnCircle
            (filledDoublingC d) d (filledDoublingA d) (ti d) (tj d) (θ d) -
              filledZeroGreen (filledDoublingC d) d (filledDoublingA d) (ti d) (tj d))) := by
      funext d
      ring
    have heq' : (fun d : ℝ => d *
        filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d)
          (ti d) (tj d) (θ d)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => d * filledZeroGreen (filledDoublingC d) d (filledDoublingA d)
          (ti d) (tj d) + d * (filledGreenLogRegularPartOnCircle
            (filledDoublingC d) d (filledDoublingA d) (ti d) (tj d) (θ d) -
              filledZeroGreen (filledDoublingC d) d (filledDoublingA d) (ti d) (tj d))) :=
      Filter.Eventually.of_forall (fun d => congrFun heq d)
    simpa only [zero_add, add_zero] using (tendsto_congr' heq').mpr hsum
  have hdiag : Tendsto (fun d : ℝ => d *
      (if i = j then Real.log (filledDoublingScale d (ti d)) else 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    by_cases hij : i = j
    · simpa [hij, ti] using tendsto_d_mul_log_filledDoublingScale_fullCentre data i
    · simp [hij]
  have hsum := hregularPart.sub hdiag
  have heq : (fun d : ℝ => d * articleDoublingFullFullRegularConstant data angles d i j) =
      (fun d => d * filledGreenLogRegularPartOnCircle
          (filledDoublingC d) d (filledDoublingA d) (ti d) (tj d) (θ d) -
        d * (if i = j then Real.log (filledDoublingScale d (ti d)) else 0)) := by
    funext d
    simp only [articleDoublingFullFullRegularConstant, θ, ti, tj]
    ring
  exact heq ▸ (by simpa only [sub_zero] using hsum)

end Steklov.Realization.Analytic
