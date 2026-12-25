module

public import SteklovLean.Realization.Finite.GreenZeroPoleFirstJet
public import SteklovLean.Realization.Finite.SelfForceFarHeight

@[expose] public section

/-! Second radial jet of the actual regularized zero Green mode away from
its original pole. -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- On the original left branch, the derivative of the compensated zero
mode is locally the constant one half, so its second derivative vanishes. -/
theorem greenZeroRegularizedMeanDerivative_deriv_of_lt
    {c s t : ℝ} (ht : t < s) :
    deriv (greenZeroRegularizedMeanDerivative c s) t = 0 := by
  have he : greenZeroRegularizedMeanDerivative c s =ᶠ[𝓝 t]
      (fun _ : ℝ => (1 / 2 : ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    change x < s at hx
    simp [greenZeroRegularizedMeanDerivative, hx.le]
  have h := (hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq he
  simpa using h.deriv

/-- On the original right branch, differentiating the actual first-jet
formula and using the two radial Jacobi equations gives an exact second-jet
formula. The Wronskian denominator cancels by the radial difference
identity, leaving a bound independent of the doubling parameter. -/
theorem greenZeroRegularizedMeanDerivative_deriv_of_lt_right
    {c s t : ℝ} (hd : criticality c ≠ 0) (hst : s < t) :
    deriv (greenZeroRegularizedMeanDerivative c s) t =
      -2 * (1 - radialW t ^ 2) *
        (radialW t - radialW s + (t - s) * radialW s * radialW t) := by
  let g : ℝ → ℝ := fun x =>
    upsilon c s * deriv radialW x / criticality c -
      radialW s * deriv (upsilon c) x / criticality c - 1 / 2
  have he : greenZeroRegularizedMeanDerivative c s =ᶠ[𝓝 t] g := by
    filter_upwards [Ioi_mem_nhds hst] with x hx
    change s < x at hx
    simp [greenZeroRegularizedMeanDerivative, g, hx.not_ge]
  have hW' : ContDiff ℝ ∞ (deriv radialW) :=
    (contDiff_infty_iff_deriv.mp radialW_contDiff).2
  have hU' : ContDiff ℝ ∞ (deriv (upsilon c)) :=
    (contDiff_infty_iff_deriv.mp (upsilon_contDiff c)).2
  have hW2 : HasDerivAt (deriv radialW) (deriv (deriv radialW) t) t :=
    ((contDiff_infty_iff_deriv.mp hW').1 t).hasDerivAt
  have hU2 : HasDerivAt (deriv (upsilon c)) (deriv (deriv (upsilon c)) t) t :=
    ((contDiff_infty_iff_deriv.mp hU').1 t).hasDerivAt
  have hg := ((((hW2.const_mul (upsilon c s)).div_const (criticality c)).sub
      ((hU2.const_mul (radialW s)).div_const (criticality c))).sub
      (hasDerivAt_const t (1 / 2 : ℝ)))
  have hactual' := hg.congr_of_eventuallyEq he
  have hactual : HasDerivAt (greenZeroRegularizedMeanDerivative c s)
      (upsilon c s * deriv (deriv radialW) t / criticality c -
        radialW s * deriv (deriv (upsilon c)) t / criticality c) t := by
    simpa using hactual'
  have hW_eq := radialW_equation t
  have hU_eq := upsilon_equation c t
  have hW'' : deriv (deriv radialW) t =
      -(2 / Real.cosh t ^ 2) * radialW t := by
    dsimp [radialJacobi] at hW_eq
    linarith
  have hU'' : deriv (deriv (upsilon c)) t =
      -(2 / Real.cosh t ^ 2) * upsilon c t := by
    dsimp [radialJacobi] at hU_eq
    linarith
  have hformula :
      upsilon c s * deriv (deriv radialW) t / criticality c -
        radialW s * deriv (deriv (upsilon c)) t / criticality c =
      -2 * (1 - radialW t ^ 2) *
        (radialW t - radialW s + (t - s) * radialW s * radialW t) := by
    rw [hW'', hU'']
    rw [show 2 / Real.cosh t ^ 2 = 2 * (1 - radialW t ^ 2) by
      rw [radialW_potential]; ring]
    rw [← sub_div]
    have hfactor :
        upsilon c s * (-(2 * (1 - radialW t ^ 2)) * radialW t) -
          radialW s * (-(2 * (1 - radialW t ^ 2)) * upsilon c t) =
        -(2 * (1 - radialW t ^ 2)) *
          (upsilon c s * radialW t - radialW s * upsilon c t) := by ring
    rw [hfactor, radial_difference_identity c s t]
    field_simp [hd]
  rw [hactual.deriv]
  exact hformula

/-- The actual first-derivative profile of the regularized zero mode is
differentiable at its source.  The left branch is constant, while the exact
right-branch second-jet formula vanishes at the source; the two one-sided
slopes therefore give the same second derivative, zero. -/
theorem greenZeroRegularizedMeanDerivative_hasDerivAt_pole
    {c s : ℝ} (hd : criticality c ≠ 0) :
    HasDerivAt (greenZeroRegularizedMeanDerivative c s) 0 s := by
  let g : ℝ → ℝ := fun t =>
    upsilon c s * deriv radialW t / criticality c -
      radialW s * deriv (upsilon c) t / criticality c - 1 / 2
  have hwronskian :
      upsilon c s * deriv radialW s / criticality c -
        radialW s * deriv (upsilon c) s / criticality c = 1 := by
    rw [← sub_div, mul_comm (radialW s) (deriv (upsilon c) s),
      radial_wronskian_w, div_self hd]
  have hgs : g s = 1 / 2 := by
    dsimp [g]
    linarith [hwronskian]
  have hW' : ContDiff ℝ ∞ (deriv radialW) :=
    (contDiff_infty_iff_deriv.mp radialW_contDiff).2
  have hU' : ContDiff ℝ ∞ (deriv (upsilon c)) :=
    (contDiff_infty_iff_deriv.mp (upsilon_contDiff c)).2
  have hW2 : HasDerivAt (deriv radialW)
      (deriv (deriv radialW) s) s :=
    ((contDiff_infty_iff_deriv.mp hW').1 s).hasDerivAt
  have hU2 : HasDerivAt (deriv (upsilon c))
      (deriv (deriv (upsilon c)) s) s :=
    ((contDiff_infty_iff_deriv.mp hU').1 s).hasDerivAt
  have hg0 := (((hW2.const_mul (upsilon c s)).div_const (criticality c)).sub
    ((hU2.const_mul (radialW s)).div_const (criticality c))).sub
      (hasDerivAt_const s (1 / 2 : ℝ))
  have hW_eq := radialW_equation s
  have hU_eq := upsilon_equation c s
  have hW'' : deriv (deriv radialW) s =
      -(2 / Real.cosh s ^ 2) * radialW s := by
    dsimp [radialJacobi] at hW_eq
    linarith
  have hU'' : deriv (deriv (upsilon c)) s =
      -(2 / Real.cosh s ^ 2) * upsilon c s := by
    dsimp [radialJacobi] at hU_eq
    linarith
  have hfun : g =
      (fun x => upsilon c s * deriv radialW x / criticality c -
        radialW s * deriv (upsilon c) x / criticality c) -
        fun _ : ℝ => (1 / 2 : ℝ) := by
    funext x
    rfl
  have hg0' : HasDerivAt g
      (upsilon c s * deriv (deriv radialW) s / criticality c -
        radialW s * deriv (deriv (upsilon c)) s / criticality c - 0) s := by
    rw [hfun]
    exact hg0
  have hgcoef :
      upsilon c s * deriv (deriv radialW) s / criticality c -
        radialW s * deriv (deriv (upsilon c)) s / criticality c - 0 = 0 := by
    rw [hW'', hU'']
    ring
  have hg : HasDerivAt g 0 s := by
    rw [hgcoef] at hg0'
    exact hg0'
  have hleft : Tendsto (slope (greenZeroRegularizedMeanDerivative c s) s)
      (𝓝[<] s) (𝓝 0) := by
    have heq : slope (greenZeroRegularizedMeanDerivative c s) s =ᶠ[𝓝[<] s]
        fun _ : ℝ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htt : t < s := ht
      simp [slope_def_field, greenZeroRegularizedMeanDerivative,
        le_of_lt htt]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
      (𝓝[<] s) (𝓝 0)).congr' heq.symm
  have hrightEq :
      slope (greenZeroRegularizedMeanDerivative c s) s =ᶠ[𝓝[>] s]
        slope g s := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htt : s < t := ht
    have htval : greenZeroRegularizedMeanDerivative c s t = g t := by
      simp [greenZeroRegularizedMeanDerivative, g, not_le_of_gt htt]
    have hsval : greenZeroRegularizedMeanDerivative c s s = 1 / 2 := by
      simp [greenZeroRegularizedMeanDerivative]
    simp only [slope_def_field]
    rw [htval, hsval, hgs]
  have hright : Tendsto (slope (greenZeroRegularizedMeanDerivative c s) s)
      (𝓝[>] s) (𝓝 0) :=
    (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)).congr' hrightEq.symm
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  exact ⟨hleft, hright⟩

def greenZeroRegularizedMeanDerivativeLocalBranch (c s t : ℝ) : ℝ → ℝ :=
  if t < s then fun _ => (1 / 2 : ℝ) else fun u =>
    upsilon c s * deriv radialW u / criticality c -
      radialW s * deriv (upsilon c) u / criticality c - 1 / 2

theorem greenZeroRegularizedMeanDerivativeLocalBranch_contDiff
    (c s t : ℝ) :
    ContDiff ℝ ∞ (greenZeroRegularizedMeanDerivativeLocalBranch c s t) := by
  by_cases h : t < s
  · simp [greenZeroRegularizedMeanDerivativeLocalBranch, h]
    fun_prop
  · simp [greenZeroRegularizedMeanDerivativeLocalBranch, h]
    fun_prop

theorem greenZeroRegularizedMeanDerivative_eventuallyEq_localBranch
    {c s t : ℝ} (hts : t ≠ s) :
    greenZeroRegularizedMeanDerivative c s =ᶠ[𝓝 t]
      greenZeroRegularizedMeanDerivativeLocalBranch c s t := by
  rcases lt_or_gt_of_ne hts with hleft | hright
  · filter_upwards [Iio_mem_nhds hleft] with u hu
    change u < s at hu
    simp [greenZeroRegularizedMeanDerivative,
      greenZeroRegularizedMeanDerivativeLocalBranch, hleft, hu.le]
  · filter_upwards [Ioi_mem_nhds hright] with u hu
    change s < u at hu
    simp [greenZeroRegularizedMeanDerivative,
      greenZeroRegularizedMeanDerivativeLocalBranch,
      not_lt_of_gt hright, not_le_of_gt hu]

/-- Away from its source, the actual first derivative of the regularized
zero mode is locally one of its smooth branch formulas. -/
theorem greenZeroRegularizedMeanDerivative_contDiffAt_top_of_ne
    {c s t : ℝ} (_hd : criticality c ≠ 0) (hts : t ≠ s) :
    ContDiffAt ℝ ∞ (greenZeroRegularizedMeanDerivative c s) t := by
  have hlocal : ContDiffAt ℝ ∞
      (greenZeroRegularizedMeanDerivativeLocalBranch c s t) t :=
    (greenZeroRegularizedMeanDerivativeLocalBranch_contDiff c s t).contDiffAt
  exact hlocal.congr_of_eventuallyEq
    (greenZeroRegularizedMeanDerivative_eventuallyEq_localBranch hts)

def greenZeroRegularizedMeanSecondDerivativeProfile (s t : ℝ) : ℝ :=
  if t ≤ s then 0 else
    -2 * (1 - radialW t ^ 2) *
      (radialW t - radialW s + (t - s) * radialW s * radialW t)

theorem greenZeroRegularizedMeanSecondDerivativeProfile_continuous
    (s : ℝ) :
    Continuous (greenZeroRegularizedMeanSecondDerivativeProfile s) := by
  have hright : Continuous (fun t : ℝ =>
      -2 * (1 - radialW t ^ 2) *
        (radialW t - radialW s + (t - s) * radialW s * radialW t)) := by
    fun_prop
  unfold greenZeroRegularizedMeanSecondDerivativeProfile
  apply continuous_if_le continuous_id continuous_const continuous_const.continuousOn
    hright.continuousOn
  intro t ht
  change t = s at ht
  subst t
  simp

theorem greenZeroRegularizedMeanDerivative_deriv_eq_secondProfile
    {c s t : ℝ} (hd : criticality c ≠ 0) :
    deriv (greenZeroRegularizedMeanDerivative c s) t =
      greenZeroRegularizedMeanSecondDerivativeProfile s t := by
  by_cases hleft : t < s
  · rw [greenZeroRegularizedMeanDerivative_deriv_of_lt hleft]
    simp [greenZeroRegularizedMeanSecondDerivativeProfile, hleft.le]
  · by_cases hright : s < t
    · rw [greenZeroRegularizedMeanDerivative_deriv_of_lt_right hd hright]
      simp [greenZeroRegularizedMeanSecondDerivativeProfile,
        not_le_of_gt hright]
    · have hts : t = s := le_antisymm (not_lt.mp hright) (not_lt.mp hleft)
      subst t
      rw [(greenZeroRegularizedMeanDerivative_hasDerivAt_pole hd).deriv]
      simp [greenZeroRegularizedMeanSecondDerivativeProfile]

/-- The derivative profile is C¹ through the source: its derivative is the
continuous piecewise second-jet profile, and differentiability at the source
is supplied by the matching one-sided slopes. -/
theorem greenZeroRegularizedMeanDerivative_contDiff_one
    {c s : ℝ} (hd : criticality c ≠ 0) :
    ContDiff ℝ 1 (greenZeroRegularizedMeanDerivative c s) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨?_, ?_⟩
  · intro t
    by_cases hts : t = s
    · subst t
      exact (greenZeroRegularizedMeanDerivative_hasDerivAt_pole hd).differentiableAt
    · exact ContDiffAt.differentiableAt
        (greenZeroRegularizedMeanDerivative_contDiffAt_top_of_ne hd hts)
        (by norm_num)
  · have hderiv : deriv (greenZeroRegularizedMeanDerivative c s) =
        greenZeroRegularizedMeanSecondDerivativeProfile s := by
      funext t
      exact greenZeroRegularizedMeanDerivative_deriv_eq_secondProfile hd
    rw [hderiv]
    exact greenZeroRegularizedMeanSecondDerivativeProfile_continuous s

/-- The actual compensated zero mode is C² on the full radial line,
including its original source. -/
theorem greenZeroRegularizedMean_contDiff_two
    {c s : ℝ} (hd : criticality c ≠ 0) :
    ContDiff ℝ 2 (greenZeroRegularizedMean c s) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  have hfirst : deriv (greenZeroRegularizedMean c s) =
      greenZeroRegularizedMeanDerivative c s := by
    funext t
    exact (greenZeroRegularizedMean_hasDerivAt hd s t).deriv
  refine ⟨fun t => (greenZeroRegularizedMean_hasDerivAt hd s t).differentiableAt,
    ?_, ?_⟩
  · intro h
    norm_num at h
  · rw [hfirst]
    exact greenZeroRegularizedMeanDerivative_contDiff_one hd


/-- The true second radial derivative of the regularized zero Green mode
is uniformly bounded away from its source on the physical half-line. The
left branch contributes zero; on the right, the factor `sech²(t)` controls
the linearly growing source separation. -/
theorem greenZeroRegularizedMean_secondJet_abs_le_nonneg_of_ne
    {c s t : ℝ} (hd : criticality c ≠ 0) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hts : t ≠ s) :
    |deriv (deriv (greenZeroRegularizedMean c s)) t| ≤ 12 := by
  have hfirst : deriv (greenZeroRegularizedMean c s) =
      greenZeroRegularizedMeanDerivative c s := by
    funext x
    exact (greenZeroRegularizedMean_hasDerivAt hd s x).deriv
  rw [hfirst]
  rcases lt_or_gt_of_ne hts with hleft | hright
  · rw [greenZeroRegularizedMeanDerivative_deriv_of_lt hleft]
    norm_num
  · rw [greenZeroRegularizedMeanDerivative_deriv_of_lt_right hd hright]
    have hWs := radialW_abs_le_one s
    have hWt := radialW_abs_le_one t
    have hWs' := abs_le.mp hWs
    have hWt' := abs_le.mp hWt
    have hq : 0 ≤ 1 - radialW t ^ 2 ∧ 1 - radialW t ^ 2 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (radialW t), hWt']
    have hgap0 : 0 ≤ t - s := by linarith
    have hgap_le : t - s ≤ t := by linarith
    have hqeq : 1 - radialW t ^ 2 = radialSech t ^ 2 := by
      rw [radialW_potential]
      dsimp [radialSech]
      ring
    have htexp : t * Real.exp (-2 * t) ≤ 1 := by
      have hlin := Real.add_one_le_exp t
      have hte : t ≤ Real.exp t := by linarith
      have hmul := mul_le_mul_of_nonneg_right hte (Real.exp_nonneg (-2 * t))
      have hiden : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have htail : Real.exp (-t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      calc
        t * Real.exp (-2 * t) ≤ Real.exp t * Real.exp (-2 * t) := hmul
        _ = Real.exp (-t) := hiden
        _ ≤ 1 := htail
    have hdecay : t * (1 - radialW t ^ 2) ≤ 4 := by
      rw [hqeq]
      calc
        t * radialSech t ^ 2 ≤ t * (4 * Real.exp (-2 * t)) :=
          mul_le_mul_of_nonneg_left (radialSech_sq_exp_bound t) ht
        _ = 4 * (t * Real.exp (-2 * t)) := by ring
        _ ≤ 4 := by nlinarith [htexp]
    have hgapdecay : (t - s) * (1 - radialW t ^ 2) ≤ 4 :=
      (mul_le_mul_of_nonneg_right hgap_le hq.1).trans hdecay
    have hdiff : |radialW t - radialW s| ≤ 2 := by
      calc
        |radialW t - radialW s| ≤ |radialW t| + |radialW s| := abs_sub _ _
        _ ≤ 2 := by linarith
    have hprodW : |radialW s| * |radialW t| ≤ 1 :=
      mul_le_one₀ hWs (abs_nonneg _) hWt
    have hgapW : |(t - s) * radialW s * radialW t| ≤ t - s := by
      rw [abs_mul, abs_mul, abs_of_nonneg hgap0]
      calc
        (t - s) * |radialW s| * |radialW t| =
            (t - s) * (|radialW s| * |radialW t|) := by ring
        _ ≤ (t - s) * 1 := mul_le_mul_of_nonneg_left hprodW hgap0
        _ = t - s := by ring
    have hinner :
        |radialW t - radialW s + (t - s) * radialW s * radialW t| ≤ 2 + (t - s) := by
      calc
        _ ≤ |radialW t - radialW s| + |(t - s) * radialW s * radialW t| :=
          abs_add_le _ _
        _ ≤ 2 + (t - s) := add_le_add hdiff hgapW
    have hqinner :
        (1 - radialW t ^ 2) *
          |radialW t - radialW s + (t - s) * radialW s * radialW t| ≤ 6 := by
      calc
        _ ≤ (1 - radialW t ^ 2) * (2 + (t - s)) :=
          mul_le_mul_of_nonneg_left hinner hq.1
        _ = 2 * (1 - radialW t ^ 2) +
            (t - s) * (1 - radialW t ^ 2) := by ring
        _ ≤ 2 + 4 := by nlinarith [hq.2, hgapdecay]
        _ = 6 := by norm_num
    have habs :
        abs (-2 * (1 - radialW t ^ 2) *
          (radialW t - radialW s + (t - s) * radialW s * radialW t)) =
        2 * (1 - radialW t ^ 2) *
          abs (radialW t - radialW s + (t - s) * radialW s * radialW t) := by
      calc
        _ = abs (-2) * abs (1 - radialW t ^ 2) *
            abs (radialW t - radialW s + (t - s) * radialW s * radialW t) := by
          rw [abs_mul, abs_mul]
        _ = 2 * (1 - radialW t ^ 2) *
            abs (radialW t - radialW s + (t - s) * radialW s * radialW t) := by
          simp [abs_of_nonneg hq.1]
    rw [habs]
    calc
      2 * (1 - radialW t ^ 2) *
          |radialW t - radialW s + (t - s) * radialW s * radialW t| ≤ 2 * 6 :=
        by nlinarith [hqinner]
      _ = 12 := by norm_num

/-- The regularized zero-mode second radial derivative has the same uniform
bound at every physical point, including its original source. At the source
the second derivative exists and is exactly zero by the matching one-sided
first-jet slopes. -/
theorem greenZeroRegularizedMean_secondJet_abs_le_nonneg
    {c s t : ℝ} (hd : criticality c ≠ 0) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |deriv (deriv (greenZeroRegularizedMean c s)) t| ≤ 12 := by
  by_cases hts : t = s
  · subst t
    have hfirst : deriv (greenZeroRegularizedMean c s) =
        greenZeroRegularizedMeanDerivative c s := by
      funext x
      exact (greenZeroRegularizedMean_hasDerivAt hd s x).deriv
    rw [hfirst]
    rw [(greenZeroRegularizedMeanDerivative_hasDerivAt_pole hd).deriv]
    norm_num
  · exact greenZeroRegularizedMean_secondJet_abs_le_nonneg_of_ne
      hd hs ht hts

/-- In one real dimension, the operator norm of the second iterated Frechet
derivative of a scalar C² function is exactly the absolute value of its
ordinary second derivative. -/
theorem norm_iteratedFDeriv_two_real_eq_abs_deriv_deriv
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ‖iteratedFDeriv ℝ 2 f x‖ = |deriv (deriv f) x| := by
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by norm_num)
  have hfd : fderiv ℝ f = fun y : ℝ =>
      (deriv f y) • ContinuousLinearMap.id ℝ ℝ := by
    funext y
    ext
    rw [fderiv_eq_deriv_mul]
    rfl
  have hdd : deriv (fderiv ℝ f) x =
      deriv (deriv f) x • ContinuousLinearMap.id ℝ ℝ := by
    rw [hfd]
    exact deriv_smul_const hdf (ContinuousLinearMap.id ℝ ℝ)
  calc
    ‖iteratedFDeriv ℝ 2 f x‖ =
        ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ := by
      symm
      exact norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 1)
    _ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by rw [norm_iteratedFDeriv_one]
    _ = ‖deriv (fderiv ℝ f) x‖ := by
      rw [← norm_deriv_eq_norm_fderiv (𝕜 := ℝ) (f := fderiv ℝ f) (x := x)]
    _ = |deriv (deriv f) x| := by
      rw [hdd]
      rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs, mul_one]


end SteklovLean.Realization.Finite
