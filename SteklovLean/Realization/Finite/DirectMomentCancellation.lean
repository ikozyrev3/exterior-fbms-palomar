module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SteklovLean.Realization.Finite.DirectLogarithmicMoments
public import SteklovLean.Realization.Finite.GreenFirstModeCancellation
public import SteklovLean.Realization.Finite.InteriorFirstCriticalDecay
public import SteklovLean.Realization.Finite.InteriorFlatLogTarget

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The reciprocal unit phase, with its actual cosine normalization. -/
theorem complex_phase_add_inv (phi : ℝ) :
    Complex.exp ((phi : ℂ) * Complex.I) + (Complex.exp ((phi : ℂ) * Complex.I))⁻¹ =
      2 * (Real.cos phi : ℂ) := by
  rw [← Complex.exp_neg, show -((phi : ℂ) * Complex.I) = ((-phi : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- The LOGARITHMIC coefficient in the two source moment functions is
exactly real after the original hyperbolic weights are combined. -/
theorem greenDirectMoments_log_coefficient (h phi : ℝ) :
    let v : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)
    (Real.sinh h : ℂ) * (v⁻¹ - v) / 2 +
      (Real.cosh h : ℂ) * (1 - v / 2 - 1 / (2 * v)) =
        ((Real.cosh h - Real.cos phi : ℝ) : ℂ) := by
  let p : ℂ := Complex.exp ((phi : ℂ) * Complex.I)
  let v : ℂ := (Real.exp (-h) : ℂ) * p
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  have he : (Real.exp h : ℂ) * (Real.exp (-h) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hm : (((Real.cosh h + Real.sinh h : ℝ) : ℂ)) * v = p := by
    rw [Real.cosh_add_sinh]
    change (Real.exp h : ℂ) * ((Real.exp (-h) : ℂ) * p) = p
    rw [← mul_assoc, he, one_mul]
  have hn : (((Real.cosh h - Real.sinh h : ℝ) : ℂ)) * v⁻¹ = p⁻¹ := by
    rw [Real.cosh_sub_sinh]
    change (Real.exp (-h) : ℂ) * ((Real.exp (-h) : ℂ) * p)⁻¹ = p⁻¹
    have hr : (Real.exp (-h) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero (-h)
    field_simp [hr,hp]
  have hc := complex_phase_add_inv phi
  change p + p⁻¹ = 2 * (Real.cos phi : ℂ) at hc
  change (Real.sinh h : ℂ) * (v⁻¹ - v) / 2 +
    (Real.cosh h : ℂ) * (1 - v / 2 - 1 / (2 * v)) = _
  simp only [div_eq_mul_inv, mul_inv_rev]
  push_cast at hm hn hc ⊢
  linear_combination -(1 / 2 : ℂ) * hm - (1 / 2 : ℂ) * hn - (1 / 2 : ℂ) * hc

/-- The two ORIGINAL summed moments combine into a real logarithmic
coefficient plus explicit finite terms. No radial branch restriction occurs. -/
theorem greenDirectMoments_hyperbolic_combination (h phi : ℝ) :
    let v : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)
    (Real.sinh h : ℂ) * greenDirectResolventMoment v + (Real.cosh h : ℂ) * greenDirectLogMoment v =
      (((Real.cosh h - Real.cos phi : ℝ) : ℂ)) * Complex.log (1 - v) +
        (((Real.sinh h - Real.cosh h : ℝ) : ℂ)) / 2 +
          (((Real.sinh h + 3 * Real.cosh h : ℝ) : ℂ)) * v / 4 := by
  dsimp only
  have hh := greenDirectMoments_log_coefficient h phi
  dsimp only at hh
  unfold greenDirectResolventMoment greenDirectLogMoment
  simp only [div_eq_mul_inv, mul_inv_rev] at hh ⊢
  push_cast at hh ⊢
  linear_combination (Complex.log (1 - Complex.exp (-(h : ℂ)) * Complex.exp ((phi : ℂ) * Complex.I))) * hh


/-- Real parts of the exact source moments: the imaginary logarithm
has canceled before any differentiation or radial gluing is attempted. -/
theorem greenDirectMoments_real_combination (h phi : ℝ) :
    let v : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)
    Real.sinh h * (greenDirectResolventMoment v).re + Real.cosh h * (greenDirectLogMoment v).re =
      (Real.cosh h - Real.cos phi) * dampedLogKernel h phi +
        (Real.sinh h - Real.cosh h) / 2 +
          (Real.sinh h + 3 * Real.cosh h) * Real.exp (-h) * Real.cos phi / 4 := by
  have hexpre : (Complex.exp (-(h : ℂ))).re = Real.exp (-h) := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_re]
  have hexim : (Complex.exp (-(h : ℂ))).im = 0 := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_im]
  have hh := congrArg Complex.re (greenDirectMoments_hyperbolic_combination h phi)
  dsimp only at hh ⊢
  simpa [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.sinh_ofReal_re, Complex.cos_ofReal_re,
    Complex.exp_ofReal_re, Complex.exp_ofReal_im, hexpre, hexim, mul_assoc,
    Complex.ofReal_re, Complex.mul_re, dampedLogKernel, Complex.log_re] using hh

/-- Genuine hyperbolic factorization of the ORIGINAL signed radial difference. -/
theorem radialW_pair_difference_factor (t s : ℝ) :
    radialW t - radialW s = radialSech t * radialSech s * Real.sinh (t - s) := by
  unfold radialW radialSech
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  field_simp [(Real.cosh_pos t).ne', (Real.cosh_pos s).ne']

/-- Genuine hyperbolic factorization of the ORIGINAL product error. -/
theorem radialW_pair_product_factor (t s : ℝ) :
    1 - radialW t * radialW s = radialSech t * radialSech s * Real.cosh (t - s) := by
  unfold radialW radialSech
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
  field_simp [(Real.cosh_pos t).ne', (Real.cosh_pos s).ne']

/-- The original max/min amplitude has the same common decaying factor
on BOTH radial branches, including their common endpoint. -/
theorem radialW_pair_folded_difference_factor (t s : ℝ) :
    radialW (max t s) - radialW (min t s) =
      radialSech t * radialSech s * Real.sinh |t - s| := by
  by_cases h : t ≤ s
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), radialW_pair_difference_factor]
    rw [show -(t - s) = s - t by ring]
    ring
  · have h' : s ≤ t := le_of_not_ge h
    rw [max_eq_left h', min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h'), radialW_pair_difference_factor]

/-- Exact real logarithmic expression for the WHOLE ORIGINAL direct
series with a common two-height decaying factor; no complex moment or
imaginary logarithm remains. The full-field seam cancellation is separate. -/
theorem greenDirectSeries_eq_real_logarithm (s : ℝ) (x : ℝ × ℝ)
    (hregular : x.1 ≠ s ∨ (x.2 : Real.Angle) ≠ 0) :
    2 * greenDirectSeries s x = -(radialSech x.1 * radialSech s) *
      ((Real.cosh |x.1 - s| - Real.cos x.2) * dampedLogKernel |x.1 - s| x.2 +
        (Real.sinh |x.1 - s| - Real.cosh |x.1 - s|) / 2 +
          (Real.sinh |x.1 - s| + 3 * Real.cosh |x.1 - s|) *
            Real.exp (-|x.1 - s|) * Real.cos x.2 / 4) := by
  rw [greenDirectSeries_eq_logarithmic_moments s x hregular,
    radialW_pair_folded_difference_factor, radialW_pair_product_factor]
  have hh := greenDirectMoments_real_combination |x.1 - s| x.2
  dsimp only at hh
  rw [Real.cosh_abs] at hh ⊢
  linear_combination -(radialSech x.1 * radialSech s) * hh

/-- The original damped logarithm is jointly smooth wherever its radial
damping is strictly positive. This differentiates its literal norm-log
formula on the proved nonvanishing domain. -/
theorem dampedLogKernel_contDiffAt_of_pos {h phi : ℝ} (hh : 0 < h) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => dampedLogKernel x.1 x.2) (h,phi) := by
  let z : ℝ × ℝ → ℂ := fun x => ((-x.1 : ℝ) : ℂ) + (x.2 : ℂ) * Complex.I
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have harg : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (1 : ℂ) - Complex.exp (z x)) :=
    contDiff_const.sub ((Complex.contDiff_exp (𝕜 := ℝ)).comp hz)
  have hnormlt : ‖Complex.exp (z (h,phi))‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (z (h,phi)).re = -h := by simp [z]
    rw [hre]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hne : (1 : ℂ) - Complex.exp (z (h,phi)) ≠ 0 := by
    intro he
    have he' : Complex.exp (z (h,phi)) = 1 := by
      have h := sub_eq_zero.mp he
      simpa using h.symm
    have hnorm : ‖Complex.exp (z (h,phi))‖ = 1 := by rw [he']; norm_num
    rw [hnorm] at hnormlt
    exact (lt_irrefl 1) hnormlt
  have hlog : ContDiffAt ℝ ∞
      (fun x : ℝ × ℝ => Real.log ‖(1 : ℂ) - Complex.exp (z x)‖) (h,phi) :=
    (harg.contDiffAt.norm ℝ hne).log (norm_ne_zero_iff.mpr hne)
  have heq : (fun x : ℝ × ℝ => dampedLogKernel x.1 x.2) =
      (fun x => Real.log ‖(1 : ℂ) - Complex.exp (z x)‖) := by
    funext x
    simpa only [z] using (dampedLogKernel_eq_complex_exp x.1 x.2)
  exact hlog.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun x => congrFun heq x))


/-- Exact finite cancellation between the exceptional mode and the
nonlogarithmic cosine terms of the original direct summed expression. -/
theorem firstMode_directMoment_finite_cancellation (u v : ℝ) :
    Real.exp (u - v) - Real.sinh u * radialSech v -
      (radialSech u * radialSech v) * (Real.sinh (v - u) + 3 * Real.cosh (v - u)) *
        Real.exp (u - v) / 4 =
      (radialSech u * radialSech v) * ((Real.exp (-2 * u) + Real.exp (-2 * v) - 1) / 4) := by
  have hu2 : Real.exp (-2 * u) = (Real.exp u)⁻¹ ^ 2 := by
    rw [show -2 * u = (-u) + (-u) by ring, Real.exp_add, Real.exp_neg, pow_two]
  have hv2 : Real.exp (-2 * v) = (Real.exp v)⁻¹ ^ 2 := by
    rw [show -2 * v = (-v) + (-v) by ring, Real.exp_add, Real.exp_neg, pow_two]
  unfold radialSech
  field_simp [(Real.cosh_pos u).ne', (Real.cosh_pos v).ne']
  rw [show -(u * 2) = -2 * u by ring, show -(v * 2) = -2 * v by ring, hu2,hv2]
  simp only [Real.cosh_eq, Real.sinh_eq, Real.exp_sub, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

/-- The same finite cancellation on BOTH original radial branches. -/
theorem firstMode_directMoment_folded_cancellation (t s : ℝ) :
    Real.exp (-|t - s|) - Real.sinh (min t s) * radialSech (max t s) -
      (radialSech t * radialSech s) * (Real.sinh |t - s| + 3 * Real.cosh |t - s|) *
        Real.exp (-|t - s|) / 4 =
      (radialSech t * radialSech s) * ((Real.exp (-2 * t) + Real.exp (-2 * s) - 1) / 4) := by
  by_cases h : t ≤ s
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
      show -(t - s) = s - t by ring, neg_sub]
    exact firstMode_directMoment_finite_cancellation t s
  · have h' : s ≤ t := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h', abs_of_nonneg (sub_nonneg.mpr h'),
      show -(t - s) = s - t by ring]
    have hh := firstMode_directMoment_finite_cancellation s t
    nlinarith [hh]

/-- The source affine min-height and positive displacement combine to
the actual evaluation height, eliminating their common branch seam. -/
theorem min_add_positiveDisplacement (t s : ℝ) : min t s + max (t - s) 0 = t := by
  by_cases h : t ≤ s
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · have h' : s ≤ t := le_of_not_ge h
    rw [min_eq_right h', max_eq_left (sub_nonneg.mpr h')]
    ring

/-- Exact cancellation of the original mean branch and the non-cosine
finite moment term. The result contains no modulus or max/min. -/
theorem interiorGreenMean_directMoment_cancellation {c : ℝ} (hd : criticality c ≠ 0) (t s : ℝ) :
    (interiorGreenMean c t s - max (t - s) 0) +
      (radialSech t * radialSech s) * Real.cosh |t - s| * max (t - s) 0 -
      (radialSech t * radialSech s) * (Real.sinh |t - s| - Real.cosh |t - s|) / 2 =
        (radialSech t * radialSech s) * Real.exp (t - s) / 2 := by
  by_cases h : t ≤ s
  · rw [interiorGreenMean_left c h, max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h), Real.sinh_neg, Real.cosh_neg]
    have hh := Real.cosh_add_sinh (t - s)
    linear_combination (radialSech t * radialSech s / 2) * hh
  · have h' : s ≤ t := le_of_not_ge h
    rw [interiorGreenMean_right hd h', max_eq_left (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr h'), radialW_pair_difference_factor]
    have ha := radialW_pair_product_factor t s
    have he := Real.cosh_add_sinh (t - s)
    have hh := congrArg (fun z : ℝ => (t - s) * z) ha
    linear_combination (radialSech t * radialSech s / 2) * he - hh


/-- The original relative complex diagonal is exactly the native radial
or circle-angle diagonal. No extra radial separation is imposed. -/
theorem cylinderComplexPoint_ne_iff_native_separation (t s phi : ℝ) :
    Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ) ↔
      t ≠ s ∨ (phi : Real.Angle) ≠ 0 := by
  constructor
  · intro hne
    by_contra hh
    push Not at hh
    have hcos : Real.cos phi = 1 := by
      have h := congrArg Real.Angle.cos hh.2
      simpa using h
    have hsin : Real.sin phi = 0 := by
      have h := congrArg Real.Angle.sin hh.2
      simpa using h
    have he : Complex.exp ((phi : ℂ) * Complex.I) = 1 := by
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos,hsin]
    apply hne
    rw [Complex.exp_add, he, mul_one, hh.1]
  · intro hregular he
    have hnorm := congrArg (fun z : ℂ => ‖z‖) he
    have hts : t = s := Real.exp_injective (by simpa [Complex.norm_exp] using hnorm)
    have hphase := angle_coe_ne_zero_implies_phase_ne_one
      (hregular.resolve_left (by simpa [hts]))
    apply hphase
    rw [hts, Complex.exp_add] at he
    exact mul_left_cancel₀ (Complex.exp_ne_zero (s : ℂ)) (by simpa only [mul_one] using he)

/-- The actual mean, exceptional original mode and original direct series
are retained explicitly as one contribution to the ORIGINAL error. -/
def interiorNonreflectedError (c t s phi : ℝ) : ℝ :=
  (interiorGreenMean c t s - max (t - s) 0) +
    greenRegularizedHigherMode c 1 s (t,phi) + 2 * greenDirectSeries s (t,phi)

/-- EXACT full cancellation of the original absolute-value and min/max
seams. The right side is one unfolded expression in the ACTUAL complex
logarithmic target, not a separately assigned smooth model. -/
theorem interiorNonreflectedError_eq_unfolded {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (t s phi : ℝ)
    (hne : Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    interiorNonreflectedError c t s phi = radialSech t * radialSech s *
      (-(Real.cosh (t - s) - Real.cos phi) * interiorFlatLogTarget t s phi 0 +
        Real.exp (t - s) / 2 +
        ((Real.exp (-2 * t) + Real.exp (-2 * s) - 1) / 4 -
          (t - Real.artanh c + c⁻¹)) * Real.cos phi) := by
  have hregular := (cylinderComplexPoint_ne_iff_native_separation t s phi).mp hne
  have htarget : interiorFlatLogTarget t s phi 0 = max (t - s) 0 + dampedLogKernel |t - s| phi := by
    simpa using interiorFlatLogTarget_eq t s phi 0 (by simpa using hne)
  have hD := greenDirectSeries_eq_real_logarithm s (t,phi) hregular
  dsimp only at hD
  have hF := firstMode_directMoment_folded_cancellation t s
  have hM := interiorGreenMean_directMoment_cancellation hd t s
  have hmin := min_add_positiveDisplacement t s
  have hcoef : greenRegularizedHigherMode c 1 s (t,phi) =
      (-Real.sinh (min t s) * radialSech (max t s) -
        (min t s - Real.artanh c + c⁻¹) * radialSech (min t s) * radialSech (max t s) +
          Real.exp (-|t - s|)) * Real.cos phi := by
    rw [greenRegularizedHigherMode]
    simp only [Nat.cast_one, neg_one_mul, div_one, one_mul, robinGreenCoefficient_one]
    rw [greenFirstKernel_twoHeight_formula hc hc1]
  have hprod : radialSech (min t s) * radialSech (max t s) = radialSech t * radialSech s := by
    by_cases h : t ≤ s
    · rw [min_eq_left h, max_eq_right h]
    · have h' : s ≤ t := le_of_not_ge h
      rw [min_eq_right h', max_eq_left h']
      ring
  rw [mul_assoc (min t s - Real.artanh c + c⁻¹) (radialSech (min t s)) (radialSech (max t s)), hprod] at hcoef
  rw [Real.cosh_abs] at hD hM hF
  unfold interiorNonreflectedError
  rw [htarget, hcoef]
  linear_combination hD + (Real.cos phi) * hF + hM -
    (radialSech t * radialSech s * Real.cos phi) * hmin


/-- Exact decomposition of the ACTUAL native field error into its actual
nonreflected contribution and reflected series, retaining source factor TWO. -/
theorem interiorCylinderPoleField_sub_target_eq_nonreflected {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    (q : {q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) // q ≠ p.1})
    (phi : ℝ) (hphase : (q.1.2 : Real.Angle) - (p.1.2 : Real.Angle) = (phi : Real.Angle)) :
    interiorCylinderPoleField c p q - interiorFlatLogTarget q.1.1 p.1.1 phi 0 =
      interiorNonreflectedError c q.1.1 p.1.1 phi - 2 * greenReflectedSeries c p.1.1 ((q.1.1 : ℝ),phi) := by
  have hregular := halfCylinder_ne_pole_separation p.1 q.1 q.2
  rw [hphase] at hregular
  have hne := (cylinderComplexPoint_ne_iff_native_separation q.1.1 p.1.1 phi).mpr hregular
  have htarget : interiorFlatLogTarget q.1.1 p.1.1 phi 0 =
      max ((q.1.1 : ℝ) - p.1.1) 0 + dampedLogKernel |(q.1.1 : ℝ) - p.1.1| phi := by
    simpa using interiorFlatLogTarget_eq q.1.1 p.1.1 phi 0 (by simpa using hne)
  rw [interiorCylinderPoleField_eq_mean_log_positive hc hc1 p q phi hphase,
    greenRegularizedPositiveField, greenRegularizedHigherSeries_eq_parts hc hc1 p.2 ((q.1.1 : ℝ),phi) q.1.1.2,
    htarget]
  unfold interiorNonreflectedError
  ring


/-- Genuine JOINT C-infinity regularity of the ACTUAL combined mean,
exceptional and direct contribution off the original complex diagonal.
In particular the proof crosses equal heights at distinct angles. -/
theorem interiorNonreflectedError_contDiffAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (z : (ℝ × ℝ) × ℝ)
    (hne : Complex.exp ((z.1.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => interiorNonreflectedError c y.1.1 y.1.2 y.2) z := by
  have hcoords : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => ((y.1.1,y.2),(y.1.2,(0 : ℝ)))) := by fun_prop
  have htarget : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z := by
    have ht := interiorFlatLogTarget_contDiffAt ((z.1.1,z.2),(z.1.2,(0 : ℝ))) (by simpa using hne)
    exact ht.comp z hcoords.contDiffAt
  have hS1 : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => radialSech y.1.1) := by fun_prop
  have hS2 : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => radialSech y.1.2) := by fun_prop
  have hA : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => -(Real.cosh (y.1.1 - y.1.2) - Real.cos y.2)) := by fun_prop
  have hB : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => Real.exp (y.1.1 - y.1.2) / 2) := by fun_prop
  have hC : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      ((Real.exp (-2 * y.1.1) + Real.exp (-2 * y.1.2) - 1) / 4 -
        (y.1.1 - Real.artanh c + c⁻¹)) * Real.cos y.2) := by fun_prop
  have hmodel := (hS1.contDiffAt.mul hS2.contDiffAt).mul
    (((hA.contDiffAt.mul htarget).add hB.contDiffAt).add hC.contDiffAt)
  have hF : Continuous (fun y : (ℝ × ℝ) × ℝ => Complex.exp ((y.1.1 : ℂ) + (y.2 : ℂ) * Complex.I)) := by fun_prop
  have hG : Continuous (fun y : (ℝ × ℝ) × ℝ => Complex.exp (y.1.2 : ℂ)) := by fun_prop
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun hF hG).mem_nhds hne] with y hy
  exact interiorNonreflectedError_eq_unfolded hc hc1 hd _ _ _ hy


end SteklovLean.Realization.Finite


