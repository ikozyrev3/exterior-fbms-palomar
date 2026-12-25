module

public import SteklovLean.Realization.Finite.BoundaryKernelRadialWeights

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Finset MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- ORIGINAL finite radial geometric cosine sum, in natural frequency order. -/
def boundaryRadialCosinePartial (N : ℕ) (r theta : ℝ) : ℝ :=
  ∑ k ∈ range N, r ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * theta)

/-- Exact real resolvent of the original complex geometric sum. -/
def boundaryRadialResolvent (r theta : ℝ) : ℝ :=
  (Real.cos theta - r) / boundaryRadialLogDenominator r theta

/-- Uniform denominator bound through the entire closed radial interval;
its angle-dependent gap is PROVED, not supplied as a domination premise. -/
theorem boundaryRadialLogDenominator_lower {r : ℝ} (hr : 0 ≤ r) (theta : ℝ) :
    (1 - Real.cos theta) / 2 ≤ boundaryRadialLogDenominator r theta := by
  unfold boundaryRadialLogDenominator
  rcases le_total r (1 / 4) with hh | hh
  · have hp : 0 ≤ (1 + Real.cos theta) * (1 / 2 - 2 * r) :=
      mul_nonneg (by linarith [Real.neg_one_le_cos theta]) (by linarith)
    nlinarith [sq_nonneg r]
  · have hp : 0 ≤ (1 - Real.cos theta) * (2 * r - 1 / 2) :=
      mul_nonneg (by linarith [Real.cos_le_one theta]) (by linarith)
    nlinarith [sq_nonneg (1 - r)]

/-- Actual complex denominator has a uniform strictly positive norm gap
away from the angular pole, including r=1. -/
theorem boundaryRadialPhase_norm_lower {r theta : ℝ} (hr : 0 ≤ r)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    (1 - Real.cos theta) / 2 ≤ ‖1 - (r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)‖ := by
  have hn := norm_nonneg (1 - (r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I))
  have hsq := boundaryRadialLog_norm_sq r theta
  have hD := boundaryRadialLogDenominator_lower hr theta
  have hg : 0 < (1 - Real.cos theta) / 2 := by linarith [boundary_cos_lt_one ht ht2]
  have hg1 : (1 - Real.cos theta) / 2 ≤ 1 := by linarith [Real.neg_one_le_cos theta]
  nlinarith [mul_nonneg hg.le (show 0 ≤ 1 - (1 - Real.cos theta) / 2 by linarith)]

/-- Finite geometric sums are uniformly controlled on the CLOSED unit disk,
away from the actual pole 1. No absolute convergence on the unit circle is used. -/
theorem closed_disk_geometric_sum_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) (N : ℕ) :
    ‖∑ k ∈ range N, z ^ k‖ ≤ 2 / ‖1 - z‖ := by
  rw [geom_sum_eq hne, norm_div, norm_sub_rev z 1]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_pow, norm_one]
      have hp : ‖z‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      linarith

/-- Exact identification of EVERY original finite cosine sum with the
real part of the original complex geometric sum. -/
theorem boundaryRadialCosinePartial_eq_complex (N : ℕ) (r theta : ℝ) :
    boundaryRadialCosinePartial N r theta =
      (∑ k ∈ range N, Complex.exp ((theta : ℂ) * Complex.I) *
        ((r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) ^ k).re := by
  symm
  change Complex.reAddGroupHom (∑ k ∈ range N, Complex.exp ((theta : ℂ) * Complex.I) *
    ((r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) ^ k) = _
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  have he : Complex.exp ((theta : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) ^ k =
      (r : ℂ) ^ k * Complex.exp ((theta : ℂ) * Complex.I) ^ (k + 1) := by
    rw [mul_pow, pow_succ]
    ring
  change (Complex.exp ((theta : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) ^ k).re = _
  rw [he]
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc := complex_radial_phase_pow_re 1 theta (k + 1)
  simp only [Complex.ofReal_one, one_mul, one_pow] at hc
  rw [hc]

/-- Uniform ACTUAL finite-sum majorant for every radial r in [0,1],
including the boundary endpoint and all natural partial sums. -/
theorem boundaryRadialCosinePartial_uniform_bound {r theta : ℝ} (hr : r ∈ Set.Icc 0 1)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) (N : ℕ) :
    ‖boundaryRadialCosinePartial N r theta‖ ≤ 4 / (1 - Real.cos theta) := by
  let z := Complex.exp ((theta : ℂ) * Complex.I)
  let w := (r : ℂ) * z
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I theta
  have hw : ‖w‖ ≤ 1 := by simpa only [w, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
  have hg := boundaryRadialPhase_norm_lower hr.1 ht ht2
  have hp : 0 < (1 - Real.cos theta) / 2 := by linarith [boundary_cos_lt_one ht ht2]
  have hne : w ≠ 1 := by
    intro he
    change (1 - Real.cos theta) / 2 ≤ ‖1 - w‖ at hg
    rw [he, sub_self, norm_zero] at hg
    linarith
  rw [boundaryRadialCosinePartial_eq_complex]
  have he : (∑ k ∈ range N, z * w ^ k) = z * (∑ k ∈ range N, w ^ k) := (mul_sum _ _ _).symm
  change ‖(∑ k ∈ range N, z * w ^ k).re‖ ≤ _
  calc
    _ ≤ ‖∑ k ∈ range N, z * w ^ k‖ := Complex.abs_re_le_norm _
    _ = ‖∑ k ∈ range N, w ^ k‖ := by rw [he, norm_mul, hz, one_mul]
    _ ≤ 2 / ‖1 - w‖ := closed_disk_geometric_sum_bound hw hne N
    _ ≤ 2 / ((1 - Real.cos theta) / 2) := div_le_div_of_nonneg_left (by norm_num) hp hg
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring

/-- The complex resolvent equals the ORIGINAL real rational expression. -/
theorem boundaryRadialResolvent_eq_complex (r theta : ℝ) :
    (Complex.exp ((theta : ℂ) * Complex.I) /
      (1 - (r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I))).re = boundaryRadialResolvent r theta := by
  simp only [Complex.div_re, ← Complex.sq_norm, boundaryRadialLog_norm_sq]
  unfold boundaryRadialResolvent
  rw [← add_div]
  congr 1
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [congrArg (fun x : ℝ => r * x) (Real.sin_sq_add_cos_sq theta)]

/-- ACTUAL pointwise convergence of the finite radial sums to the resolvent
for every r<1, obtained from the convergent complex geometric series. -/
theorem boundaryRadialCosinePartial_tendsto {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (theta : ℝ) :
    Tendsto (fun N : ℕ => boundaryRadialCosinePartial N r theta) atTop (𝓝 (boundaryRadialResolvent r theta)) := by
  let z := Complex.exp ((theta : ℂ) * Complex.I)
  let w := (r : ℂ) * z
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I theta
  have hw : ‖w‖ < 1 := by simpa only [w, norm_mul, hz, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using hr1
  have hS := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hw).mul_left z)
  have hlim := hS.tendsto_sum_nat
  have hval : (z * (1 - w)⁻¹).re = boundaryRadialResolvent r theta := by
    rw [← div_eq_mul_inv]
    exact boundaryRadialResolvent_eq_complex r theta
  rw [hval] at hlim
  convert hlim using 1
  funext N
  rw [boundaryRadialCosinePartial_eq_complex]
  change Complex.reAddGroupHom (∑ k ∈ range N, z * w ^ k) = _
  rw [map_sum]
  rfl

/-- Integrable uniform majorant for ALL actual weighted finite sums,
for every source parameter a>-1, including negative a. -/
theorem boundaryRadialCosinePartial_weighted_majorant {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    IntervalIntegrable (fun r : ℝ => (4 / (1 - Real.cos theta)) * r ^ a) volume 0 1 ∧
      ∀ N : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖-(r ^ a) * boundaryRadialCosinePartial N r theta‖ ≤ (4 / (1 - Real.cos theta)) * r ^ a := by
  refine ⟨(boundaryKernel_radial_moment ha).1.const_mul _, ?_⟩
  intro N r hr
  rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.1 _)]
  have hh := mul_le_mul_of_nonneg_left (boundaryRadialCosinePartial_uniform_bound hr ht ht2 N)
    (Real.rpow_nonneg hr.1 a)
  nlinarith

/-- ACTUAL passage from original natural Fourier partial sums to the
radial resolvent integral, justified by a PROVED integrable majorant.
The r=1 endpoint is excluded only as a null set in dominated convergence. -/
theorem boundaryShiftKernel_eq_radialIntegral {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    boundaryShiftKernel a theta =
      ∫ r : ℝ in 0..1, -(r ^ a) * boundaryRadialResolvent r theta := by
  have hP (N : ℕ) : Continuous (fun r : ℝ => boundaryRadialCosinePartial N r theta) := by
    unfold boundaryRadialCosinePartial
    fun_prop
  have hFI (N : ℕ) : IntervalIntegrable (fun r : ℝ => -(r ^ a) * boundaryRadialCosinePartial N r theta) volume 0 1 :=
    (boundaryKernel_radial_moment ha).1.neg.mul_continuousOn (hP N).continuousOn
  have hD := boundaryRadialCosinePartial_weighted_majorant ha ht ht2
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (l := (atTop : Filter ℕ))
    (F := fun N r => -(r ^ a) * boundaryRadialCosinePartial N r theta)
    (f := fun r => -(r ^ a) * boundaryRadialResolvent r theta)
    (fun r : ℝ => (4 / (1 - Real.cos theta)) * r ^ a) ?_ ?_ hD.1 ?_
  · have hK : Tendsto (fun N : ℕ => ∑ k ∈ range N,
        -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a)) atTop
        (𝓝 (boundaryShiftKernel a theta)) := by
      have hh := boundaryShiftKernel_hasSum ha (boundary_phase_ne_one ht ht2)
      change Tendsto (fun J : Finset ℕ => ∑ k ∈ J,
        -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a))
        (SummationFilter.conditional ℕ).filter (𝓝 (boundaryShiftKernel a theta)) at hh
      rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hh
      exact hh
    have he : (fun N : ℕ => ∫ r : ℝ in 0..1, -(r ^ a) * boundaryRadialCosinePartial N r theta) =
        (fun N : ℕ => ∑ k ∈ range N, -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a)) := by
      funext N
      exact boundaryKernel_finite_radial_integral ha theta N
    rw [← he] at hK
    exact tendsto_nhds_unique hK hlim
  · exact Filter.Eventually.of_forall (fun N => by
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using (hFI N).1.aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro N
    apply ae_of_all
    intro r hr
    have hr' : r ∈ Set.Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
    exact hD.2 N r ⟨hr'.1.le, hr'.2⟩
  · filter_upwards [volume.ae_ne (1 : ℝ)] with r hr1 hr
    have hr' : r ∈ Set.Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
    have hstrict : r < 1 := lt_of_le_of_ne hr'.2 hr1
    exact (boundaryRadialCosinePartial_tendsto hr'.1.le hstrict theta).const_mul (-(r ^ a))

/-- Continuity of the ACTUAL radial resolvent on the closed integration
interval, with its original denominator nonvanishing proved. -/
theorem boundaryRadialResolvent_continuousOn {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    ContinuousOn (fun r => boundaryRadialResolvent r theta) (Set.Icc (0 : ℝ) 1) := by
  have hN : Continuous (fun r : ℝ => Real.cos theta - r) := by fun_prop
  have hD : Continuous (fun r : ℝ => boundaryRadialLogDenominator r theta) := by
    unfold boundaryRadialLogDenominator
    fun_prop
  exact hN.continuousOn.div hD.continuousOn
    (fun r hr => (boundaryRadialLogDenominator_closed_pos hr ht ht2).ne')

/-- Integrability of the ACTUAL resolvent integrand for the FULL original
a>-1 range. The integral representation is not a totalized integral of an
unproved-integrable proposed function. -/
theorem boundaryKernel_resolvent_intervalIntegrable {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    IntervalIntegrable (fun r : ℝ => -(r ^ a) * boundaryRadialResolvent r theta) volume 0 1 := by
  have hC : ContinuousOn (fun r => boundaryRadialResolvent r theta) (Set.uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using boundaryRadialResolvent_continuousOn ht ht2
  exact (boundaryKernel_radial_moment ha).1.neg.mul_continuousOn hC

/-- The resolvent is minus the ACTUAL radial derivative of the original
source f_r(theta), with differentiability proved. -/
theorem boundaryRadialLog_radial_hasDerivAt (r theta : ℝ) (hd : boundaryRadialLogDenominator r theta ≠ 0) :
    HasDerivAt (fun x => boundaryRadialLog x theta) (-boundaryRadialResolvent r theta) r := by
  have hD : HasDerivAt (fun x => boundaryRadialLogDenominator x theta) (2 * (r - Real.cos theta)) r := by
    have hh := (((hasDerivAt_id r).mul_const (-2 * Real.cos theta)).const_add 1).add ((hasDerivAt_id r).pow 2)
    convert hh using 1 <;> first | rfl | (funext x; unfold boundaryRadialLogDenominator; simp only [Pi.add_apply, Pi.pow_apply, id_eq]; ring) |
      (simp only [id_eq, Nat.reduceSub, pow_one, mul_one]; ring)
  have hh := (hD.log hd).div_const 2
  have he : (fun x => boundaryRadialLog x theta) = (fun x => Real.log (boundaryRadialLogDenominator x theta) / 2) :=
    funext (fun x => boundaryRadialLog_eq_half_log x theta)
  rw [he]
  convert hh using 1 <;> first | rfl | (unfold boundaryRadialResolvent; ring)


end SteklovLean.Realization.Finite


