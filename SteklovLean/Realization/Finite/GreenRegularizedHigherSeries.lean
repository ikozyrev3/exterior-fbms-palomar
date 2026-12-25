module

public import SteklovLean.Realization.Finite.GreenReflectedSeries

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The ORIGINAL higher Green mode plus its direct logarithmic Fourier
subtraction, with the exact source factor two and angular frequency. -/
def greenRegularizedHigherMode (c : ℝ) (n : ℕ) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  (2 * robinGreenCoefficient c n x.1 s +
    Real.exp (-(n : ℝ) * |x.1 - s|) / (n : ℝ)) * Real.cos ((n : ℝ) * x.2)

theorem greenRegularizedHigherMode_eq_parts (c : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (s : ℝ) (x : ℝ × ℝ) :
    greenRegularizedHigherMode c n s x =
      2 * (greenDirectMode n s x - greenReflectedMode c n s x) := by
  have hh := robinGreenDirectRegularizedCoefficient_eq_parts c hn x.1 s
  unfold robinGreenDirectRegularizedCoefficient at hh
  unfold greenRegularizedHigherMode greenDirectMode greenReflectedMode
  rw [show Real.exp (-(n : ℝ) * |x.1 - s|) / (n : ℝ) =
    2 * (Real.exp (-(n : ℝ) * |x.1 - s|) / (2 * (n : ℝ))) by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  linear_combination 2 * Real.cos ((n : ℝ) * x.2) * hh

/-- Absolute convergence of the actual original regularized higher modes,
including the physical radial boundary for every interior source. -/
theorem greenRegularizedHigherMode_summable_norm {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    Summable (fun k : ℕ => ‖greenRegularizedHigherMode c (k + 2) s x‖) := by
  have hD := greenDirectMode_summable_norm s x
  have hR := (greenReflectedMode_summable_norm hc hc1 hs x ht).1
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((hD.add hR).mul_left 2)
  intro k
  rw [greenRegularizedHigherMode_eq_parts c (by omega : 2 ≤ k + 2)]
  calc
    _ = 2 * ‖greenDirectMode (k + 2) s x - greenReflectedMode c (k + 2) s x‖ := by
      rw [norm_mul]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)

/-- Infinite series of the original source coefficients, rather than a
replacement defined by an already regular model. -/
def greenRegularizedHigherSeries (c s : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, greenRegularizedHigherMode c (k + 2) s x

/-- Exact equality of the convergent ORIGINAL series with its two proved
components, justified by actual summability, not formal sum algebra. -/
theorem greenRegularizedHigherSeries_eq_parts {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    greenRegularizedHigherSeries c s x =
      2 * (greenDirectSeries s x - greenReflectedSeries c s x) := by
  have hD := (Summable.of_norm (greenDirectMode_summable_norm s x)).hasSum
  have hR := (Summable.of_norm (greenReflectedMode_summable_norm hc hc1 hs x ht).1).hasSum
  have hh := (hD.sub hR).mul_left 2
  have he : (fun k : ℕ => greenRegularizedHigherMode c (k + 2) s x) =
      (fun k : ℕ => 2 * (greenDirectMode (k + 2) s x - greenReflectedMode c (k + 2) s x)) :=
    funext (fun k => greenRegularizedHigherMode_eq_parts c (by omega) s x)
  unfold greenRegularizedHigherSeries greenDirectSeries greenReflectedSeries
  rw [he, hh.tsum_eq]

/-- Actual two-variable derivative of the ORIGINAL infinite higher
regularized series on the physical interior, including its pole. -/
theorem greenRegularizedHigherSeries_hasFDerivAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ)
    (hx : x ∈ Ioi (Real.artanh c) ×ˢ (univ : Set ℝ)) :
    HasFDerivAt (greenRegularizedHigherSeries c s)
      ((2 : ℝ) • (greenDirectDerivativeSeries s x - greenReflectedDerivativeSeries c s x)) x := by
  have hh := ((greenDirectSeries_hasFDerivAt s x).sub
    (greenReflectedSeries_hasFDerivAt hc hc1 hs x hx)).const_mul 2
  apply hh.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds hx] with y hy
  exact greenRegularizedHigherSeries_eq_parts hc hc1 hs y hy.1.le

/-- C1 of the original infinite higher regularized Green sum itself. -/
theorem greenRegularizedHigherSeries_contDiffOn_one {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    ContDiffOn ℝ 1 (greenRegularizedHigherSeries c s)
      (Ioi (Real.artanh c) ×ˢ (univ : Set ℝ)) := by
  have hh := (contDiffOn_const (c := (2 : ℝ))).mul
    ((greenDirectSeries_contDiff_one s).contDiffOn.sub
      (greenReflectedSeries_contDiffOn_one hc hc1 hs))
  apply hh.congr
  intro x hx
  exact greenRegularizedHigherSeries_eq_parts hc hc1 hs x hx.1.le

theorem greenRegularizedHigherSeries_at_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    greenRegularizedHigherSeries c s (s, 0) =
      -radialSech s ^ 2 / 4 - selfForceReflectionSeries c s := by
  rw [greenRegularizedHigherSeries_eq_parts hc hc1 hs (s, 0) hs.le,
    greenDirectSeries_at_pole, greenReflectedSeries_at_pole hc hc1 hs]
  ring

/-- The radial first jet with the exact source normalization, and zero
angular first jet, of the ACTUAL original infinite higher component. -/
theorem greenRegularizedHigherSeries_hasFDerivAt_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    HasFDerivAt (greenRegularizedHigherSeries c s)
      ((radialSech s ^ 2 * radialW s / 4 - selfForceReflectionDerivativeSeries c s / 2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  have hh := greenRegularizedHigherSeries_hasFDerivAt hc hc1 hs (s, 0) ⟨hs, mem_univ _⟩
  rw [greenDirectDerivativeSeries_at_pole, greenReflectedDerivativeSeries_at_pole hc hc1 hs] at hh
  convert hh using 1
  apply ContinuousLinearMap.ext
  intro y
  change (radialSech s ^ 2 * radialW s / 4 - selfForceReflectionDerivativeSeries c s / 2) * y.1 =
    2 * ((radialSech s ^ 2 * radialW s / 8) * y.1 -
      (selfForceReflectionDerivativeSeries c s / 4) * y.1)
  ring

/-- The entire ORIGINAL positive-frequency regularized field: exceptional
frequency one plus the actual convergent higher source series. -/
def greenRegularizedPositiveField (c s : ℝ) (x : ℝ × ℝ) : ℝ :=
  greenRegularizedHigherMode c 1 s x + greenRegularizedHigherSeries c s x

/-- The actual regularized positive field has precisely the original R1
value on the diagonal, with every source normalization retained. -/
theorem greenRegularizedPositiveField_at_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    greenRegularizedPositiveField c s (s, 0) = selfForceR1 c s := by
  unfold greenRegularizedPositiveField
  rw [greenRegularizedHigherSeries_at_pole hc hc1 hs]
  unfold greenRegularizedHigherMode selfForceR1 selfForceReflectionSeries
  simp only [Nat.cast_one, mul_zero, Real.cos_zero, Real.exp_zero,
    sub_self, abs_zero, mul_one, div_one, robinGreenCoefficient_one]
  ring

/-- Actual first derivative of the full positive-frequency regularized
field at its pole. Unlike a formal sum of jets, this differentiates the
infinite field itself; its radial jet is exactly half the ACTUAL R1 derivative. -/
theorem greenRegularizedPositiveField_hasFDerivAt_pole {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    HasFDerivAt (greenRegularizedPositiveField c s)
      (((1 / 2 : ℝ) * deriv (selfForceR1 c) s) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  have h1 := robinGreenRenormalizedPoleMode_hasFDerivAt hc hc1 hd (by omega : 1 ≤ 1) s
  have hh := h1.add (greenRegularizedHigherSeries_hasFDerivAt_pole hc hc1 hs)
  change HasFDerivAt (greenRegularizedPositiveField c s) _ (s, 0) at hh
  have he : (((1 / 2 : ℝ) * deriv (selfForceR1 c) s) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
      deriv (fun t => robinGreenCoefficient c 1 t t) s • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (radialSech s ^ 2 * radialW s / 4 - selfForceReflectionDerivativeSeries c s / 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [selfForceR1_derivative hc hc1 hs]
    unfold selfForceR1Derivative
    simp only [robinGreenCoefficient_one]
    apply ContinuousLinearMap.ext
    intro y
    change ((1 / 2 : ℝ) * (2 * deriv (fun t => greenFirstKernel c t t) s +
        radialSech s ^ 2 * radialW s / 2 - selfForceReflectionDerivativeSeries c s)) * y.1 =
      deriv (fun t => greenFirstKernel c t t) s * y.1 +
        (radialSech s ^ 2 * radialW s / 4 - selfForceReflectionDerivativeSeries c s / 2) * y.1
    ring
  rw [he]
  exact hh

end SteklovLean.Realization.Finite


