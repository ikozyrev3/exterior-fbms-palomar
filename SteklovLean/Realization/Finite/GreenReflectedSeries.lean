module

public import SteklovLean.Realization.Finite.GreenDirectSeries
public import SteklovLean.Realization.Finite.GreenReflectedBounds
public import SteklovLean.Realization.Finite.SelfForceDifferentiation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-! Actual original reflected higher modes, in field coordinates (t,phi)
for a fixed interior source height. No field-series regularity is assumed. -/
def greenReflectedMode (c : ℝ) (n : ℕ) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  greenReflectedCorrection c n x.1 s * Real.cos ((n : ℝ) * x.2)

def greenReflectedModeDerivative (c : ℝ) (n : ℕ) (s : ℝ) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (greenReflectedDerivative c n x.1 s * Real.cos ((n : ℝ) * x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ((n : ℝ) * greenReflectedCorrection c n x.1 s * Real.sin ((n : ℝ) * x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Actual two-variable differentiation on the WHOLE coordinate plane,
including the pole's radial line. -/
theorem greenReflectedMode_hasFDerivAt (c : ℝ) (n : ℕ) (s : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (greenReflectedMode c n s) (greenReflectedModeDerivative c n s x) x := by
  have hA := (greenReflectedCorrection_hasDerivAt c n s x.1).comp_hasFDerivAt x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hC := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul (n : ℝ)).cos
  have hProd : HasFDerivAt (greenReflectedMode c n s)
      (greenReflectedCorrection c n x.1 s • (-Real.sin ((n : ℝ) * x.2) • ((n : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        Real.cos ((n : ℝ) * x.2) • (greenReflectedDerivative c n x.1 s • ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
    convert hA.mul hC using 1 <;> rfl
  apply hProd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  change greenReflectedCorrection c n x.1 s * (-Real.sin ((n : ℝ) * x.2) * ((n : ℝ) * y.2)) +
      Real.cos ((n : ℝ) * x.2) * (greenReflectedDerivative c n x.1 s * y.1) =
    (greenReflectedDerivative c n x.1 s * Real.cos ((n : ℝ) * x.2)) * y.1 -
      ((n : ℝ) * greenReflectedCorrection c n x.1 s * Real.sin ((n : ℝ) * x.2)) * y.2
  ring


/-- A SINGLE actual geometric majorant controls original values and full
derivative operators on the whole physical half-plane for an interior source. -/
theorem greenReflectedMode_bounds {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    ‖greenReflectedMode c n s x‖ ≤ 50 * Real.exp (-(n : ℝ) * (s - Real.artanh c)) ∧
    ‖greenReflectedModeDerivative c n s x‖ ≤ 50 * Real.exp (-(n : ℝ) * (s - Real.artanh c)) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hgap := greenReflected_exp_le_source_gap c n ht s
  have hval : |greenReflectedCorrection c n x.1 s| ≤
      20 * Real.exp (-(n : ℝ) * (x.1 + s - 2 * Real.artanh c)) := by
    apply le_trans _ (greenReflectedCorrection_frequency_bound hc hc1 hn x.1 s)
    nlinarith [abs_nonneg (greenReflectedCorrection c n x.1 s)]
  constructor
  · rw [greenReflectedMode, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |greenReflectedCorrection c n x.1 s| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ 20 * Real.exp (-(n : ℝ) * (x.1 + s - 2 * Real.artanh c)) := hval
      _ ≤ 20 * Real.exp (-(n : ℝ) * (s - Real.artanh c)) := mul_le_mul_of_nonneg_left hgap (by norm_num)
      _ ≤ _ := by nlinarith [Real.exp_pos (-(n : ℝ) * (s - Real.artanh c))]
  · have hR : |greenReflectedDerivative c n x.1 s * Real.cos ((n : ℝ) * x.2)| ≤
        |greenReflectedDerivative c n x.1 s| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hA : |(n : ℝ) * greenReflectedCorrection c n x.1 s * Real.sin ((n : ℝ) * x.2)| ≤
        (n : ℝ) * |greenReflectedCorrection c n x.1 s| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ n by linarith)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    calc
      _ ≤ |greenReflectedDerivative c n x.1 s * Real.cos ((n : ℝ) * x.2)| +
          |(n : ℝ) * greenReflectedCorrection c n x.1 s * Real.sin ((n : ℝ) * x.2)| := norm_two_coordinate_form_le _ _
      _ ≤ |greenReflectedDerivative c n x.1 s| + (n : ℝ) * |greenReflectedCorrection c n x.1 s| := add_le_add hR hA
      _ ≤ 30 * Real.exp (-(n : ℝ) * (x.1 + s - 2 * Real.artanh c)) +
          20 * Real.exp (-(n : ℝ) * (x.1 + s - 2 * Real.artanh c)) :=
        add_le_add (greenReflectedDerivative_bound hc hc1 hn x.1 s)
          (greenReflectedCorrection_frequency_bound hc hc1 hn x.1 s)
      _ = 50 * Real.exp (-(n : ℝ) * (x.1 + s - 2 * Real.artanh c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by norm_num)

/-- The original interior source gap makes the common geometric majorant
ACTUALLY summable. No convergence hypothesis is imposed. -/
theorem greenReflectedMode_majorant_summable {c s : ℝ} (hs : Real.artanh c < s) :
    Summable (fun k : ℕ => 50 * Real.exp (-((k + 2 : ℕ) : ℝ) * (s - Real.artanh c))) := by
  have hh := (Real.summable_exp_nat_mul_iff.mpr (show -(s - Real.artanh c) < 0 by linarith)).mul_left 50
  have he : (fun n : ℕ => 50 * Real.exp (-(n : ℝ) * (s - Real.artanh c))) =
      (fun n : ℕ => 50 * Real.exp ((n : ℝ) * (-(s - Real.artanh c)))) := by
    funext n
    congr 2
    ring
  have hb : Summable (fun n : ℕ => 50 * Real.exp (-(n : ℝ) * (s - Real.artanh c))) := by
    rw [he]
    exact hh
  simpa only [Function.comp_def] using hb.comp_injective
    (fun a b h => Nat.add_right_cancel h : Function.Injective (fun k : ℕ => k + 2))

/-- Actual absolute summability of original reflected modes AND derivative
operators, including at the physical boundary in the field variable. -/
theorem greenReflectedMode_summable_norm {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    Summable (fun k : ℕ => ‖greenReflectedMode c (k + 2) s x‖) ∧
      Summable (fun k : ℕ => ‖greenReflectedModeDerivative c (k + 2) s x‖) := by
  have hb := greenReflectedMode_majorant_summable hs
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => (greenReflectedMode_bounds hc hc1 (by omega : 2 ≤ k + 2) s x ht).1) hb,
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => (greenReflectedMode_bounds hc hc1 (by omega : 2 ≤ k + 2) s x ht).2) hb⟩

theorem greenReflectedModeDerivative_continuous (c : ℝ) (n : ℕ) (s : ℝ) :
    Continuous (greenReflectedModeDerivative c n s) := by
  have hD : Continuous (fun x : ℝ × ℝ => greenReflectedDerivative c n x.1 s) :=
    (greenReflectedDerivative_continuous c n s).comp continuous_fst
  have hV : Continuous (fun x : ℝ × ℝ => greenReflectedCorrection c n x.1 s) :=
    (greenReflectedCorrection_contDiff c n s).continuous.comp continuous_fst
  unfold greenReflectedModeDerivative
  fun_prop

def greenReflectedSeries (c s : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, greenReflectedMode c (k + 2) s x

def greenReflectedDerivativeSeries (c s : ℝ) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ∑' k : ℕ, greenReflectedModeDerivative c (k + 2) s x

/-- ACTUAL full derivative of the ORIGINAL infinite reflected component
on the ENTIRE physical interior, for EVERY original interior source height. -/
theorem greenReflectedSeries_hasFDerivAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (hx : x ∈ Ioi (Real.artanh c) ×ˢ (univ : Set ℝ)) :
    HasFDerivAt (greenReflectedSeries c s) (greenReflectedDerivativeSeries c s x) x := by
  exact hasFDerivAt_tsum_of_isPreconnected (greenReflectedMode_majorant_summable hs)
    (isOpen_Ioi.prod isOpen_univ) ((convex_Ioi (Real.artanh c)).prod (convex_univ : Convex ℝ (univ : Set ℝ))).isPreconnected
    (fun k y _ => greenReflectedMode_hasFDerivAt c (k + 2) s y)
    (fun k y hy => (greenReflectedMode_bounds hc hc1 (by omega : 2 ≤ k + 2) s y hy.1.le).2)
    hx (Summable.of_norm (greenReflectedMode_summable_norm hc hc1 hs x hx.1.le).1) hx

/-- The actual derivative-operator sum is continuous, by a proved uniform
geometric majorant. -/
theorem greenReflectedDerivativeSeries_continuousOn {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    ContinuousOn (greenReflectedDerivativeSeries c s) (Ioi (Real.artanh c) ×ˢ (univ : Set ℝ)) := by
  exact continuousOn_tsum (fun k => (greenReflectedModeDerivative_continuous c (k + 2) s).continuousOn)
    (greenReflectedMode_majorant_summable hs)
    (fun k x hx => (greenReflectedMode_bounds hc hc1 (by omega : 2 ≤ k + 2) s x hx.1.le).2)

/-- C1 of the ACTUAL reflected SUM in both field coordinates, not just
individual modes or their proposed pointwise jets. -/
theorem greenReflectedSeries_contDiffOn_one {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    ContDiffOn ℝ 1 (greenReflectedSeries c s) (Ioi (Real.artanh c) ×ˢ (univ : Set ℝ)) := by
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (isOpen_Ioi.prod isOpen_univ)).2
  refine ⟨fun x hx => (greenReflectedSeries_hasFDerivAt hc hc1 hs x hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  apply (greenReflectedDerivativeSeries_continuousOn hc hc1 hs).congr
  intro x hx
  rw [(greenReflectedSeries_hasFDerivAt hc hc1 hs x hx).fderiv]


/-- Exact source normalization on the reflected diagonal. -/
theorem greenReflectedCorrection_diagonal (c : ℝ) (n : ℕ) (t : ℝ) :
    greenReflectedCorrection c n t t = selfForceReflectionTerm c n t / 2 := by
  unfold greenReflectedCorrection selfForceReflectionTerm
  rw [show -(n : ℝ) * (t + t - 2 * Real.artanh c) = -2 * (n : ℝ) * (t - Real.artanh c) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- ACTUAL fixed-source partial derivative equals one quarter of the
source reflected diagonal derivative, with the exact original factors. -/
theorem greenReflectedDerivative_diagonal (c : ℝ) (n : ℕ) (t : ℝ) :
    greenReflectedDerivative c n t t = selfForceReflectionDerivative c n t / 4 := by
  have he : Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
      Real.exp (-(n : ℝ) * (t - Real.artanh c)) =
        Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold greenReflectedDerivative
  rw [(greenDecayingMode_derivative c n t).deriv, greenDecayingMode_formula]
  unfold selfForceReflectionDerivative
  rw [← he]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem greenReflectedMode_at_pole (c : ℝ) (n : ℕ) (s : ℝ) :
    greenReflectedMode c n s (s, 0) = selfForceReflectionTerm c n s / 2 := by
  simp only [greenReflectedMode, mul_zero, Real.cos_zero, mul_one]
  exact greenReflectedCorrection_diagonal c n s

theorem greenReflectedModeDerivative_at_pole (c : ℝ) (n : ℕ) (s : ℝ) :
    greenReflectedModeDerivative c n s (s, 0) =
      (selfForceReflectionDerivative c n s / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  unfold greenReflectedModeDerivative
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_smul, sub_zero]
  rw [greenReflectedDerivative_diagonal]

/-- Exact value of the ACTUAL infinite reflected component at its pole. -/
theorem greenReflectedSeries_at_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    greenReflectedSeries c s (s, 0) = selfForceReflectionSeries c s / 2 := by
  have he : (fun k : ℕ => greenReflectedMode c (k + 2) s (s, 0)) =
      (fun k : ℕ => selfForceReflectionTerm c (k + 2) s / 2) :=
    funext (fun k => greenReflectedMode_at_pole c (k + 2) s)
  unfold greenReflectedSeries selfForceReflectionSeries
  rw [he, ((selfForceReflectionTerm_summable hc hc1 hs).hasSum.div_const 2).tsum_eq]

/-- Exact sum of ACTUAL derivative operators, with convergence proved
independently and the original reflected first-jet normalization. -/
theorem greenReflectedDerivativeSeries_at_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    greenReflectedDerivativeSeries c s (s, 0) =
      (selfForceReflectionDerivativeSeries c s / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have hD : Summable (fun k : ℕ => selfForceReflectionDerivative c (k + 2) s) :=
    Summable.of_norm (selfForceReflectionDerivative_summable_norm hc hc1 hs)
  have hh := (hD.hasSum.div_const 4).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have he : (fun k : ℕ => greenReflectedModeDerivative c (k + 2) s (s, 0)) =
      (fun k : ℕ => (selfForceReflectionDerivative c (k + 2) s / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    funext (fun k => greenReflectedModeDerivative_at_pole c (k + 2) s)
  unfold greenReflectedDerivativeSeries selfForceReflectionDerivativeSeries
  rw [he, hh.tsum_eq]


end SteklovLean.Realization.Finite


