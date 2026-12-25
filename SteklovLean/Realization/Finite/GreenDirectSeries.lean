module

public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Finite.GreenDirectRemainder
public import SteklovLean.Realization.Finite.SelfForceDiagonal

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual direct source remainder with its original angular cosine. -/
def greenDirectMode (n : ℕ) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  greenDirectRemainder n x.1 s * Real.cos ((n : ℝ) * x.2)

def greenDirectModeDerivative (n : ℕ) (s : ℝ) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (greenDirectDerivative n x.1 s * Real.cos ((n : ℝ) * x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ((n : ℝ) * greenDirectRemainder n x.1 s * Real.sin ((n : ℝ) * x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Actual two-variable differentiation on the WHOLE coordinate plane,
including the pole's radial line. -/
theorem greenDirectMode_hasFDerivAt (n : ℕ) (s : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (greenDirectMode n s) (greenDirectModeDerivative n s x) x := by
  have hA := (greenDirectRemainder_hasDerivAt n s x.1).comp_hasFDerivAt x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hC := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul (n : ℝ)).cos
  have hProd : HasFDerivAt (greenDirectMode n s)
      (greenDirectRemainder n x.1 s • (-Real.sin ((n : ℝ) * x.2) • ((n : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        Real.cos ((n : ℝ) * x.2) • (greenDirectDerivative n x.1 s • ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
    convert hA.mul hC using 1 <;> rfl
  apply hProd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  change greenDirectRemainder n x.1 s * (-Real.sin ((n : ℝ) * x.2) * ((n : ℝ) * y.2)) +
      Real.cos ((n : ℝ) * x.2) * (greenDirectDerivative n x.1 s * y.1) =
    (greenDirectDerivative n x.1 s * Real.cos ((n : ℝ) * x.2)) * y.1 -
      ((n : ℝ) * greenDirectRemainder n x.1 s * Real.sin ((n : ℝ) * x.2)) * y.2
  ring

/-- The actual coordinate projections have norm at most one, with the
original product norm; no unproved equivalence of gradient norms is used. -/
theorem norm_two_coordinate_form_le (a b : ℝ) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
  calc
    _ ≤ ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ‖ + ‖b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_sub_le _ _
    _ = |a| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ + |b| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_right (abs_nonneg a) (ContinuousLinearMap.norm_fst_le ..))
      (mul_le_of_le_one_right (abs_nonneg b) (ContinuousLinearMap.norm_snd_le ..))

theorem greenDirectMode_bound {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (x : ℝ × ℝ) :
    ‖greenDirectMode n s x‖ ≤ 3 / (n : ℝ) ^ 3 := by
  rw [Real.norm_eq_abs, greenDirectMode, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (greenDirectRemainder_bound hn x.1 s)

/-- A global summable majorant for the ACTUAL full Frechet derivative,
covering radial and angular changes simultaneously through the pole. -/
theorem greenDirectModeDerivative_bound {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (x : ℝ × ℝ) :
    ‖greenDirectModeDerivative n s x‖ ≤ 6 / (n : ℝ) ^ 2 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) ≤ n := by linarith
  have hR : |greenDirectDerivative n x.1 s * Real.cos ((n : ℝ) * x.2)| ≤
      |greenDirectDerivative n x.1 s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hA : |(n : ℝ) * greenDirectRemainder n x.1 s * Real.sin ((n : ℝ) * x.2)| ≤
      (n : ℝ) * |greenDirectRemainder n x.1 s| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hnp]
    exact mul_le_of_le_one_right (mul_nonneg hnp (abs_nonneg _)) (Real.abs_sin_le_one _)
  calc
    _ ≤ |greenDirectDerivative n x.1 s * Real.cos ((n : ℝ) * x.2)| +
        |(n : ℝ) * greenDirectRemainder n x.1 s * Real.sin ((n : ℝ) * x.2)| := norm_two_coordinate_form_le _ _
    _ ≤ |greenDirectDerivative n x.1 s| + (n : ℝ) * |greenDirectRemainder n x.1 s| := add_le_add hR hA
    _ ≤ 3 / (n : ℝ) ^ 2 + 3 / (n : ℝ) ^ 2 :=
      add_le_add (greenDirectDerivative_bound hn x.1 s) (greenDirectRemainder_frequency_bound hn x.1 s)
    _ = _ := by ring

/-- Continuity of the ACTUAL two-variable derivative of each mode,
including its common left/right value on the source line. -/
theorem greenDirectModeDerivative_continuous (n : ℕ) (s : ℝ) :
    Continuous (greenDirectModeDerivative n s) := by
  have hD : Continuous (fun x : ℝ × ℝ => greenDirectDerivative n x.1 s) :=
    (greenDirectDerivative_continuous n s).comp continuous_fst
  have hV : Continuous (fun x : ℝ × ℝ => greenDirectRemainder n x.1 s) :=
    (greenDirectRemainder_contDiff_one n s).continuous.comp continuous_fst
  unfold greenDirectModeDerivative
  fun_prop

/-- Actual absolute convergence of the original direct-remainder mode
series at EVERY coordinate pair, not a chosen basepoint assumption. -/
theorem greenDirectMode_summable_norm (s : ℝ) (x : ℝ × ℝ) :
    Summable (fun k : ℕ => ‖greenDirectMode (k + 2) s x‖) := by
  have hg : Summable (fun n : ℕ => 3 / (n : ℝ) ^ 3) := by
    simpa only [mul_one_div] using ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left 3)
  have hs : Summable (fun k : ℕ => 3 / ((k + 2 : ℕ) : ℝ) ^ 3) := by
    simpa only [Function.comp_def] using hg.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun k : ℕ => k + 2))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => greenDirectMode_bound (by omega : 2 ≤ k + 2) s x) hs

/-- Explicit summability of the global derivative majorant. -/
theorem greenDirectModeDerivative_majorant_summable :
    Summable (fun k : ℕ => 6 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
  have hg : Summable (fun n : ℕ => 6 / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 6)
  simpa only [Function.comp_def] using hg.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun k : ℕ => k + 2))

def greenDirectSeries (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, greenDirectMode (k + 2) s x

def greenDirectDerivativeSeries (s : ℝ) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ∑' k : ℕ, greenDirectModeDerivative (k + 2) s x

/-- ACTUAL differentiation of the ORIGINAL two-variable direct remainder
series on the WHOLE plane. Every convergence/derivative bound is proved. -/
theorem greenDirectSeries_hasFDerivAt (s : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (greenDirectSeries s) (greenDirectDerivativeSeries s x) x := by
  exact hasFDerivAt_tsum_of_isPreconnected greenDirectModeDerivative_majorant_summable isOpen_univ
    isPreconnected_univ (fun k y _ => greenDirectMode_hasFDerivAt (k + 2) s y)
    (fun k y _ => greenDirectModeDerivative_bound (by omega : 2 ≤ k + 2) s y)
    (Set.mem_univ x) (Summable.of_norm (greenDirectMode_summable_norm s x)) (Set.mem_univ x)

/-- The ACTUAL sum of original mode derivatives is continuous, by its
proved global summable majorant. -/
theorem greenDirectDerivativeSeries_continuous (s : ℝ) :
    Continuous (greenDirectDerivativeSeries s) := by
  apply continuousOn_univ.mp
  exact continuousOn_tsum (fun k => (greenDirectModeDerivative_continuous (k + 2) s).continuousOn)
    greenDirectModeDerivative_majorant_summable
    (fun k x _ => greenDirectModeDerivative_bound (by omega : 2 ≤ k + 2) s x)

/-- The ORIGINAL infinite direct-remainder component is C1 in BOTH field
coordinates (t,phi) for a fixed source height, including at the pole; this is regularity of the sum itself. -/
theorem greenDirectSeries_contDiff_one (s : ℝ) : ContDiff ℝ 1 (greenDirectSeries s) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (greenDirectSeries_hasFDerivAt s x).differentiableAt, ?_⟩
  have he : fderiv ℝ (greenDirectSeries s) = greenDirectDerivativeSeries s :=
    funext (fun x => (greenDirectSeries_hasFDerivAt s x).fderiv)
  rw [he]
  exact greenDirectDerivativeSeries_continuous s


/-- Exact original direct-mode value at the pole, with the actual sech²
potential coefficient and the source higher-mode denominator. -/
theorem greenDirectMode_at_pole (n : ℕ) (s : ℝ) :
    greenDirectMode n s (s, 0) =
      -radialSech s ^ 2 / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  have hp : 1 - radialW s ^ 2 = radialSech s ^ 2 := by nlinarith [radialSech_sq_add_radialW_sq s]
  unfold greenDirectMode greenDirectRemainder
  simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, min_self, max_self,
    Real.cos_zero, mul_one, zero_add, neg_one_mul, ← sq]
  rw [hp]

/-- Exact value of the ACTUAL infinite higher direct component, with
convergence and the source direct sum 1/4 already proved. -/
theorem greenDirectSeries_at_pole (s : ℝ) : greenDirectSeries s (s, 0) = -radialSech s ^ 2 / 8 := by
  have he : (fun k : ℕ => greenDirectMode (k + 2) s (s, 0)) =
      (fun k : ℕ => (-radialSech s ^ 2 / 2) *
        (1 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1)))) := by
    funext k
    rw [greenDirectMode_at_pole]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold greenDirectSeries
  rw [he, (selfForce_direct_hasSum.mul_left (-radialSech s ^ 2 / 2)).tsum_eq]
  ring

/-- The actual mode derivative at the pole has no angular component. -/
theorem greenDirectModeDerivative_at_pole (n : ℕ) (s : ℝ) :
    greenDirectModeDerivative n s (s, 0) =
      (radialSech s ^ 2 * radialW s / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have hp : 1 - radialW s ^ 2 = radialSech s ^ 2 := by nlinarith [radialSech_sq_add_radialW_sq s]
  unfold greenDirectModeDerivative greenDirectDerivative
  simp only [le_refl, ite_true, sub_self, abs_zero, mul_zero, zero_add, Real.exp_zero,
    Real.cos_zero, Real.sin_zero, mul_one, one_mul, zero_smul, sub_zero]
  rw [hp]
  congr 1
  ring

/-- Actual sum of original derivative operators at the pole. Its scalar
coefficient uses the PROVED source direct sum, not a formal gradient sum. -/
theorem greenDirectDerivativeSeries_at_pole (s : ℝ) :
    greenDirectDerivativeSeries s (s, 0) =
      (radialSech s ^ 2 * radialW s / 8) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have he : (fun k : ℕ => greenDirectModeDerivative (k + 2) s (s, 0)) =
      (fun k : ℕ => ((radialSech s ^ 2 * radialW s / 2) *
        (1 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1)))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    funext k
    rw [greenDirectModeDerivative_at_pole]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hh := (selfForce_direct_hasSum.mul_left (radialSech s ^ 2 * radialW s / 2)).smul_const
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  unfold greenDirectDerivativeSeries
  rw [he, hh.tsum_eq]
  congr 1
  ring

/-- Genuine two-variable first jet of the ACTUAL infinite higher direct
remainder at its pole. Uniform derivative control justifies the exchange. -/
theorem greenDirectSeries_hasFDerivAt_pole (s : ℝ) :
    HasFDerivAt (greenDirectSeries s)
      ((radialSech s ^ 2 * radialW s / 8) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  have hh := greenDirectSeries_hasFDerivAt s (s, 0)
  rw [greenDirectDerivativeSeries_at_pole] at hh
  exact hh


end SteklovLean.Realization.Finite


