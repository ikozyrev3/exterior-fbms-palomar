module

public import Mathlib.Analysis.Distribution.TestFunction
public import SteklovLean.Realization.Finite.RobinGreenFirstKernel
public import SteklovLean.Realization.Finite.RobinGreenSmoothModes
public import SteklovLean.Realization.Finite.RobinGreenUniformEstimate

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Exact normalization of the exceptional decaying hyperbolic solution. -/
theorem exp_neg_mul_one_add_radialW (t : ℝ) :
    Real.exp (-t) * (1 + radialW t) = radialSech t := by
  unfold radialW radialSech
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

theorem greenDecayingMode_one_eq_sech (c t : ℝ) :
    greenDecayingMode c 1 t = Real.exp (Real.artanh c) * radialSech t := by
  rw [greenDecayingMode_formula]
  simp only [Nat.cast_one, neg_one_mul]
  rw [show -(t - Real.artanh c) = Real.artanh c + -t by ring, Real.exp_add,
    mul_assoc, exp_neg_mul_one_add_radialW]

/-- Source identity hc*exp(t0)=1+c, proved from the genuine boundary values. -/
theorem sqrt_mul_exp_artanh {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Real.sqrt (1 - c ^ 2) * Real.exp (Real.artanh c) = 1 + c := by
  have h := exp_neg_mul_one_add_radialW (Real.artanh c)
  rw [radialW_boundary hc hc1, radialSech_boundary hc hc1] at h
  calc
    _ = (Real.exp (-Real.artanh c) * (1 + c)) * Real.exp (Real.artanh c) := by rw [h]
    _ = (1 + c) * (Real.exp (-Real.artanh c) * Real.exp (Real.artanh c)) := by ring
    _ = 1 + c := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Actual exceptional source coefficient on the entire real diagonal.
No diagonal formula or regular-part derivative is a hypothesis. -/
theorem greenFirstKernel_diagonal {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    2 * greenFirstKernel c t t =
      -radialW t - (t - Real.artanh c + c⁻¹) * radialSech t ^ 2 := by
  have hp : greenFirstRobin c t * greenDecayingMode c 1 t =
      (1 + c) * (radialSech t ^ 2 + c * ((t - Real.artanh c) * radialSech t ^ 2 + radialW t)) := by
    calc
      _ = (Real.sqrt (1 - c ^ 2) * Real.exp (Real.artanh c)) *
          (radialSech t ^ 2 + c * ((t - Real.artanh c) * radialSech t ^ 2 +
            radialSech t * Real.sinh t)) := by
        rw [greenFirstRobin, firstModeGrowing, greenDecayingMode_one_eq_sech]
        ring
      _ = _ := by rw [sqrt_mul_exp_artanh hc hc1, radialSech_mul_sinh]
  rw [greenFirstKernel_left c le_rfl, hp, greenModeNu_one]
  have hcne := hc.ne'
  have hcp : 1 + c ≠ 0 := by linarith
  field_simp
  ring


/-- The actual exceptional diagonal is smooth; this is derived from its
original product, not assumed from a proposed diagonal regularization. -/
theorem greenFirstKernel_diagonal_contDiff (c : ℝ) :
    ContDiff ℝ ∞ (fun t => greenFirstKernel c t t) := by
  have he : (fun t => greenFirstKernel c t t) =
      (fun t => greenFirstRobin c t * greenDecayingMode c 1 t / (-greenModeNu c 1)) := by
    funext t
    exact greenFirstKernel_left c le_rfl
  rw [he]
  exact ((greenFirstRobin_contDiff c).mul (greenDecayingMode_contDiff c 1)).div_const _

/-- Literal reflected summand in the source definition of R1, indexed by
its ACTUAL frequency n (the source sum starts at n=2). -/
def selfForceReflectionTerm (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  greenModeReflection c n * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) *
    ((n : ℝ) + radialW t) ^ 2 / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

/-- Literal source R1. Its reflection series is used only at t>t0;
convergence and first-jet assertions remain separate proof obligations. -/
def selfForceR1 (c t : ℝ) : ℝ :=
  2 * greenFirstKernel c t t + 1 - radialSech t ^ 2 / 4 -
    ∑' k : ℕ, selfForceReflectionTerm c (k + 2) t


/-- The direct hyperbolic amplitude on the diagonal is exactly sech². -/
theorem radialSech_sq_add_radialW_sq (t : ℝ) : radialSech t ^ 2 + radialW t ^ 2 = 1 := by
  have h := radialW_potential t
  unfold radialSech
  field_simp at h ⊢
  nlinarith


/-- Exact finite telescoping identity underlying the source constant 1/4. -/
theorem selfForce_direct_partial_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) =
      1 / 4 - 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (N : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hs : ((N : ℝ) + 2) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring

/-- Actual convergence, not a formal telescoping assignment, of the
positive direct diagonal series from frequency two onwards. -/
theorem selfForce_direct_hasSum :
    HasSum (fun k : ℕ => 1 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))) (1 / 4 : ℝ) := by
  have h1 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      h1.comp (tendsto_add_atTop_nat 1)
  have htail : Tendsto (fun N : ℕ => 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)))
      atTop (𝓝 (0 : ℝ)) := by
    have hh := (h1.mul h2).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at hh
    convert hh using 1
    funext N
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  have hbase : Tendsto (fun _ : ℕ => (1 / 4 : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) := tendsto_const_nhds
  have hl := hbase.sub htail
  simp only [sub_zero] at hl
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => ?_) (1 / 4 : ℝ)).mpr
  · simpa only [selfForce_direct_partial_sum] using hl
  · have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hs : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) hs.le)


/-- A genuine exponential majorant for the source reflected summand,
uniform in frequency and height; it becomes summable strictly inside. -/
theorem selfForceReflectionTerm_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    |selfForceReflectionTerm c n t| ≤ 20 * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := mul_pos hnpos (by nlinarith)
  have hdenlow : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
    have h := mul_nonneg (show (0 : ℝ) ≤ n by linarith) (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith)
    have hh : (n : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh hnpos.le]
  have hk : |greenModeReflection c n| ≤ 5 := by
    have h8 : 8 / (n : ℝ) ≤ 4 := (div_le_iff₀ hnpos).mpr (by linarith)
    calc
      _ = |(greenModeReflection c n - 1) + 1| := by congr 1; ring
      _ ≤ |greenModeReflection c n - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ 5 := by rw [abs_one]; linarith [greenModeReflection_bound hc hc1 hn]
  have hprod : |((n : ℝ) + radialW t) ^ 2| ≤ 4 * (n : ℝ) ^ 2 := by
    simpa only [← sq] using greenModeProduct_bound hnreal (radialW_abs_le_one t) (radialW_abs_le_one t)
  have he : 0 ≤ Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) := (Real.exp_pos _).le
  unfold selfForceReflectionTerm
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ 5 * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) * (4 * (n : ℝ) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk he) hprod (abs_nonneg _) (mul_nonneg (by norm_num) he)
    _ = (20 * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c))) * (n : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdenlow (mul_nonneg (by norm_num) he)

/-- Actual absolute convergence of the EXACT source reflection series
at every interior height, without a summability hypothesis. -/
theorem selfForceReflectionTerm_summable_norm {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : Real.artanh c < t) :
    Summable (fun k : ℕ => ‖selfForceReflectionTerm c (k + 2) t‖) := by
  have he : Summable (fun n : ℕ => 20 * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c))) := by
    have hh := (Real.summable_exp_nat_mul_iff.mpr
      (show -2 * (t - Real.artanh c) < 0 by linarith)).mul_left 20
    have heq : (fun n : ℕ => 20 * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c))) =
        (fun n : ℕ => 20 * Real.exp ((n : ℝ) * (-2 * (t - Real.artanh c)))) := by
      funext n
      congr 2
      ring
    rw [heq]
    exact hh
  have hs := he.comp_injective (show Function.Injective (fun k : ℕ => k + 2) from
    fun a b h => Nat.add_right_cancel h)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    simpa only [Function.comp_def, Real.norm_eq_abs] using selfForceReflectionTerm_bound hc hc1 (by omega : 2 ≤ k + 2) t) hs

/-- The literal R1 series therefore denotes a convergent source quantity
at every interior height. -/
theorem selfForceReflectionTerm_summable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : Real.artanh c < t) :
    Summable (fun k : ℕ => selfForceReflectionTerm c (k + 2) t) :=
  Summable.of_norm (selfForceReflectionTerm_summable_norm hc hc1 ht)


end SteklovLean.Realization.Finite


