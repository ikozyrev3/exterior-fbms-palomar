module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.CylinderGreenField
public import SteklovLean.Realization.Finite.GreenDirectSeries

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- First literal complex summed expression in the proof of kernellimit. -/
def greenDirectLogMoment (v : ℂ) : ℂ :=
  (1 - v / 2 - 1 / (2 * v)) * Complex.log (1 - v) + 3 * v / 4 - 1 / 2

/-- Second literal complex summed expression in the proof of kernellimit. -/
def greenDirectResolventMoment (v : ℂ) : ℂ :=
  ((v⁻¹ - v) * Complex.log (1 - v) + 1 + v / 2) / 2

/-- Actual Taylor-logarithm tails, with every finite removed mode explicit. -/
theorem complex_log_power_tail {v : ℂ} (hv : ‖v‖ < 1) (j : ℕ) :
    HasSum (fun k : ℕ => v ^ (k + j + 1) / (((k + j + 1 : ℕ) : ℂ)))
      (-Complex.log (1 - v) - ∑ i ∈ Finset.range j, v ^ (i + 1) / (((i + 1 : ℕ) : ℂ))) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (hasSum_nat_add_iff' j).mpr (Complex.hasSum_taylorSeries_neg_log' hv)

/-- Three genuinely convergent shifted logarithmic series needed by the
source partial fractions; no moment identity is assumed. -/
theorem complex_log_three_shifted_series {v : ℂ} (hv : ‖v‖ < 1) (hv0 : v ≠ 0) :
    HasSum (fun k : ℕ => v ^ (k + 2) / (((k + 1 : ℕ) : ℂ))) (-v * Complex.log (1 - v)) ∧
    HasSum (fun k : ℕ => v ^ (k + 2) / (((k + 2 : ℕ) : ℂ))) (-Complex.log (1 - v) - v) ∧
    HasSum (fun k : ℕ => v ^ (k + 2) / (((k + 3 : ℕ) : ℂ)))
      ((-Complex.log (1 - v) - v - v ^ 2 / 2) / v) := by
  have hlog := Complex.hasSum_taylorSeries_neg_log' hv
  have hminus : HasSum (fun k : ℕ => v ^ (k + 2) / (((k + 1 : ℕ) : ℂ))) (-v * Complex.log (1 - v)) := by
    convert hlog.mul_left v using 1 <;> first | rfl |
      (funext k; rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; push_cast; ring) | ring
  have hzero : HasSum (fun k : ℕ => v ^ (k + 2) / (((k + 2 : ℕ) : ℂ))) (-Complex.log (1 - v) - v) := by
    simpa [Nat.add_assoc, add_assoc] using complex_log_power_tail hv 1
  have htail : HasSum (fun k : ℕ => v ^ (k + 3) / (((k + 3 : ℕ) : ℂ)))
      (-Complex.log (1 - v) - v - v ^ 2 / 2) := by
    convert complex_log_power_tail hv 2 using 1 <;> first | rfl | (norm_num [Finset.sum_range_succ]; ring)
  have hplus : HasSum (fun k : ℕ => v ^ (k + 2) / (((k + 3 : ℕ) : ℂ)))
      ((-Complex.log (1 - v) - v - v ^ 2 / 2) / v) := by
    convert htail.div_const v using 1 <;> first | rfl |
      (funext k; rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; field_simp [hv0]; simp only [pow_add, pow_one]; ring)
  exact ⟨hminus,hzero,hplus⟩

/-- FIRST source summed formula, proved as an actual convergent complex
series on the punctured open unit disk. Its boundary is handled separately. -/
theorem hasSum_greenDirectLogMoment {v : ℂ} (hv : ‖v‖ < 1) (hv0 : v ≠ 0) :
    HasSum (fun k : ℕ => v ^ (k + 2) /
      ((((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1))) (greenDirectLogMoment v) := by
  obtain ⟨hminus,hzero,hplus⟩ := complex_log_three_shifted_series hv hv0
  have hh := ((hminus.div_const 2).add (hplus.div_const 2)).sub hzero
  have hterm (k : ℕ) : (v ^ (k + 2) / (((k + 1 : ℕ) : ℂ))) / 2 +
      (v ^ (k + 2) / (((k + 3 : ℕ) : ℂ))) / 2 - v ^ (k + 2) / (((k + 2 : ℕ) : ℂ)) =
      v ^ (k + 2) / ((((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1)) := by
    have h1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have h2 : (((k + 2 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    have h3 : (((k + 3 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (by omega : k + 3 ≠ 0)
    have he : (((k + 2 : ℕ) : ℂ)) ^ 2 - 1 = (((k + 1 : ℕ) : ℂ)) * (((k + 3 : ℕ) : ℂ)) := by push_cast; ring
    rw [he]
    field_simp [h1,h2,h3]
    push_cast
    ring
  have hvalue : (-v * Complex.log (1 - v)) / 2 +
      ((-Complex.log (1 - v) - v - v ^ 2 / 2) / v) / 2 - (-Complex.log (1 - v) - v) =
      greenDirectLogMoment v := by unfold greenDirectLogMoment; field_simp [hv0]; ring
  rw [hvalue, funext hterm] at hh
  exact hh

/-- SECOND source summed formula, with actual convergence and every
shifted exceptional low mode accounted for. -/
theorem hasSum_greenDirectResolventMoment {v : ℂ} (hv : ‖v‖ < 1) (hv0 : v ≠ 0) :
    HasSum (fun k : ℕ => v ^ (k + 2) / (((((k + 2 : ℕ) : ℂ)) ^ 2 - 1)))
      (greenDirectResolventMoment v) := by
  obtain ⟨hminus,hzero,hplus⟩ := complex_log_three_shifted_series hv hv0
  have hh := (hminus.sub hplus).div_const 2
  have hterm (k : ℕ) : (v ^ (k + 2) / (((k + 1 : ℕ) : ℂ)) -
      v ^ (k + 2) / (((k + 3 : ℕ) : ℂ))) / 2 =
      v ^ (k + 2) / (((((k + 2 : ℕ) : ℂ)) ^ 2 - 1)) := by
    have h1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have h3 : (((k + 3 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (by omega : k + 3 ≠ 0)
    have he : (((k + 2 : ℕ) : ℂ)) ^ 2 - 1 = (((k + 1 : ℕ) : ℂ)) * (((k + 3 : ℕ) : ℂ)) := by push_cast; ring
    rw [he]
    field_simp [h1,h3]
    push_cast
    ring
  have hvalue : ((-v * Complex.log (1 - v)) -
      ((-Complex.log (1 - v) - v - v ^ 2 / 2) / v)) / 2 = greenDirectResolventMoment v := by
    unfold greenDirectResolventMoment
    field_simp [hv0]
    ring
  rw [hvalue, funext hterm] at hh
  exact hh


/-- The original logarithm stays on its genuine smooth branch on the
closed unit disk off v=1, including all admissible undamped phases. -/
theorem one_sub_mem_slitPlane_of_norm_le_one {v : ℂ} (hv : ‖v‖ ≤ 1) (hv1 : v ≠ 1) :
    1 - v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : v.im = 0
  · left
    have hr : v.re ≤ 1 := (Complex.re_le_norm v).trans hv
    have hrne : v.re ≠ 1 := by
      intro hh
      apply hv1
      apply Complex.ext <;> simp [hh,hi]
    simp only [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr (lt_of_le_of_ne hr hrne)
  · right
    simpa using hi

/-- Genuine complex C-infinity regularity of the first summed expression
on its actual logarithmic branch, rather than formal differentiated coefficients. -/
theorem greenDirectLogMoment_contDiffAt {v : ℂ} (hv0 : v ≠ 0)
    (hvlog : 1 - v ∈ Complex.slitPlane) : ContDiffAt ℂ ∞ greenDirectLogMoment v := by
  have hL : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.log (1 - z)) v :=
    (Complex.contDiffAt_log hvlog).comp v (contDiffAt_const.sub contDiffAt_id)
  have hI : ContDiffAt ℂ ∞ (fun z : ℂ => (1 : ℂ) / (2 * z)) v :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) hv0)
  exact ((((contDiffAt_const.sub (contDiffAt_id.div_const 2)).sub hI).mul hL).add
    ((contDiffAt_const.mul contDiffAt_id).div_const 4)).sub contDiffAt_const

/-- Genuine complex C-infinity regularity of the second summed expression. -/
theorem greenDirectResolventMoment_contDiffAt {v : ℂ} (hv0 : v ≠ 0)
    (hvlog : 1 - v ∈ Complex.slitPlane) : ContDiffAt ℂ ∞ greenDirectResolventMoment v := by
  have hL : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.log (1 - z)) v :=
    (Complex.contDiffAt_log hvlog).comp v (contDiffAt_const.sub contDiffAt_id)
  exact (((((contDiffAt_id.inv hv0).sub contDiffAt_id).mul hL).add contDiffAt_const).add
    (contDiffAt_id.div_const 2)).div_const 2

/-- A general absolutely summable power series is continuous on the
CLOSED unit disk, including its boundary, by a proved common majorant. -/
theorem shiftedPowerSeries_continuousOn_closedUnitDisk (a : ℕ → ℂ)
    (ha : Summable (fun k => ‖a k‖)) :
    ContinuousOn (fun v : ℂ => ∑' k : ℕ, a k * v ^ (k + 2)) {v : ℂ | ‖v‖ ≤ 1} := by
  apply continuousOn_tsum (fun k => (continuous_const.mul (continuous_id.pow _)).continuousOn) ha
  intro k v hv
  change ‖a k * v ^ (k + 2)‖ ≤ ‖a k‖
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg v) hv)

/-- The original two partial-fraction coefficient sequences are genuinely
absolutely summable, before any boundary value is identified. -/
theorem greenDirectMoment_coefficients_summable :
    Summable (fun k : ℕ => ‖(1 : ℂ) / ((((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1))‖) ∧
    Summable (fun k : ℕ => ‖(1 : ℂ) / (((((k + 2 : ℕ) : ℂ)) ^ 2 - 1))‖) := by
  have hb : Summable (fun k : ℕ => 2 / (((k + 2 : ℕ) : ℝ)) ^ 2) := by
    have hh := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
    simpa only [mul_one_div, Function.comp_def] using hh.comp_injective
      (show Function.Injective (fun k : ℕ => k + 2) from fun i j h => Nat.add_right_cancel h)
  have hbound (k : ℕ) :
      ‖(1 : ℂ) / ((((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1))‖ ≤ 2 / (((k + 2 : ℕ) : ℝ)) ^ 2 ∧
      ‖(1 : ℂ) / (((((k + 2 : ℕ) : ℂ)) ^ 2 - 1))‖ ≤ 2 / (((k + 2 : ℕ) : ℝ)) ^ 2 := by
    let n := k + 2
    have hn : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (by omega : 2 ≤ k + 2)
    have hp : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hnorm : ‖((n : ℂ) ^ 2 - 1)‖ = (n : ℝ) ^ 2 - 1 := by
      rw [show (n : ℂ) ^ 2 - 1 = (((n : ℝ) ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    have hsq : 0 < (n : ℝ) ^ 2 := by positivity
    have hB : 1 / ((n : ℝ) ^ 2 - 1) ≤ 2 / (n : ℝ) ^ 2 :=
      (div_le_div_iff₀ hp hsq).mpr (by nlinarith)
    change ‖(1 : ℂ) / ((n : ℂ) * ((n : ℂ) ^ 2 - 1))‖ ≤ _ ∧ ‖(1 : ℂ) / ((n : ℂ) ^ 2 - 1)‖ ≤ _
    constructor
    · rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, hnorm]
      exact (div_le_div_of_nonneg_left (by norm_num) hp (by nlinarith)).trans hB
    · rw [norm_div, norm_one, hnorm]
      exact hB
  exact ⟨Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => (hbound k).1) hb,
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => (hbound k).2) hb⟩


/-- A proved continuous closed-disk extension of any absolutely summable
shifted power series identifies its actual boundary sum. -/
theorem shiftedPowerSeries_boundary_hasSum (a : ℕ → ℂ) (ha : Summable (fun k => ‖a k‖))
    (F : ℂ → ℂ) {v : ℂ} (hv : ‖v‖ = 1) (hF : ContinuousAt F v)
    (hformula : ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → HasSum (fun k => a k * z ^ (k + 2)) (F z)) :
    HasSum (fun k => a k * v ^ (k + 2)) (F v) := by
  let S := fun z : ℂ => ∑' k : ℕ, a k * z ^ (k + 2)
  have hS := shiftedPowerSeries_continuousOn_closedUnitDisk a ha
  have hpath : Continuous (fun r : ℝ => (r : ℂ) * v) := by fun_prop
  have hlim : Tendsto (fun r : ℝ => (r : ℂ) * v) (𝓝[<] (1 : ℝ)) (𝓝 v) := by
    simpa using (hpath.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (show 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
  have hwithin : Tendsto (fun r : ℝ => (r : ℂ) * v) (𝓝[<] (1 : ℝ))
      (𝓝[{z : ℂ | ‖z‖ ≤ 1}] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hlim, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    change ‖(r : ℂ) * v‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, hv, mul_one]
    exact hr.2.le
  have hSlim : Tendsto (fun r : ℝ => S ((r : ℂ) * v)) (𝓝[<] (1 : ℝ)) (𝓝 (S v)) :=
    (hS v (by simpa [hv])).tendsto.comp hwithin
  have hFlim := hF.tendsto.comp hlim
  have hevent : (fun r : ℝ => S ((r : ℂ) * v)) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun r : ℝ => F ((r : ℂ) * v)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hnorm : ‖(r : ℂ) * v‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, hv, mul_one]
    have hne : (r : ℂ) * v ≠ 0 := by
      intro hh
      have hz : ‖(r : ℂ) * v‖ = 0 := by rw [hh,norm_zero]
      have hr0 := hr.1
      linarith
    exact (hformula _ (by rw [hnorm]; exact hr.2) hne).tsum_eq
  have heq : S v = F v := tendsto_nhds_unique (hSlim.congr' hevent) hFlim
  have hsum : Summable (fun k => a k * v ^ (k + 2)) := by
    apply Summable.of_norm_bounded ha
    intro k
    rw [norm_mul, norm_pow, hv, one_pow, mul_one]
  exact hsum.hasSum_iff.mpr heq

/-- FIRST exact source formula on the UNIT CIRCLE away from v=1.
This boundary is the equal-height case in the original two-point problem. -/
theorem hasSum_greenDirectLogMoment_boundary {v : ℂ} (hv : ‖v‖ = 1) (hv1 : v ≠ 1) :
    HasSum (fun k : ℕ => v ^ (k + 2) /
      ((((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1))) (greenDirectLogMoment v) := by
  have hv0 : v ≠ 0 := by intro hh; simpa [hh] using hv
  have hF := (greenDirectLogMoment_contDiffAt hv0 (one_sub_mem_slitPlane_of_norm_le_one hv.le hv1)).continuousAt
  have hh := shiftedPowerSeries_boundary_hasSum
    (fun k : ℕ => (1 : ℂ) / ((((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1)))
    greenDirectMoment_coefficients_summable.1 greenDirectLogMoment hv hF
    (fun z hz hz0 => by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hasSum_greenDirectLogMoment hz hz0)
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh

/-- SECOND exact source formula on the UNIT CIRCLE away from v=1,
proved by actual absolute convergence and boundary continuity. -/
theorem hasSum_greenDirectResolventMoment_boundary {v : ℂ} (hv : ‖v‖ = 1) (hv1 : v ≠ 1) :
    HasSum (fun k : ℕ => v ^ (k + 2) / (((((k + 2 : ℕ) : ℂ)) ^ 2 - 1)))
      (greenDirectResolventMoment v) := by
  have hv0 : v ≠ 0 := by intro hh; simpa [hh] using hv
  have hF := (greenDirectResolventMoment_contDiffAt hv0 (one_sub_mem_slitPlane_of_norm_le_one hv.le hv1)).continuousAt
  have hh := shiftedPowerSeries_boundary_hasSum
    (fun k : ℕ => (1 : ℂ) / (((((k + 2 : ℕ) : ℂ)) ^ 2 - 1)))
    greenDirectMoment_coefficients_summable.2 greenDirectResolventMoment hv hF
    (fun z hz hz0 => by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hasSum_greenDirectResolventMoment hz hz0)
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh


/-- FIRST literal source formula on its full punctured closed-disk domain. -/
theorem hasSum_greenDirectLogMoment_closed {v : ℂ} (hv : ‖v‖ ≤ 1) (hv0 : v ≠ 0) (hv1 : v ≠ 1) :
    HasSum (fun k : ℕ => v ^ (k + 2) /
      ((((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1))) (greenDirectLogMoment v) := by
  rcases lt_or_eq_of_le hv with h | h
  · exact hasSum_greenDirectLogMoment h hv0
  · exact hasSum_greenDirectLogMoment_boundary h hv1

/-- SECOND literal source formula on its full punctured closed-disk domain. -/
theorem hasSum_greenDirectResolventMoment_closed {v : ℂ} (hv : ‖v‖ ≤ 1) (hv0 : v ≠ 0) (hv1 : v ≠ 1) :
    HasSum (fun k : ℕ => v ^ (k + 2) / (((((k + 2 : ℕ) : ℂ)) ^ 2 - 1)))
      (greenDirectResolventMoment v) := by
  rcases lt_or_eq_of_le hv with h | h
  · exact hasSum_greenDirectResolventMoment h hv0
  · exact hasSum_greenDirectResolventMoment_boundary h hv1

/-- The original radial phase belongs to the exact moment domain,
including zero damping at every original admissible angular phase. -/
theorem greenDirectPhase_domain {h phi : ℝ} (hh : 0 ≤ h)
    (hregular : h ≠ 0 ∨ (phi : Real.Angle) ≠ 0) :
    let v : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)
    ‖v‖ ≤ 1 ∧ v ≠ 0 ∧ v ≠ 1 := by
  dsimp only
  have hn : ‖(Real.exp (-h) : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)‖ = Real.exp (-h) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨by rw [hn]; exact Real.exp_le_one_iff.mpr (by linarith), ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast Real.exp_ne_zero (-h)) (Complex.exp_ne_zero _)
  · rcases eq_or_lt_of_le hh with hzero | hpos
    · have hphase : (phi : Real.Angle) ≠ 0 := hregular.resolve_left (by simpa using hzero.symm)
      simpa [← hzero] using angle_coe_ne_zero_implies_phase_ne_one hphase
    · intro he
      exact dampedLogKernel_argument_ne_zero hpos phi (by rw [he]; ring)

/-- Real part of an original complex power divided by either of the
actual real frequency denominators. -/
theorem dampedPhase_power_div_re (h phi D : ℝ) (n : ℕ) :
    ((((Real.exp (-h) : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)) ^ n) / (D : ℂ)).re =
      Real.exp (-(n : ℝ) * h) * Real.cos ((n : ℝ) * phi) / D := by
  rw [Complex.div_ofReal_re, complex_radial_phase_pow_re, ← Real.exp_nat_mul]
  congr 2
  ring

/-- Both ORIGINAL real cosine moment series, with exact complex closed
forms and convergence also at zero damping off the angular diagonal. -/
theorem hasSum_greenDirectCosineMoments {h phi : ℝ} (hh : 0 ≤ h)
    (hregular : h ≠ 0 ∨ (phi : Real.Angle) ≠ 0) :
    let v : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)
    HasSum (fun k : ℕ => Real.exp (-(((k + 2 : ℕ) : ℝ)) * h) * Real.cos ((((k + 2 : ℕ) : ℝ)) * phi) /
      ((((k + 2 : ℕ) : ℝ)) * ((((k + 2 : ℕ) : ℝ)) ^ 2 - 1))) (greenDirectLogMoment v).re ∧
    HasSum (fun k : ℕ => Real.exp (-(((k + 2 : ℕ) : ℝ)) * h) * Real.cos ((((k + 2 : ℕ) : ℝ)) * phi) /
      (((((k + 2 : ℕ) : ℝ)) ^ 2 - 1))) (greenDirectResolventMoment v).re := by
  obtain ⟨hv,hv0,hv1⟩ := greenDirectPhase_domain hh hregular
  have hA := Complex.hasSum_re (hasSum_greenDirectLogMoment_closed hv hv0 hv1)
  have hB := Complex.hasSum_re (hasSum_greenDirectResolventMoment_closed hv hv0 hv1)
  constructor
  · convert hA using 1 <;> first | rfl |
      (funext k; rw [show (((k + 2 : ℕ) : ℂ)) * ((((k + 2 : ℕ) : ℂ)) ^ 2 - 1) =
        (((((k + 2 : ℕ) : ℝ)) * ((((k + 2 : ℕ) : ℝ)) ^ 2 - 1) : ℝ) : ℂ) by push_cast; rfl,
        dampedPhase_power_div_re])
  · convert hB using 1 <;> first | rfl |
      (funext k; rw [show (((k + 2 : ℕ) : ℂ)) ^ 2 - 1 =
        (((((k + 2 : ℕ) : ℝ)) ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
        dampedPhase_power_div_re])

/-- Exact summed form of the WHOLE ORIGINAL direct remainder, including
equal heights at distinct angles. This supplies the closed expressions
needed for higher derivatives beyond absolutely differentiable Fourier orders. -/
theorem greenDirectSeries_eq_logarithmic_moments (s : ℝ) (x : ℝ × ℝ)
    (hregular : x.1 ≠ s ∨ (x.2 : Real.Angle) ≠ 0) :
    let v : ℂ := (Real.exp (-|x.1 - s|) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)
    greenDirectSeries s x = -((radialW (max x.1 s) - radialW (min x.1 s)) *
      (greenDirectResolventMoment v).re + (1 - radialW x.1 * radialW s) * (greenDirectLogMoment v).re) / 2 := by
  have hreg : |x.1 - s| ≠ 0 ∨ (x.2 : Real.Angle) ≠ 0 :=
    hregular.imp_left (fun h => abs_ne_zero.mpr (sub_ne_zero.mpr h))
  obtain ⟨hA,hB⟩ := hasSum_greenDirectCosineMoments (abs_nonneg (x.1 - s)) hreg
  have hh := ((hB.mul_left (radialW (max x.1 s) - radialW (min x.1 s))).add
    (hA.mul_left (1 - radialW x.1 * radialW s))).neg.div_const 2
  have hterm (k : ℕ) :
      -( (radialW (max x.1 s) - radialW (min x.1 s)) *
        (Real.exp (-(((k + 2 : ℕ) : ℝ)) * |x.1 - s|) * Real.cos ((((k + 2 : ℕ) : ℝ)) * x.2) /
          (((((k + 2 : ℕ) : ℝ)) ^ 2 - 1))) +
        (1 - radialW x.1 * radialW s) *
        (Real.exp (-(((k + 2 : ℕ) : ℝ)) * |x.1 - s|) * Real.cos ((((k + 2 : ℕ) : ℝ)) * x.2) /
          ((((k + 2 : ℕ) : ℝ)) * ((((k + 2 : ℕ) : ℝ)) ^ 2 - 1)))) / 2 =
      greenDirectMode (k + 2) s x := by
    have hn : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hnne : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by linarith
    have hd : (((k + 2 : ℕ) : ℝ)) ^ 2 - 1 ≠ 0 := by nlinarith
    unfold greenDirectMode greenDirectRemainder
    field_simp [hnne,hd]
    ring
  rw [funext hterm] at hh
  exact hh.tsum_eq

end SteklovLean.Realization.Finite


