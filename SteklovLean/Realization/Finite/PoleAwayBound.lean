module

public import SteklovLean.Realization.Finite.GreenFirstModeCancellation
public import SteklovLean.Realization.Finite.GreenRemainderBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Chordal distance to zero on the actual angle quotient. -/
def angleChord (θ : Real.Angle) : ℝ :=
  ‖(1 : ℂ) - ((θ.cos : ℂ) + (θ.sin : ℂ) * Complex.I)‖

theorem angleChord_coe (φ : ℝ) :
    angleChord (φ : Real.Angle) = ‖(1 : ℂ) - Complex.exp ((φ : ℂ) * Complex.I)‖ := by
  simp only [angleChord, Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.exp_ofReal_mul_I]

theorem angleChord_continuous : Continuous angleChord := by
  unfold angleChord
  exact (continuous_const.sub ((Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const))).norm

theorem angleChord_zero : angleChord 0 = 0 := by
  simp [angleChord]

theorem angleChord_eq_zero_iff (θ : Real.Angle) : angleChord θ = 0 ↔ θ = 0 := by
  constructor
  · intro h
    have he : Complex.exp ((θ.toReal : ℂ) * Complex.I) = 1 := by
      have h' : ‖(1 : ℂ) - Complex.exp ((θ.toReal : ℂ) * Complex.I)‖ = 0 := by
        simpa only [← angleChord_coe, Real.Angle.coe_toReal] using h
      exact (sub_eq_zero.mp (norm_eq_zero.mp h')).symm
    by_contra hn
    exact angle_coe_ne_zero_implies_phase_ne_one (by simpa only [Real.Angle.coe_toReal] using hn) he
  · rintro rfl
    exact angleChord_zero

/-- A unit-circle chord controls the damped argument, even at zero damping. -/
theorem chord_le_two_mul_damped_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (u : ℂ) (hu : ‖u‖ = 1) :
    ‖(1 : ℂ) - u‖ ≤ 2 * ‖(1 : ℂ) - (r : ℂ) * u‖ := by
  have hru : ‖(r : ℂ) * u‖ = r := by simp [hu, abs_of_nonneg hr0]
  have hlo := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * u)
  simp only [norm_one, hru] at hlo
  have hdiff : ‖(r : ℂ) * u - u‖ = 1 - r := by
    rw [← sub_one_mul, norm_mul, hu, mul_one]
    norm_cast
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : r - 1 ≤ 0)]
    ring
  have htri := norm_sub_le ((1 : ℂ) - (r : ℂ) * u) (u - (r : ℂ) * u)
  have he : ((1 : ℂ) - (r : ℂ) * u) - (u - (r : ℂ) * u) = 1 - u := by ring
  rw [he, norm_sub_rev u, hdiff] at htri
  linarith

theorem dampedLogKernel_angular_bound {ε h : ℝ} (hε : 0 < ε) (hh : 0 ≤ h)
    (φ : ℝ) (hchord : ε ≤ angleChord (φ : Real.Angle)) :
    |dampedLogKernel h φ| ≤ |Real.log (ε / 2)| + |Real.log 2| := by
  let u := Complex.exp ((φ : ℂ) * Complex.I)
  let r := Real.exp (-h)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)
  have hlo : ε / 2 ≤ ‖(1 : ℂ) - (r : ℂ) * u‖ := by
    have h := chord_le_two_mul_damped_norm hr0 hr1 u hu
    rw [angleChord_coe] at hchord
    change ε ≤ ‖(1 : ℂ) - u‖ at hchord
    linarith
  have hhi : ‖(1 : ℂ) - (r : ℂ) * u‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((r : ℂ) * u)
    have hn : ‖(r : ℂ) * u‖ = r := by simp [hu, abs_of_nonneg hr0]
    rw [norm_one, hn] at h
    linarith
  have hp : 0 < ε / 2 := by positivity
  have hloglo := Real.log_le_log hp hlo
  have hloghi := Real.log_le_log (hp.trans_le hlo) hhi
  change |Real.log ‖(1 : ℂ) - (r : ℂ) * u‖| ≤ _
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (ε / 2)), abs_nonneg (Real.log 2)]
  · linarith [le_abs_self (Real.log 2), abs_nonneg (Real.log (ε / 2))]

/-- Full bounded-away-from-pole estimate, including equal-height angular
separation, with a continuous positive separation on the actual quotient. -/
theorem greenAngleNonzeroSum_away_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s ε : ℝ} (hs : Real.artanh c ≤ s) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (t : ℝ) (θ : Real.Angle), Real.artanh c ≤ t →
      ε ≤ |t - s| + angleChord θ → |greenAngleNonzeroSum c t s θ| ≤ C := by
  obtain ⟨Cr, hCr⟩ := greenAngleNonzeroSum_radially_separated_bound hc hc1 hs (half_pos hε)
  obtain ⟨B, hB⟩ := greenPositiveRemainderSum_physical_bound hc hc1 hs
  let L := |Real.log ((ε / 2) / 2)| + |Real.log 2|
  refine ⟨max Cr (2 * L + 2 * B), ?_⟩
  intro t θ ht hsep
  by_cases hr : ε / 2 ≤ |t - s|
  · have h := hCr t θ.toReal ht hr
    simpa only [Real.Angle.coe_toReal] using h.trans (le_max_left Cr (2 * L + 2 * B))
  · have hθ : ε / 2 ≤ angleChord θ := by linarith
    have hθne : θ ≠ 0 := by intro he; subst θ; rw [angleChord_zero] at hθ; linarith
    have hregular : t ≠ s ∨ (θ.toReal : Real.Angle) ≠ 0 :=
      Or.inr (by simpa only [Real.Angle.coe_toReal] using hθne)
    have hθ' : ε / 2 ≤ angleChord (θ.toReal : Real.Angle) := by
      simpa only [Real.Angle.coe_toReal] using hθ
    have hlog1 := dampedLogKernel_angular_bound (half_pos hε) (abs_nonneg (t - s)) θ.toReal hθ'
    have hreflect : 0 ≤ t + s - 2 * Real.artanh c := by linarith
    have hlog2 := dampedLogKernel_angular_bound (half_pos hε) hreflect θ.toReal hθ'
    have hrem := hB t θ.toReal ht
    have he := greenAngleNonzeroSum_coe_log_decomposition hc hc1 ht hs hregular
    rw [Real.Angle.coe_toReal] at he
    rw [he]
    change |dampedLogKernel |t - s| θ.toReal + dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal +
      2 * greenPositiveRemainderSum c t s θ.toReal| ≤ _
    apply le_trans _ (le_max_right Cr (2 * L + 2 * B))
    have htri := abs_add_le (dampedLogKernel |t - s| θ.toReal +
      dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal) (2 * greenPositiveRemainderSum c t s θ.toReal)
    have htri' := abs_add_le (dampedLogKernel |t - s| θ.toReal)
      (dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    dsimp only [L]
    linarith


/-- A parameter-independent bound for the actual first-mode Fourier
remainder in the finite-doubling range. The direct logarithmic cancellation
estimate is applied at the lower of the two actual heights, so its affine
height loss is absorbed by the same exponential decay. -/
theorem greenFourierRemainder_one_uniform_bound_of_half_le
    {c : ℝ} (hcHalf : 1 / 2 ≤ c) (hc1 : c < 1)
    {t s : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) :
    |greenFourierRemainder c 1 t s| ≤ 7 := by
  have hc : 0 < c := by linarith
  let a := Real.artanh c
  let u := min t s
  let x := u - a
  have ha0 : 0 ≤ a := by dsimp [a]; exact Real.artanh_nonneg hc.le
  have huA : a ≤ u := by dsimp [u]; exact le_min ht hs
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hu0 : 0 ≤ u := le_trans ha0 huA
  have hci : c⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hc).mpr
    nlinarith [hcHalf]
  have hcoef : 2 + 4 * |u - a + c⁻¹| ≤ 10 + 4 * x := by
    rw [abs_of_nonneg (by
      have hci0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
      linarith [huA])]
    dsimp [x]
    linarith
  have hexpx : Real.exp (-2 * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hx0])
  have hbase : 10 * Real.exp (-2 * x) ≤ 10 := by
    nlinarith [mul_le_mul_of_nonneg_left hexpx (by norm_num : 0 ≤ (10 : ℝ))]
  have hlin := Real.add_one_le_exp (2 * x)
  have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-2 * x)).le
  have hexpid : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
    rw [← Real.exp_add, show 2 * x + (-2 * x) = 0 by ring, Real.exp_zero]
  rw [hexpid] at hmul
  have hxtail : 4 * x * Real.exp (-2 * x) ≤ 2 := by nlinarith
  have hprod : (10 + 4 * x) * Real.exp (-2 * x) ≤ 12 := by
    nlinarith [hbase, hxtail]
  have hxu : x ≤ u := by dsimp [x]; linarith [ha0]
  have hexp : Real.exp (-2 * u) ≤ Real.exp (-2 * x) :=
    Real.exp_le_exp.mpr (by nlinarith [hxu])
  have hregularized :
      |2 * greenFirstKernel c t s + Real.exp (-(|t - s|))| ≤ 12 := by
    have hraw := greenFirstKernel_regularized_far_bound hc hc1
      (a := u) (t := t) (s := s) (by dsimp [u]; exact min_le_left _ _)
        (by dsimp [u]; exact min_le_right _ _)
    have hscaled := mul_le_mul hcoef hexp (Real.exp_pos (-2 * u)).le
      (by positivity)
    exact hraw.trans (hscaled.trans hprod)
  have hgap : 0 ≤ t + s - 2 * a := by dsimp [a]; linarith
  have hreflect : 0 ≤ Real.exp (-(t + s - 2 * a)) ∧
      Real.exp (-(t + s - 2 * a)) ≤ 1 := by
    constructor
    · exact (Real.exp_pos _).le
    · exact Real.exp_le_one_iff.mpr (by linarith)
  have hidentity :
      2 * greenFourierRemainder c 1 t s =
        (2 * greenFirstKernel c t s + Real.exp (-(|t - s|))) +
          Real.exp (-(t + s - 2 * a)) := by
    simp [greenFourierRemainder, robinGreenCoefficient_one, a]
    ring
  have htwice : |2 * greenFourierRemainder c 1 t s| ≤ 13 := by
    rw [hidentity]
    calc
      |(2 * greenFirstKernel c t s + Real.exp (-(|t - s|))) +
          Real.exp (-(t + s - 2 * a))| ≤
          |2 * greenFirstKernel c t s + Real.exp (-(|t - s|))| +
            |Real.exp (-(t + s - 2 * a))| := abs_add_le _ _
      _ ≤ 12 + 1 := by
        rw [abs_of_nonneg hreflect.1]
        exact add_le_add hregularized hreflect.2
      _ = 13 := by norm_num
  have htwice' : 2 * |greenFourierRemainder c 1 t s| ≤ 13 := by
    simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using htwice
  nlinarith

/-- One finite constant bounds the complete actual positive-mode remainder
uniformly in both physical heights, every angle, and all `1/2 ≤ c < 1`.
The exceptional first mode uses its genuine logarithmic cancellation; the
higher modes use their coordinate-independent summable majorant. -/
theorem greenPositiveRemainderSum_uniform_bound_of_half_le
    {c : ℝ} (hcHalf : 1 / 2 ≤ c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c ≤ s) :
    ∀ t φ : ℝ, Real.artanh c ≤ t →
      |greenPositiveRemainderSum c t s φ| ≤
        7 + ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
  have hc : 0 < c := by linarith
  have hbase : Summable (fun n : ℕ => 70 / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 70)
  have htailSummable : Summable (fun k : ℕ => 70 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    hbase.comp_injective (fun a b h => Nat.add_right_cancel h)
  intro t φ ht
  have htail : |∑' k : ℕ, greenFourierRemainder c (k + 2) t s *
      Real.cos (((k + 2 : ℕ) : ℝ) * φ)| ≤
        ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded htailSummable.hasSum
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have hmode := greenFourierRemainder_uniform_bound hc hc1
      (by omega : 2 ≤ k + 2) ht hs
    calc
      |greenFourierRemainder c (k + 2) t s| *
          |Real.cos (((k + 2 : ℕ) : ℝ) * φ)| ≤
          |greenFourierRemainder c (k + 2) t s| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ 70 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
        simpa only [mul_one] using hmode
  have hfirst := greenFourierRemainder_one_uniform_bound_of_half_le hcHalf hc1 ht hs
  have hfirstWeighted :
      |greenFourierRemainder c 1 t s * Real.cos φ| ≤ 7 := by
    calc
      |greenFourierRemainder c 1 t s * Real.cos φ| ≤
          |greenFourierRemainder c 1 t s| :=
        by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ 7 := hfirst
  rw [greenPositiveRemainderSum_split hc hc1 ht hs φ]
  calc
    |greenFourierRemainder c 1 t s * Real.cos φ +
        ∑' k : ℕ, greenFourierRemainder c (k + 2) t s *
          Real.cos (((k + 2 : ℕ) : ℝ) * φ)| ≤
        |greenFourierRemainder c 1 t s * Real.cos φ| +
            |∑' k : ℕ, greenFourierRemainder c (k + 2) t s *
              Real.cos (((k + 2 : ℕ) : ℝ) * φ)| := abs_add_le _ _
    _ ≤ 7 + ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2 :=
      add_le_add hfirstWeighted htail

/-- In the finite-doubling parameter range `c ≥ 1/2`, the actual nonzero
Green field has an away-from-pole logarithmic bound with one constant
independent of `c` and the pole height. -/
theorem greenAngleNonzeroSum_away_log_uniform_bound_of_half_le
    {c : ℝ} (hcHalf : 1 / 2 ≤ c) (hc1 : c < 1)
    {s ε : ℝ} (hs : Real.artanh c ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ (t : ℝ) (θ : Real.Angle), Real.artanh c ≤ t →
      ε ≤ |t - s| + angleChord θ →
        |greenAngleNonzeroSum c t s θ| ≤
          2 * |Real.log ε| +
            2 * (Real.log 4 + |Real.log 2| +
              (7 + ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2)) := by
  have hc : 0 < c := by linarith
  have hrem := greenPositiveRemainderSum_uniform_bound_of_half_le hcHalf hc1 hs
  intro t θ ht hsep
  by_cases hr : ε / 2 ≤ |t - s|
  · have hdist : |t - s| ≤ t + s - 2 * Real.artanh c := by
      rw [abs_le]
      constructor <;> linarith
    have hne : t ≠ s := by
      intro he
      subst t
      simp only [sub_self, abs_zero] at hr
      linarith
    have hremt := hrem t θ.toReal ht
    have hlog1 := dampedLogKernel_small_gap_bound hε hε1 hr θ.toReal
    have hlog2 := dampedLogKernel_small_gap_bound hε hε1 (hr.trans hdist) θ.toReal
    have hdecomp := greenAngleNonzeroSum_coe_log_decomposition
      (c := c) hc hc1 (t := t) (s := s) (φ := θ.toReal) ht hs (Or.inl hne)
    rw [Real.Angle.coe_toReal] at hdecomp
    rw [hdecomp]
    change |dampedLogKernel |t - s| θ.toReal +
      dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal +
      2 * greenPositiveRemainderSum c t s θ.toReal| ≤ _
    have htri := abs_add_le (dampedLogKernel |t - s| θ.toReal +
      dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal)
      (2 * greenPositiveRemainderSum c t s θ.toReal)
    have htri' := abs_add_le (dampedLogKernel |t - s| θ.toReal)
      (dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  · have hθ : ε / 2 ≤ angleChord θ := by linarith
    have hθne : θ ≠ 0 := by
      intro he
      subst θ
      rw [angleChord_zero] at hθ
      linarith
    have hregular : t ≠ s ∨ (θ.toReal : Real.Angle) ≠ 0 := Or.inr (by
      simpa only [Real.Angle.coe_toReal] using hθne)
    have hθ' : ε / 2 ≤ angleChord ((θ.toReal : ℝ) : Real.Angle) := by
      simpa only [Real.Angle.coe_toReal] using hθ
    have hreflect : 0 ≤ t + s - 2 * Real.artanh c := by linarith
    have hremt := hrem t θ.toReal ht
    have hlogratio : Real.log ((ε / 2) / 2) = Real.log ε - Real.log 4 := by
      rw [show (ε / 2) / 2 = ε / 4 by ring,
        Real.log_div (ne_of_gt hε) (by norm_num : (4 : ℝ) ≠ 0)]
    have hlogbound : |Real.log ((ε / 2) / 2)| ≤ |Real.log ε| + Real.log 4 := by
      rw [hlogratio]
      calc
        |Real.log ε - Real.log 4| ≤ |Real.log ε| + |Real.log 4| := abs_sub _ _
        _ = |Real.log ε| + Real.log 4 := by
          have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
          rw [abs_of_pos hlog4]
    have hlog1 := dampedLogKernel_angular_bound (half_pos hε)
      (abs_nonneg (t - s)) θ.toReal hθ'
    have hlog2 := dampedLogKernel_angular_bound (half_pos hε)
      hreflect θ.toReal hθ'
    have hdecomp := greenAngleNonzeroSum_coe_log_decomposition
      (c := c) hc hc1 (t := t) (s := s) (φ := θ.toReal) ht hs hregular
    rw [Real.Angle.coe_toReal] at hdecomp
    rw [hdecomp]
    change |dampedLogKernel |t - s| θ.toReal +
      dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal +
      2 * greenPositiveRemainderSum c t s θ.toReal| ≤ _
    have htri := abs_add_le (dampedLogKernel |t - s| θ.toReal +
      dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal)
      (2 * greenPositiveRemainderSum c t s θ.toReal)
    have htri' := abs_add_le (dampedLogKernel |t - s| θ.toReal)
      (dampedLogKernel (t + s - 2 * Real.artanh c) θ.toReal)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith


open FraserSargentProperEmbedding (HalfCylinder)

/-- Radial distance plus the intrinsic circle chord, on the ACTUAL cylinder. -/
def cylinderPoleChordSeparation {T : ℝ} (p q : HalfCylinder T) : ℝ :=
  |(q.1 : ℝ) - p.1| + angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle))

theorem cylinderPoleChordSeparation_continuous {T : ℝ} (p : HalfCylinder T) :
    Continuous (cylinderPoleChordSeparation p) := by
  exact (((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs).add
    (angleChord_continuous.comp (continuous_snd.sub continuous_const))

theorem cylinderPoleChordSeparation_eq_zero_iff {T : ℝ} (p q : HalfCylinder T) :
    cylinderPoleChordSeparation p q = 0 ↔ q = p := by
  constructor
  · intro h
    have hc : 0 ≤ angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle)) := norm_nonneg _
    have hr : |(q.1 : ℝ) - p.1| = 0 := by
      dsimp only [cylinderPoleChordSeparation] at h
      linarith [abs_nonneg ((q.1 : ℝ) - p.1)]
    have ha : angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle)) = 0 := by
      dsimp only [cylinderPoleChordSeparation] at h
      linarith
    apply Prod.ext
    · exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hr))
    · exact sub_eq_zero.mp ((angleChord_eq_zero_iff _).mp ha)
  · rintro rfl
    simp [cylinderPoleChordSeparation, angleChord_zero]

/-- The actual source nonzero-mode portion of I_p is uniformly bounded
outside every fixed positive cylinder separation from its pole. -/
theorem interiorCylinderPoleField_nonzero_modes_away_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ q : {q : HalfCylinder (Real.artanh c) // q ≠ p.1},
      ε ≤ cylinderPoleChordSeparation p.1 q.1 →
      |interiorCylinderPoleField c p q -
        (robinGreenCoefficient c 0 q.1.1 p.1.1 - radialW p.1.1 * upsilon c q.1.1 / criticality c)| ≤ C := by
  obtain ⟨C, hC⟩ := greenAngleNonzeroSum_away_bound hc hc1 p.1.1.2 hε
  refine ⟨C, ?_⟩
  intro q hq
  have he : interiorCylinderPoleField c p q -
      (robinGreenCoefficient c 0 q.1.1 p.1.1 - radialW p.1.1 * upsilon c q.1.1 / criticality c) =
      greenAngleNonzeroSum c q.1.1 p.1.1 ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle)) := by
    dsimp only [interiorCylinderPoleField]
    ring
  rw [he]
  exact hC q.1.1 _ q.1.1.2 hq


/-- On the actual physical half-cylinder, the complete nonzero-mode part of
the interior pole field has a parameter- and pole-uniform away-from-pole
bound throughout the finite-doubling range. -/
theorem interiorCylinderPoleField_nonzero_modes_away_log_uniform_bound_of_half_le
    {c : ℝ} (hcHalf : 1 / 2 ≤ c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ q : {q : HalfCylinder (Real.artanh c) // q ≠ p.1},
      ε ≤ cylinderPoleChordSeparation p.1 q.1 →
        |interiorCylinderPoleField c p q -
          (robinGreenCoefficient c 0 q.1.1 p.1.1 -
            radialW p.1.1 * upsilon c q.1.1 / criticality c)| ≤
          2 * |Real.log ε| +
            2 * (Real.log 4 + |Real.log 2| +
              (7 + ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2)) := by
  intro q hq
  have hsep : ε ≤ |(q.1.1 : ℝ) - p.1.1| +
      angleChord ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle)) := by
    simpa only [cylinderPoleChordSeparation] using hq
  have he : interiorCylinderPoleField c p q -
      (robinGreenCoefficient c 0 q.1.1 p.1.1 -
        radialW p.1.1 * upsilon c q.1.1 / criticality c) =
      greenAngleNonzeroSum c q.1.1 p.1.1
        ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle)) := by
    dsimp only [interiorCylinderPoleField]
    ring
  rw [he]
  exact greenAngleNonzeroSum_away_log_uniform_bound_of_half_le
    hcHalf hc1 p.1.1.2 hε hε1 q.1.1
      ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle)) q.1.1.2 hsep

end SteklovLean.Realization.Finite


