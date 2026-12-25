module

public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Finite.RobinGreenSourceTheorem

@[expose] public section

/-! Actual Fourier-series convergence and the continuous summable remainder.
The leading logarithmic series and full angular pole analysis are separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory Function
namespace SteklovLean.Realization.Finite

/-- Remove exactly the two leading source exponentials. -/
def greenFourierRemainder (c : ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  robinGreenCoefficient c n t s +
    (Real.exp (-(n : ℝ) * |t - s|) +
      Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) / (2 * (n : ℝ))

/-- A coarse but fully uniform geometric majorant, including the diagonal.
It is used only where positive separation makes the series summable. -/
theorem robinGreenCoefficient_exponential_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) {t s : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) :
    |robinGreenCoefficient c n t s| ≤ 72 * Real.exp (-(n : ℝ) * |t - s|) := by
  let E := Real.exp (-(n : ℝ) * |t - s|)
  let F := Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hdist : |t - s| ≤ t + s - 2 * Real.artanh c := by
    rw [abs_le]
    constructor <;> linarith
  have hFE : F ≤ E := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdist (by linarith))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have hS : 0 ≤ E + F := add_nonneg hE hF
  have hR := robinGreenCoefficient_uniform_remainder hc hc1 hn t s
  change |robinGreenCoefficient c n t s + (E + F) / (2 * (n : ℝ))| ≤
    35 * (E + F) / (n : ℝ) ^ 2 at hR
  have hsmall : 35 * (E + F) / (n : ℝ) ^ 2 ≤ 35 * (E + F) :=
    div_le_self (mul_nonneg (by norm_num) hS) (by nlinarith)
  have hlead : (E + F) / (2 * (n : ℝ)) ≤ E + F :=
    div_le_self hS (by linarith)
  have htriangle : |robinGreenCoefficient c n t s| ≤
      |robinGreenCoefficient c n t s + (E + F) / (2 * (n : ℝ))| +
        (E + F) / (2 * (n : ℝ)) := by
    have hp : 0 ≤ (E + F) / (2 * (n : ℝ)) := div_nonneg hS (by positivity)
    calc
      _ = |(robinGreenCoefficient c n t s + (E + F) / (2 * (n : ℝ))) -
          (E + F) / (2 * (n : ℝ))| := by congr 1; ring
      _ ≤ |robinGreenCoefficient c n t s + (E + F) / (2 * (n : ℝ))| +
          |(E + F) / (2 * (n : ℝ))| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg hp]
  change |robinGreenCoefficient c n t s| ≤ 72 * E
  linarith

/-- The actual mode series converges absolutely whenever radial levels
are distinct. No tsum is used to stand in for a convergence proof. -/
theorem greenFourier_modes_absolutely_summable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t s : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (hne : t ≠ s) (φ : ℝ) :
    Summable (fun n : ℕ => |robinGreenCoefficient c n t s * Real.cos ((n : ℝ) * φ)|) := by
  have hd : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hg : Summable (fun n : ℕ => 72 * Real.exp (-(n : ℝ) * |t - s|)) := by
    have h := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hd)).mul_left 72
    have he : (fun n : ℕ => 72 * Real.exp (-(n : ℝ) * |t - s|)) =
        (fun n : ℕ => 72 * Real.exp ((n : ℝ) * (-|t - s|))) := by
      funext n
      congr 2
      ring
    rw [he]
    exact h
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, abs_abs, abs_mul]
  calc
    _ ≤ |robinGreenCoefficient c n t s| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ ≤ 72 * Real.exp (-(n : ℝ) * |t - s|) := by
      simpa only [mul_one] using robinGreenCoefficient_exponential_bound hc hc1 hn ht hs

/-- On the full CLOSED physical domain the exact remainder has a
summable majorant independent of coordinates and parameter c. -/
theorem greenFourierRemainder_uniform_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) {t s : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) :
    |greenFourierRemainder c n t s| ≤ 70 / (n : ℝ) ^ 2 := by
  have hE : Real.exp (-(n : ℝ) * |t - s|) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (abs_nonneg _))
  have hF : Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by linarith))
  exact (robinGreenCoefficient_uniform_remainder hc hc1 hn t s).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

theorem greenFourierRemainder_modes_absolutely_summable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t s : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (φ : ℝ) :
    Summable (fun n : ℕ => |greenFourierRemainder c n t s * Real.cos ((n : ℝ) * φ)|) := by
  have hg : Summable (fun n : ℕ => 70 / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 70)
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, abs_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
    (by simpa only [mul_one] using greenFourierRemainder_uniform_bound hc hc1 hn ht hs)

theorem greenFourierRemainder_continuous (c : ℝ) (n : ℕ) (s : ℝ) :
    Continuous (fun t => greenFourierRemainder c n t s) := by
  have hE : Continuous (fun t : ℝ => Real.exp (-(n : ℝ) * |t - s|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs)
  have hF : Continuous (fun t : ℝ => Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_id.add continuous_const).sub continuous_const))
  exact (robinGreenCoefficient_continuous_section c n s).add ((hE.add hF).div_const _)

/-- The ACTUAL sum of all higher remainder modes is continuous across the
pole level, by a summable majorant UNIFORM on the whole physical half-plane.
No value of a divergent leading logarithmic series is assigned here. -/
theorem greenFourierRemainder_tail_continuousOn {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c ≤ s) :
    ContinuousOn (fun x : ℝ × ℝ => ∑' k : ℕ,
      greenFourierRemainder c (k + 2) x.1 s * Real.cos (((k + 2 : ℕ) : ℝ) * x.2))
      {x : ℝ × ℝ | Real.artanh c ≤ x.1} := by
  have hb : Summable (fun n : ℕ => 70 / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 70)
  have hg : Summable (fun k : ℕ => 70 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    hb.comp_injective (fun a b h => Nat.add_right_cancel h)
  refine continuousOn_tsum (u := fun k : ℕ => 70 / ((k + 2 : ℕ) : ℝ) ^ 2) ?_ hg ?_
  · intro k
    exact (((greenFourierRemainder_continuous c (k + 2) s).comp continuous_fst).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).continuousOn
  · intro k x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa only [mul_one] using
        greenFourierRemainder_uniform_bound hc hc1 (by omega : 2 ≤ k + 2) hx hs)

end SteklovLean.Realization.Finite


