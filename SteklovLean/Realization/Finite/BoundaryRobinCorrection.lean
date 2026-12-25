module

public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.AnnulusRadialGeometry
public import SteklovLean.Realization.Finite.RobinGreenModes

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

theorem radialW_abs_sub_le (x y : ℝ) : |radialW y - radialW x| ≤ |y - x| := by
  have hb (t : ℝ) : ‖deriv radialW t‖ ≤ (1 : ℝ) := by
    rw [(radialW_derivative t).deriv, Real.norm_eq_abs, abs_of_nonneg]
    · nlinarith [sq_nonneg (radialW t)]
    · have hw := radialW_abs_le_one t
      nlinarith [sq_abs (radialW t), abs_nonneg (radialW t)]
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (radialW_derivative t).differentiableAt)
      (fun t _ => hb t) (mem_univ x) (mem_univ y))

/-- The nonsingular correction to the exponentially damped Robin residual. -/
def boundaryRobinCorrection (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
    ((radialW t - c) * ((n : ℝ) + radialW t + 2*c) / greenModeNu c n)

theorem boundaryRobinCorrection_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (n : ℕ) :
    boundaryRobinCorrection c n (Real.artanh c) = 0 := by
  simp [boundaryRobinCorrection, radialW_boundary hc hc1]

theorem boundaryRobinCorrection_continuous (c : ℝ) (n : ℕ) :
    Continuous (boundaryRobinCorrection c n) := by
  unfold boundaryRobinCorrection
  have hw := radialW_contDiff.continuous
  fun_prop

/-- A summable majorant uniform down to the closed boundary. -/
theorem boundaryRobinCorrection_bound {c t : ℝ} (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1)
    {n : ℕ} (hn : 1 ≤ n) (ht : Real.artanh c ≤ t) :
    |boundaryRobinCorrection c n t| ≤ 4 / (n : ℝ)^2 := by
  have hc0 : 0 < c := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : criticality c ≤ 2*c := by unfold criticality; nlinarith
  have hν := greenModeNu_lower_bound hc0.le hn hd
  have hν0 := greenModeNu_pos hc0 hn
  have hw : |radialW t - c| ≤ t - Real.artanh c := by
    simpa [radialW_boundary hc0 hc1, abs_of_nonneg (sub_nonneg.mpr ht)] using
      radialW_abs_sub_le (Real.artanh c) t
  have hw' : |(n : ℝ) + radialW t + 2*c| ≤ 4 * (n : ℝ) := by
    rw [abs_le]
    have := abs_le.mp (radialW_abs_le_one t)
    constructor <;> linarith
  have hex : Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
      (t - Real.artanh c) ≤ 1 / (n : ℝ) := by
    apply (le_div_iff₀ hn0).2
    have h := Real.mul_exp_neg_le_exp_neg_one ((n : ℝ) * (t - Real.artanh c))
    have h1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [show -(n : ℝ) * (t - Real.artanh c) = -((n : ℝ) * (t - Real.artanh c)) by ring]
    nlinarith
  unfold boundaryRobinCorrection
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_mul, abs_of_pos hν0]
  calc
    _ ≤ Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
        ((t - Real.artanh c) * (4 * (n : ℝ)) / greenModeNu c n) := by
      gcongr
    _ ≤ 4 / (n : ℝ)^2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hν0).2
      have hh := (le_div_iff₀ hn0).mp hex
      have hprod := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)
      have hlow : (4 : ℝ) ≤ 4 / (n : ℝ)^2 * greenModeNu c n := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos hn0)).2
        linarith
      nlinarith

/-- The summed correction tends to zero at the boundary, including all
angles, since each term vanishes and has a common summable bound. -/
theorem boundaryRobinCorrection_tsum_tendsto {c : ℝ} (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1)
    (phi : ℝ) :
    Tendsto (fun t => ∑' k : ℕ, boundaryRobinCorrection c (k+1) t *
      Real.cos (((k+1 : ℕ) : ℝ) * phi)) (𝓝[≥] (Real.artanh c)) (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  have hb : Summable (fun k : ℕ => 4 / (((k+1 : ℕ) : ℝ)^2)) := by
    have h := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4).comp_injective
      (show Function.Injective (fun k : ℕ => k+1) from fun _ _ h => Nat.add_right_cancel h)
    simpa only [Function.comp_def, mul_one_div] using h
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[≥] (Real.artanh c))
    (g := fun _ : ℕ => (0 : ℝ)) hb
    (fun k => by
      have hh := (((boundaryRobinCorrection_continuous c (k+1)).continuousAt (x := Real.artanh c)).mul
        (continuousAt_const (y := Real.cos (((k+1 : ℕ) : ℝ) * phi)))).tendsto
      change Tendsto (fun x => boundaryRobinCorrection c (k+1) x * Real.cos (((k+1 : ℕ) : ℝ) * phi))
        (𝓝[≥] (Real.artanh c)) (𝓝 0)
      have hh' := hh.mono_left (show 𝓝[≥] (Real.artanh c) ≤ _ from nhdsWithin_le_nhds)
      change Tendsto (fun x => boundaryRobinCorrection c (k+1) x * Real.cos (((k+1 : ℕ) : ℝ) * phi))
        _ (𝓝 (boundaryRobinCorrection c (k+1) (Real.artanh c) * _)) at hh'
      simpa only [boundaryRobinCorrection_boundary hc0 hc1, zero_mul] using hh')
    (show ∀ᶠ t in 𝓝[≥] (Real.artanh c), ∀ k : ℕ,
      ‖boundaryRobinCorrection c (k+1) t * Real.cos (((k+1 : ℕ) : ℝ) * phi)‖ ≤
        4 / (((k+1 : ℕ) : ℝ)^2) from by
      filter_upwards [self_mem_nhdsWithin] with t ht k
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (boundaryRobinCorrection_bound hc hc1 (by omega) ht))
  simpa only [tsum_zero] using h

end SteklovLean.Realization.Finite


