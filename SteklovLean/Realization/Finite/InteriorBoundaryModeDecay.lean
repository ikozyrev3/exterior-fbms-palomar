module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.GreenReflectedBounds

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The actual growing and reflected solutions have controlled jets on
the physical side of the boundary. -/
theorem greenRobinSolution_value_deriv_bound {c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (ht : Real.artanh c ≤ t) :
    |greenRobinSolution c n t| ≤ 20 * (n : ℝ)^2 * Real.exp ((n : ℝ)*(t-Real.artanh c)) ∧
    |deriv (greenRobinSolution c n) t| ≤ 20 * (n : ℝ)^2 * Real.exp ((n : ℝ)*(t-Real.artanh c)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let E := Real.exp ((n : ℝ)*(t-Real.artanh c))
  let F := Real.exp (-(n : ℝ)*(t-Real.artanh c))
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hF : 0 < F := Real.exp_pos _
  have hFE : F ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have hw := abs_le.mp (radialW_abs_le_one t)
  have hw2 : |1 - radialW t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (radialW t)] : 0 ≤ 1 - radialW t ^ 2)]
    nlinarith [sq_nonneg (radialW t)]
  have hr := greenModeReflection_abs_le_five hc hc1 hn
  have h1 : |(n : ℝ) - radialW t| ≤ 2*(n : ℝ) := by rw [abs_le]; constructor <;> linarith
  have h2 : |(n : ℝ) + radialW t| ≤ 2*(n : ℝ) := by rw [abs_le]; constructor <;> linarith
  have hder1 : |(n : ℝ)*((n : ℝ)-radialW t) - (1-radialW t^2)| ≤ 3*(n : ℝ)^2 := by
    calc
      _ ≤ |(n : ℝ)*((n : ℝ)-radialW t)| + |1-radialW t^2| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ n)]
  have hder2 : |(1-radialW t^2) - (n : ℝ)*((n : ℝ)+radialW t)| ≤ 3*(n : ℝ)^2 := by
    calc
      _ ≤ |1-radialW t^2| + |(n : ℝ)*((n : ℝ)+radialW t)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ n)]
  constructor
  · unfold greenRobinSolution jacobiExponentialMode
    rw [greenDecayingMode_formula]
    change |E * ((n : ℝ) - radialW t) + greenModeReflection c n * (F * ((n : ℝ) + radialW t))| ≤ _
    calc
      _ ≤ |E * ((n : ℝ) - radialW t)| + |greenModeReflection c n * (F * ((n : ℝ) + radialW t))| := abs_add_le _ _
      _ ≤ _ := by
        simp only [abs_mul, abs_of_pos (by linarith : 0 < E), abs_of_pos hF]
        change _ ≤ 20 * (n : ℝ)^2 * E
        have ha := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ E)
        have hb := mul_le_mul_of_nonneg_left h2 hF.le
        have hc' := mul_le_mul hr hb (by positivity) (by norm_num)
        have hfac : 0 ≤ E * (n : ℝ)^2 - F * (n : ℝ) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hFE) (by positivity : (0:ℝ) ≤ n),
            mul_nonneg (by linarith : 0 ≤ E) (show 0 ≤ (n:ℝ)^2 - n by nlinarith)]
        nlinarith [mul_nonneg (by linarith : 0 ≤ E) (show 0 ≤ (n:ℝ)^2 - n by nlinarith)]
  · rw [(greenRobinSolution_derivative c n t).deriv,
      (jacobiExponentialMode_derivative _ _ _).deriv, (greenDecayingMode_derivative _ _ _).deriv]
    change |E * ((n : ℝ) * ((n : ℝ) - radialW t) - (1-radialW t^2)) +
      greenModeReflection c n * (F * ((1-radialW t^2) - (n : ℝ)*((n : ℝ)+radialW t)))| ≤ _
    calc
      _ ≤ |E * ((n : ℝ) * ((n : ℝ) - radialW t) - (1-radialW t^2))| +
        |greenModeReflection c n * (F * ((1-radialW t^2) - (n : ℝ)*((n : ℝ)+radialW t)))| := abs_add_le _ _
      _ ≤ _ := by
        simp only [abs_mul, abs_of_pos (by linarith : 0 < E), abs_of_pos hF]
        change _ ≤ 20 * (n : ℝ)^2 * E
        have ha := mul_le_mul_of_nonneg_left hder1 (by linarith : 0 ≤ E)
        have hb := mul_le_mul_of_nonneg_left hder2 hF.le
        have hc' := mul_le_mul hr hb (by positivity) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right hFE (by positivity : 0 ≤ 15 * (n : ℝ)^2)]

end SteklovLean.Realization.Finite


