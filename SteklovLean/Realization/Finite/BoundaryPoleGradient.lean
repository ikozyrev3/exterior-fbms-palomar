module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BoundaryDampedSquareTwoVariable
public import SteklovLean.Realization.Finite.BoundarySquareAngularDerivative

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The actual inverse-square series has a uniform absolute bound on the
closed physical half-plane, independent of height and angle. -/
theorem boundaryDampedSquareSeries_uniform_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ h φ : ℝ, 0 ≤ h → |boundaryDampedSquareSeries h φ| ≤ B := by
  let u : ℕ → ℝ := fun k => 1/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  let B := (∑' k, u k)+1
  have hB : 0 < B := by
    have hh : 0 ≤ ∑' k, u k := tsum_nonneg (fun k => by dsimp [u]; positivity)
    dsimp [B]
    linarith
  refine ⟨B,hB,?_⟩
  intro h φ hh
  have hb (k : ℕ) : ‖Real.exp (-(((k+1:ℕ):ℝ))*h) *
      Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)‖ ≤ u k := by
    let n : ℝ := ((k+1:ℕ):ℝ)
    have hn : 0 < n := by dsimp [n]; positivity
    have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
    change |Real.exp (-n*h)*Real.cos (n*φ)/n^2| ≤ 1/n^2
    rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (sq_nonneg n)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg n)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans he
  have hsum := tsum_of_norm_bounded hu.hasSum hb
  change |boundaryDampedSquareSeries h φ| ≤ ∑' k, u k at hsum
  exact hsum.trans (by dsimp [B]; linarith)

/-- The original damped square series has at most logarithmic joint
first-derivative growth in the small physical half-disk. -/
theorem boundaryDampedSquareSeries_joint_gradient_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ × ℝ, 0 < q.1 → ‖q‖ ≤ 1 →
      ‖fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedSquareSeries x.1 x.2) q‖ ≤
        C*(1+|Real.log (Real.sqrt (q.1^2+q.2^2))|) := by
  obtain ⟨K,hK,hcor⟩ := centeredLog_quadratic_and_gradient_bound
  let C := 2+K+Real.pi
  have hC : 0 < C := by dsimp [C]; linarith [Real.pi_pos]
  refine ⟨C,hC,?_⟩
  intro q hq hq1
  have hangle : |q.2| ≤ 1 := by
    have hh := norm_snd_le q
    rw [Real.norm_eq_abs] at hh
    exact hh.trans hq1
  have hstrip : |q.2| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hqrad : q.1 ≤ 1 := by
    have hh := norm_fst_le q
    rw [Real.norm_eq_abs,abs_of_pos hq] at hh
    linarith
  have hcorr := (hcor q hstrip).1
  have hcorr' : |smoothLogarithmicPoleCorrection q| ≤ K := by
    have hh : ‖q‖^2 ≤ 1 := by nlinarith [norm_nonneg q]
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hh)]
  have he := dampedLogKernel_radius_exact hq.le hangle
  have hker : |dampedLogKernel q.1 q.2| ≤
      |Real.log (Real.sqrt (q.1^2+q.2^2))| + 1 + K := by
    rw [he]
    have h1 := abs_sub (Real.log (Real.sqrt (q.1^2+q.2^2))) (q.1/2)
    have h2 := abs_add_le (Real.log (Real.sqrt (q.1^2+q.2^2))-q.1/2)
      (smoothLogarithmicPoleCorrection q)
    rw [abs_of_nonneg (by positivity : 0 ≤ q.1/2)] at h1
    linarith
  have hg := boundaryDampedSquareSeries_joint_gradient_bound hq (φ := q.2)
  have hlog : 0 ≤ |Real.log (Real.sqrt (q.1^2+q.2^2))| := abs_nonneg _
  dsimp [C]
  nlinarith [mul_nonneg hK.le hlog, mul_nonneg Real.pi_pos.le hlog]


end SteklovLean.Realization.Finite


