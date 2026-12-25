module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.CatenoidHarmonicEndData
public import SteklovLean.Realization.Analytic.FlatGraphFluxTraceRemainder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Exact graph-boundary conormal geometry behind the flux current (8.1).
The planar circle is parametrized by a unit radial vector and its positively
oriented tangent. The density below is the actual surface conormal multiplied
by the boundary speed, expressed in the fixed ambient Euclidean coordinates. -/

noncomputable section
open scoped RealInnerProductSpace
namespace Steklov.Realization.Analytic
open Steklov.Realization.Analytic.Neck
open SteklovLean.CatenoidHarmonicEndData (dot3)

abbrev FlatGraphPlaneVector := ℝ × ℝ

def flatGraphDot2 (u v : FlatGraphPlaneVector) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Identify Cartesian pairs with the full-centre coefficient plane used in
the perturbation estimates. -/
def flatGraphPlaneLift (p : FlatGraphPlaneVector) : FullCentrePlane :=
  WithLp.toLp 2 ![p.1, p.2]

theorem flatGraphPlaneLift_inner (p q : FlatGraphPlaneVector) :
    inner ℝ (flatGraphPlaneLift p) (flatGraphPlaneLift q) = flatGraphDot2 p q := by
  rw [PiLp.inner_apply]
  simp [flatGraphPlaneLift, flatGraphDot2, Fin.sum_univ_succ]
  ring

theorem flatGraphPlaneLift_norm_sq (p : FlatGraphPlaneVector) :
    ‖flatGraphPlaneLift p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, flatGraphPlaneLift_inner]
  unfold flatGraphDot2
  ring


def flatGraphW (p : FlatGraphPlaneVector) : ℝ :=
  Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)

theorem flatGraphW_pos (p : FlatGraphPlaneVector) : 0 < flatGraphW p := by
  unfold flatGraphW
  positivity

theorem flatGraphW_sq (p : FlatGraphPlaneVector) :
    flatGraphW p ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 := by
  unfold flatGraphW
  rw [Real.sq_sqrt]
  positivity

/-- A bound on the Euclidean norm of the true planar graph gradient controls
the geometric factor `W` with the exact square-root dependence. -/
theorem flatGraphW_le_sqrt_one_add_of_plane_norm_bound
    (p : FlatGraphPlaneVector) (L : ℝ) (hL : 0 ≤ L)
    (hp : ‖flatGraphPlaneLift p‖ ≤ L) :
    flatGraphW p ≤ Real.sqrt (1 + L ^ 2) := by
  have hpSq : ‖flatGraphPlaneLift p‖ ^ 2 ≤ L ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hL).mpr hp
  have harg : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ 1 + L ^ 2 := by
    nlinarith [flatGraphPlaneLift_norm_sq p]
  have hsqrt : Real.sqrt (1 + L ^ 2) ^ 2 = 1 + L ^ 2 :=
    Real.sq_sqrt (by positivity)
  apply (sq_le_sq₀ (le_of_lt (flatGraphW_pos p)) (Real.sqrt_nonneg _)).mp
  rw [flatGraphW_sq, hsqrt]
  exact harg


end Steklov.Realization.Analytic


