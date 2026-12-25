module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.BoundaryPolePullback
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

/-! Exact boundary pole decomposition on the physical half-cylinder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The full original boundary field in its physical coordinate lift.
The smooth correction has the cusp removed on the inward side. -/
theorem boundaryCylinderPolePullback_log_smooth_decomposition {c h φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi))
    (hh : 0 < h) (hφ : |φ| ≤ Real.pi) :
    boundaryCylinderPolePullback c v (Real.artanh c+h) φ =
      Real.log (Real.sqrt (h^2+φ^2)) +
        (radialW (Real.artanh c+h)/(2*criticality c) - h/2 +
         greenPositiveRemainderSum c (Real.artanh c+h) (Real.artanh c) φ +
         smoothLogarithmicPoleCorrection (h,φ)) := by
  have hx : ((h,φ) : ℝ × ℝ) ≠ (0,0) := by
    intro he
    have := congrArg Prod.fst he
    exact hh.ne' this
  have hl := dampedLogKernel_sub_log_radius_eq_logarithmicPoleCorrection hx hφ
  have hs := logarithmicPoleCorrection_add_half_abs_eq_smooth_physical_strip
    (h,φ) hφ
  change logarithmicPoleCorrection (h,φ) + |h| / 2 =
    smoothLogarithmicPoleCorrection (h,φ) at hs
  rw [abs_of_pos hh] at hs
  change dampedLogKernel |h| φ - Real.log (Real.sqrt (h^2+φ^2)) =
    logarithmicPoleCorrection (h,φ) at hl
  rw [abs_of_pos hh] at hl
  rw [boundaryCylinderPolePullback_log_decomposition hc hc1 v (by linarith),
    show Real.artanh c + h - Real.artanh c = h by ring]
  linarith


end SteklovLean.Realization.Finite


