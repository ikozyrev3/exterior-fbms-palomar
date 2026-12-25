module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ActualAnnulusVerticalGraph

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Horizontal coordinates in the literal marked spherical chart, pulled
back to native displacements from the boundary centre. -/
def nativeBoundaryHorizontal (c θ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  articleHorizontalProjection (articleAnnulusVerticalParam c θ)
    (Real.artanh c+w.1,θ+w.2)

/-- Vertical coordinate of the same literal marked spherical chart. -/
def nativeBoundaryChartHeight (c θ : ℝ) (w : ℝ × ℝ) : ℝ :=
  (articleAnnulusVerticalParam c θ (Real.artanh c+w.1,θ+w.2)).2


end SteklovLean.Realization.Finite


