module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.SheetCutoffGreen
public import SteklovLean.Realization.Analytic.SheetHoleCutoff

@[expose] public section

/-! Green's formula on the sheet with half holes, with the flux integrals over the half circles of radius `S`. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

theorem continuous_holeDist (a c : ℝ) : Continuous (holeDist a c) := by
  have h : Continuous fun x : ℝ => |wrap x| := by
    rw [Metric.continuous_iff]
    intro x η hη
    refine ⟨η, hη, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) hy
    · linarith [abs_wrap_sub x y]
    · have := abs_wrap_sub y x
      rw [abs_sub_comm] at this
      linarith
  have h2 : Continuous fun p : ℝ × ℝ => √((p.1 - a) ^ 2 + |wrap (p.2 - c)| ^ 2) :=
    (((continuous_fst.sub continuous_const).pow 2).add ((h.comp (continuous_snd.sub continuous_const)).pow 2)).sqrt
  simp only [sq_abs] at h2
  exact h2

/-- The iterated integral over `[a, T] × [0, L]` as an integral over the box. -/
theorem box_integral {a T L : ℝ} (haT : a ≤ T) (hL : 0 ≤ L) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f {q | a ≤ q.1}) :
    IntegrableOn f (Ioc a T ×ˢ Ioc 0 L) ∧ ∫ t in a..T, ∫ θ in 0..L, f (t, θ) = ∫ q in Ioc a T ×ˢ Ioc 0 L, f q := by
  have hi : IntegrableOn f (Ioc a T ×ˢ Ioc 0 L) (volume.prod volume) :=
    ((hf.mono fun q hq => hq.1.1).integrableOn_compact (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a T ×ˢ Icc 0 L))).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hi, ?_⟩
  have h : ∫ q in Ioc a T ×ˢ Ioc 0 L, f q = ∫ t in Ioc a T, ∫ θ in Ioc 0 L, f (t, θ) := setIntegral_prod f hi
  rw [h, intervalIntegral.integral_of_le haT]
  simp only [intervalIntegral.integral_of_le hL]


theorem crossAngular_periodic {u v : ℝ × ℝ → ℝ} (hu : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (hv : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ)) (t θ : ℝ) :
    crossAngular u v (t, θ + 2 * Real.pi) = crossAngular u v (t, θ) := by
  have h (w : ℝ × ℝ → ℝ) (hw : ∀ t θ, w (t, θ + 2 * Real.pi) = w (t, θ)) : angularD w (t, θ + 2 * Real.pi) = angularD w (t, θ) := by
    have h := deriv_comp_add_const (fun θ => w (t, θ)) (2 * Real.pi) θ
    simp only [hw] at h
    exact h.symm
  simp only [crossAngular, h u hu, h v hv, hu, hv]

theorem crossRadial_periodic {a : ℝ} {u v : ℝ × ℝ → ℝ} (hu : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (hv : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ)) (t θ : ℝ) :
    crossRadial a u v (t, θ + 2 * Real.pi) = crossRadial a u v (t, θ) := by
  simp only [crossRadial, radialD, hu, hv]


theorem holeDist_flat {a c S S0 : ℝ} (hπ : S0 < Real.pi) {z : ℝ × ℝ} (hz : z ∈ halfAnnulus S S0) :
    holeDist a c (a + z.1, c + z.2) = √(z.1 ^ 2 + z.2 ^ 2) := by
  have h2 : |z.2| ≤ S0 := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans hz.2.2
  rw [holeDist_of_abs_lt (by simpa using h2.trans_lt hπ)]
  simp


end Steklov.Realization.Analytic
