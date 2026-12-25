module

public import Mathlib
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! Uniqueness in lem:sheet: if every value trace is attained by a sheet solution, then a homogeneous field with zero value
traces has zero normal traces, hence vanishes. -/

noncomputable section
open scoped NNReal Topology ContDiff
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_aac8754e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Smooth functions supported in the open arc are Neumann data. -/
theorem exists_neumannJet_of_smooth {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ Y : HalfNeumannC2Jet α, ∀ x : NeckHalfAngle, Y.val.val.1 x = g x.val := by
  have hpi := Real.pi_pos
  have h2 : ContDiff ℝ 2 g := contDiff_infty.mp hg 2
  have h3 : ContDiff ℝ 1 (deriv (deriv g)) := by
    have h : ContDiff ℝ 3 g := contDiff_infty.mp hg 3
    have h' : ContDiff ℝ 2 (deriv g) := h.deriv'
    exact h'.deriv'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-(Real.pi / 2)) (Real.pi / 2))
    (f := deriv (deriv (deriv g))) h3.continuous_deriv_one.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩)
  have hH (x y : Holder.Interval (-(Real.pi / 2)) (Real.pi / 2)) :
      |deriv (deriv g) x - deriv (deriv g) y| ≤ M * 4 * dist (x : ℝ) y ^ (α : ℝ) := by
    have h := (convex_Icc (-(Real.pi / 2)) (Real.pi / 2)).norm_image_sub_le_of_norm_deriv_le (f := deriv (deriv g))
      (fun z _ => h3.differentiable (by norm_num) z) hM y.property x.property
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    set s := dist (x : ℝ) y with hsd
    have hs0 : 0 ≤ s := dist_nonneg
    have hs4 : s ≤ 4 := by
      rw [hsd, Real.dist_eq, abs_le]
      constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2, Real.pi_lt_four]
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · have e : s = s ^ (1 - (α : ℝ)) * s ^ (α : ℝ) := by
        rw [← Real.rpow_add h0]
        simp
      have h4 : s ^ (1 - (α : ℝ)) ≤ 4 := by
        refine (Real.rpow_le_rpow hs0 hs4 (by linarith)).trans ?_
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (show 1 - (α : ℝ) ≤ 1 by linarith [α.coe_nonneg])
        rwa [Real.rpow_one] at this
      calc s = s ^ (1 - (α : ℝ)) * s ^ (α : ℝ) := e
        _ ≤ 4 * s ^ (α : ℝ) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hs0 _)
  refine ⟨⟨jetOfFunction (by linarith) α g h2 (M * 4) hH, (mem_halfNeumannC2Submodule_iff α _).mpr fun right => ?_⟩,
    fun x => rfl⟩
  change deriv g (halfAngleEndpoint right).val = 0
  have hne : (halfAngleEndpoint right).val ∉ tsupport g := fun h => by
    have h' := hs h
    cases right
    · exact lt_irrefl _ h'.1
    · exact lt_irrefl _ h'.2
  have hz : g =ᶠ[𝓝 (halfAngleEndpoint right).val] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hne
  rw [hz.deriv_eq, deriv_const]

/-- A continuous function on the closed arc orthogonal to all smooth functions supported inside is zero. -/
theorem eq_zero_of_orthogonal {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), g φ * f φ = 0) : ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), f φ = 0 := by
  have hpi := Real.pi_pos
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) → f x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun g hg _ hs => ?_
    have h1 := h g hg hs
    rw [intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← h1]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have : x ∉ tsupport g := fun hx' => hx (Ioo_subset_Ioc_self (hs hx'))
    rw [image_eq_zero_of_notMem_tsupport this, zero_smul]
  have he : f =ᵐ[volume.restrict (Icc (-(Real.pi / 2)) (Real.pi / 2))] fun _ => 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr hae
  exact Measure.eqOn_Icc_of_ae_eq volume (by linarith) he hf continuousOn_const


end Steklov.Realization.Analytic
