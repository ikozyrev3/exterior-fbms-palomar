module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientMetric

@[expose] public section

/-! A common exact Section 2 spray flow on an open neighborhood of all
article initial phases, obtained by matching the compact transition flow to
the Euclidean straight flow on a compact overlap. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Bundle Set Metric
open scoped ContDiff Topology RealInnerProductSpace Manifold

namespace SteklovLean.Realization.Finite

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionChartConormal
open HigherCodimensionStandardExteriorFBMS (standardBasis)


/-- On the article exterior the exact auxiliary multiplier is never smaller
than `1/r`. This gives the required speed bound for its true unit normal. -/
theorem articleSectionTwoAuxiliaryOmegaProfile_ge_inv {r : ℝ}
    (hr : 1 ≤ r) :
    r⁻¹ ≤ articleSectionTwoAuxiliaryOmegaProfile r := by
  by_cases hlow : r ≤ 2
  · rw [articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two (by linarith) hlow]
  · by_cases hhigh : 3 ≤ r
    · have htransition : Real.smoothTransition (r - 2) = 1 := by
        apply Real.smoothTransition.one_of_one_le
        linarith
      have hprofile : articleSectionTwoAuxiliaryOmegaProfile r = 1 := by
        rw [articleSectionTwoAuxiliaryOmegaProfile, htransition]
        simp
      rw [hprofile]
      exact (inv_le_one₀ (by linarith : 0 < r)).2 (by linarith)
    · have hχ0 : 0 ≤ Real.smoothTransition (r - 2) :=
        Real.smoothTransition.nonneg _
      have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
      have hfactor : 1 - Real.smoothTransition (r - 2) ≤ 1 := by linarith
      have hmul :
          (1 - Real.smoothTransition (r - 2)) * Real.log r ≤ Real.log r :=
        calc
          (1 - Real.smoothTransition (r - 2)) * Real.log r ≤ 1 * Real.log r :=
            mul_le_mul_of_nonneg_right hfactor hlog
          _ = Real.log r := by ring
      have hexp := Real.exp_le_exp.mpr (neg_le_neg hmul)
      have hrpos : 0 < r := by linarith
      rw [Real.exp_neg, Real.exp_log hrpos] at hexp
      simpa [articleSectionTwoAuxiliaryOmegaProfile] using hexp


end SteklovLean.Realization.Finite


