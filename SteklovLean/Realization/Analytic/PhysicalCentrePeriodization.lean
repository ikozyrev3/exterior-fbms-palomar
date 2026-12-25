module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.VerticalPeriodizationContinuous

@[expose] public section

/-! A compact physical source gives a genuine continuous forcing function
on the angular quotient, with exact values on every real representative. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

def physicalCentrePeriodization (k : ℝ) (base : ℝ × ℝ) (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  verticalPeriodization (2*Real.pi*k) f ⟨k*(p.1-base.1),k*(p.2-base.2)⟩

theorem physicalCentrePeriodization_angular_periodic (k : ℝ) (base : ℝ × ℝ) (f : ℂ → ℝ) (t : ℝ) :
    Function.Periodic (fun θ : ℝ => physicalCentrePeriodization k base f (t,θ)) (2*Real.pi) := by
  intro θ
  have he : (⟨k*(t-base.1),k*(θ+2*Real.pi-base.2)⟩ : ℂ)=
      (⟨k*(t-base.1),k*(θ-base.2)⟩ : ℂ)+((2*Real.pi*k : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp <;> ring
  dsimp only [physicalCentrePeriodization]
  rw [he]
  exact verticalPeriodization_periodic _ f _

theorem continuous_physicalCentrePeriodization {k B : ℝ} (hk : 0<k)
    (base : ℝ × ℝ) (f : ℂ → ℝ) (hc : Continuous f) (hf : ∀ z, B≤‖z‖ → f z=0) :
    Continuous (physicalCentrePeriodization k base f) := by
  have hp : 0<2*Real.pi*k := mul_pos (mul_pos (by norm_num) Real.pi_pos) hk
  have hz : Continuous (fun p : ℝ × ℝ => (⟨k*(p.1-base.1),k*(p.2-base.2)⟩ : ℂ)) := by
    change Continuous (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm (k*(p.1-base.1),k*(p.2-base.2)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  exact (continuous_verticalPeriodization hp f hc hf).comp hz

def physicalCentreQuotientPeriodization (k : ℝ) (base : ℝ × ℝ) (f : ℂ → ℝ)
    (p : ℝ × AddCircle (2*Real.pi)) : ℝ :=
  (physicalCentrePeriodization_angular_periodic k base f p.1).lift p.2


theorem continuous_physicalCentreQuotientPeriodization {k B : ℝ} (hk : 0<k)
    (base : ℝ × ℝ) (f : ℂ → ℝ) (hc : Continuous f) (hf : ∀ z, B≤‖z‖ → f z=0) :
    Continuous (physicalCentreQuotientPeriodization k base f) := by
  have hπ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ)
      ((↑) : ℝ → AddCircle (2*Real.pi))) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hπ.continuous_comp_iff]
  exact continuous_physicalCentrePeriodization hk base f hc hf

theorem verticalPeriodization_zero_of_abs_re {L B : ℝ} (f : ℂ → ℝ)
    (hf : ∀ z, B≤‖z‖ → f z=0) (z : ℂ) (hz : B≤|z.re|) : verticalPeriodization L f z=0 := by
  have hzero : ∀ n : ℤ, f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=0 := by
    intro n
    have he : (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).re=z.re := by simp
    have hb := Complex.abs_re_le_norm (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
    rw [he] at hb
    exact hf _ (hz.trans hb)
  unfold verticalPeriodization
  simp_rw [hzero]
  exact tsum_zero

theorem physicalCentreQuotientPeriodization_zero_radial {k B : ℝ}
    (base : ℝ × ℝ) (f : ℂ → ℝ) (hf : ∀ z, B≤‖z‖ → f z=0)
    (t : ℝ) (θ : AddCircle (2*Real.pi)) (ht : B≤|k*(t-base.1)|) :
    physicalCentreQuotientPeriodization k base f (t,θ)=0 := by
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact verticalPeriodization_zero_of_abs_re f hf _ ht

end Steklov.Realization.Analytic
