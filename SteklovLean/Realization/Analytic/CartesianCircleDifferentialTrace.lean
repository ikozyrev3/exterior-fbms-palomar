module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.CartesianCircleTraceDerivatives
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection
public import SteklovLean.Realization.Analytic.NormedCircleDerivativeControl
public import SteklovLean.Realization.Analytic.RealPolarDerivatives

@[expose] public section

/-! Genuine differential fields on the actual quotient circle, with
classical chain rules and quantitative gradient Holder control. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_9fb2e879_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def cartesianCircleTracePoint (base : ℝ×ℝ) (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ×ℝ :=
  base+(r*circleCosine (2*Real.pi) 1 θ,r*circleSine (2*Real.pi) 1 θ)

def cartesianCircleTraceVelocity (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ×ℝ :=
  (-r*circleSine (2*Real.pi) 1 θ,r*circleCosine (2*Real.pi) 1 θ)

def cartesianCircleTraceAcceleration (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ×ℝ :=
  (-r*circleCosine (2*Real.pi) 1 θ,-r*circleSine (2*Real.pi) 1 θ)

theorem cartesianCircleTracePoint_real (base : ℝ×ℝ) (r x : ℝ) :
    cartesianCircleTracePoint base r (x : AddCircle (2*Real.pi))=base+realPolarPoint r x := by
  simp only [cartesianCircleTracePoint,realPolarPoint,circleFirstCosine_real,circleFirstSine_real]

theorem cartesianCircleTraceVelocity_real (r x : ℝ) :
    cartesianCircleTraceVelocity r (x : AddCircle (2*Real.pi))=realPolarAngular r x := by
  simp only [cartesianCircleTraceVelocity,realPolarAngular,circleFirstCosine_real,circleFirstSine_real]

theorem cartesianCircleTraceAcceleration_real (r x : ℝ) :
    cartesianCircleTraceAcceleration r (x : AddCircle (2*Real.pi))=(-r*Real.cos x,-r*Real.sin x) := by
  simp only [cartesianCircleTraceAcceleration,circleFirstCosine_real,circleFirstSine_real]

theorem norm_cartesianCircleTraceVelocity_le (r : ℝ) (θ : AddCircle (2*Real.pi)) :
    ‖cartesianCircleTraceVelocity r θ‖≤|r| := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [cartesianCircleTraceVelocity_real]
  exact norm_realPolarAngular_le r x

theorem norm_cartesianCircleTraceAcceleration_le (r : ℝ) (θ : AddCircle (2*Real.pi)) :
    ‖cartesianCircleTraceAcceleration r θ‖≤|r| := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [cartesianCircleTraceAcceleration_real]
  change ‖(-r) • realPolarRadial x‖≤|r|
  rw [norm_smul,Real.norm_eq_abs,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg r) (norm_realPolarRadial_le x)

theorem cartesianCircleTraceVelocity_hasDerivAt (r x : ℝ) :
    HasDerivAt (fun y : ℝ => cartesianCircleTraceVelocity r (y : AddCircle (2*Real.pi)))
      (cartesianCircleTraceAcceleration r (x : AddCircle (2*Real.pi))) x := by
  simpa only [cartesianCircleTraceVelocity_real,cartesianCircleTraceAcceleration_real] using
    realPolarAngular_hasDerivAt r x

def cartesianCircleTraceFirst (u : (ℝ×ℝ)→ℝ) (base : ℝ×ℝ) (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceVelocity r θ)

def cartesianCircleTraceSecond (u : (ℝ×ℝ)→ℝ) (base : ℝ×ℝ) (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
    (cartesianCircleTraceVelocity r θ) (cartesianCircleTraceVelocity r θ)+
  fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceAcceleration r θ)

theorem cartesianCircleTrace_value_hasDerivAt {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r x : ℝ}
    (hu : ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r (x : AddCircle (2*Real.pi)))) :
    HasDerivAt (fun y : ℝ => u (cartesianCircleTracePoint base r (y : AddCircle (2*Real.pi))))
      (cartesianCircleTraceFirst u base r (x : AddCircle (2*Real.pi))) x := by
  rw [cartesianCircleTracePoint_real] at hu
  have h : HasDerivAt (fun y => u (base+realPolarPoint r y))
      (fderiv ℝ u (base+realPolarPoint r x) (realPolarAngular r x)) x :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      ((realPolarPoint_angular_hasDerivAt r x).const_add base)
  simpa only [cartesianCircleTracePoint_real,cartesianCircleTraceFirst,cartesianCircleTraceVelocity_real] using! h

theorem cartesianCircleTrace_gradient_hasDerivAt {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r x : ℝ}
    (hu : ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r (x : AddCircle (2*Real.pi)))) :
    HasDerivAt (fun y : ℝ => fderiv ℝ u (cartesianCircleTracePoint base r (y : AddCircle (2*Real.pi))))
      (fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r (x : AddCircle (2*Real.pi)))
        (cartesianCircleTraceVelocity r (x : AddCircle (2*Real.pi)))) x := by
  rw [cartesianCircleTracePoint_real] at hu
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) (base+realPolarPoint r x) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)
  have h : HasDerivAt (fun y => fderiv ℝ u (base+realPolarPoint r y))
      (fderiv ℝ (fderiv ℝ u) (base+realPolarPoint r x) (realPolarAngular r x)) x :=
    hdf.hasFDerivAt.comp_hasDerivAt x ((realPolarPoint_angular_hasDerivAt r x).const_add base)
  simpa only [cartesianCircleTracePoint_real,cartesianCircleTraceVelocity_real] using! h

theorem cartesianCircleTrace_first_hasDerivAt {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r x : ℝ}
    (hu : ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r (x : AddCircle (2*Real.pi)))) :
    HasDerivAt (fun y : ℝ => cartesianCircleTraceFirst u base r (y : AddCircle (2*Real.pi)))
      (cartesianCircleTraceSecond u base r (x : AddCircle (2*Real.pi))) x :=
  (cartesianCircleTrace_gradient_hasDerivAt hu).clm_apply (cartesianCircleTraceVelocity_hasDerivAt r x)

theorem cartesianCircleTrace_gradient_lipschitz {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r H : ℝ}
    (hu : ∀ θ, ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r θ))
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (θ φ : AddCircle (2*Real.pi)) :
    ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)-fderiv ℝ u (cartesianCircleTracePoint base r φ)‖≤
      (H*|r|)*dist θ φ := by
  apply normed_circle_lipschitz_of_derivative_bound
    (fun ψ => fderiv ℝ u (cartesianCircleTracePoint base r ψ))
    (fun ψ => fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r ψ) (cartesianCircleTraceVelocity r ψ))
    (fun x => cartesianCircleTrace_gradient_hasDerivAt (hu (x : AddCircle (2*Real.pi)))) _ θ φ
  intro ψ
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hH ψ) (norm_cartesianCircleTraceVelocity_le r ψ) (norm_nonneg _)
      ((norm_nonneg _).trans (hH ψ)))

theorem cartesianCircleTrace_gradient_holder {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r H G : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hu : ∀ θ, ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r θ))
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G)
    (θ φ : AddCircle (2*Real.pi)) :
    ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)-fderiv ℝ u (cartesianCircleTracePoint base r φ)‖≤
      (2*G+H*|r|)*dist θ φ^(α : ℝ) :=
  normed_bounded_lipschitz_holder hα1 _ ((norm_nonneg _).trans (hG 0))
    (mul_nonneg ((norm_nonneg _).trans (hH 0)) (abs_nonneg r)) hG
    (cartesianCircleTrace_gradient_lipschitz hu hH) θ φ

end Steklov.Realization.Analytic
