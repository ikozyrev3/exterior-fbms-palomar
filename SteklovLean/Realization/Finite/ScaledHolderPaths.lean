module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mean-value control along an ACTUAL curve lying entirely in the original
domain. The derivative of the composed field is derived by the true chain
rule; no image estimate, extension or prescribed composite derivative is assumed. -/
theorem norm_image_sub_le_along_curve (s : Set E) {f : E → F}
    (hf : DifferentiableOn ℝ f s) {γ : ℝ → E}
    (hγ : DifferentiableOn ℝ γ (Icc (0 : ℝ) 1))
    (hmap : MapsTo γ (Icc (0 : ℝ) 1) s) {M L : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ s, ‖fderivWithin ℝ f s x‖ ≤ M)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin γ (Icc (0 : ℝ) 1) t‖ ≤ L) :
    ‖f (γ 1)-f (γ 0)‖ ≤ M*L := by
  have hchain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (hf (γ t) (hmap ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      (hγ t ht).hasDerivWithinAt hmap
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(fderivWithin ℝ f s (γ t)) (derivWithin γ (Icc (0 : ℝ) 1) t)‖ ≤ M*L := by
    calc
      _ ≤ ‖fderivWithin ℝ f s (γ t)‖ * ‖derivWithin γ (Icc (0 : ℝ) 1) t‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖derivWithin γ (Icc (0 : ℝ) 1) t‖ :=
        mul_le_mul_of_nonneg_right (hb _ (hmap ht)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed t ht) hM
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hchain hbound
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [Function.comp_apply,sub_zero,norm_one,mul_one] using h

/-- Explicit bounded-turning smooth curves: this is a condition on actual
source geometry only. Proving it for a domain is a separate geometric task. -/
def HasControlledPaths (s : Set E) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → E,
    MapsTo γ (Icc (0 : ℝ) 1) s ∧ γ 0 = x ∧ γ 1 = y ∧
    DifferentiableOn ℝ γ (Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin γ (Icc (0 : ℝ) 1) t‖ ≤ C*dist x y


/-- A curve domain may be a lower-dimensional subset of the original
source. The derivative ALWAYS remains the original source derivative;
no equality of derivatives on a circle and annulus is assumed. -/
theorem HasControlledPaths.norm_image_sub_le_on {s t : Set E} {C : ℝ}
    (hp : HasControlledPaths t C) (hts : t ⊆ s) {f : E → F}
    (hf : DifferentiableOn ℝ f s) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ s, ‖fderivWithin ℝ f s x‖ ≤ M)
    {x y : E} (hx : x ∈ t) (hy : y ∈ t) : ‖f x-f y‖ ≤ (M*C)*dist x y := by
  obtain ⟨γ,hmap,h0,h1,hγ,hspeed⟩ := hp.2 y hy x hx
  have h := norm_image_sub_le_along_curve s hf hγ (fun q hq => hts (hmap hq)) hM hb hspeed
  simpa only [h0,h1,dist_comm y x,mul_assoc] using h


/-- Jordan's sine inequality gives a uniform angular/chord bound on every
short circle arc, including antipodal endpoints. -/
theorem short_angle_le_chord {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| ≤ (Real.pi/2) * ‖Complex.exp (Complex.I * (θ : ℂ))-1‖ := by
  have hh : |θ/2| ≤ Real.pi/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hθ (by norm_num)
  have hj := Real.mul_abs_le_abs_sin hh
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
  field_simp at hmul
  nlinarith

/-- The literal exponential arc, parametrized on [0,1]. -/
def rotationArc (θ t : ℝ) : ℂ := Complex.exp (((t*θ : ℝ) : ℂ)*Complex.I)

theorem rotationArc_hasDerivAt (θ t : ℝ) :
    HasDerivAt (rotationArc θ) (rotationArc θ t * ((θ : ℂ)*Complex.I)) t := by
  unfold rotationArc
  simpa only [rotationArc,Complex.ofReal_mul,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul,mul_assoc] using
    (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (θ : ℂ)).mul_const Complex.I).cexp

theorem rotationArc_norm (θ t : ℝ) : ‖rotationArc θ t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I (t*θ)

/-- Actual within-velocity has norm |theta| even at BOTH endpoints. -/
theorem rotationArc_speed (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (rotationArc θ) (Icc (0 : ℝ) 1) t‖ = |θ| := by
  rw [(rotationArc_hasDerivAt θ t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one t ht)]
  simp only [norm_mul,rotationArc_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    mul_one,one_mul]

/-- The ACTUAL short circular arc has speed bounded by pi/2 times its
original endpoint chord; this is proved geometry, not a path hypothesis. -/
theorem rotationArc_speed_le_chord {θ : ℝ} (hθ : |θ| ≤ Real.pi)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (rotationArc θ) (Icc (0 : ℝ) 1) t‖ ≤
      (Real.pi/2)*dist (rotationArc θ 0) (rotationArc θ 1) := by
  rw [rotationArc_speed θ ht]
  have he0 : rotationArc θ 0 = 1 := by simp [rotationArc]
  have he1 : rotationArc θ 1 = Complex.exp (Complex.I*(θ : ℂ)) := by
    simp only [rotationArc,one_mul,mul_comm Complex.I]
  rw [he0,he1,dist_comm,dist_eq_norm]
  exact short_angle_le_chord hθ

/-- The actual rotated radius circle arc, in the original chart plane. -/
def circleArc (z : ℂ) (θ t : ℝ) : ℂ := z * rotationArc θ t

theorem circleArc_norm (z : ℂ) (θ t : ℝ) : ‖circleArc z θ t‖ = ‖z‖ := by
  simp only [circleArc,norm_mul,rotationArc_norm,mul_one]

theorem circleArc_hasDerivAt (z : ℂ) (θ t : ℝ) :
    HasDerivAt (circleArc z θ) (z*(rotationArc θ t*((θ : ℂ)*Complex.I))) t :=
  (rotationArc_hasDerivAt θ t).const_mul z

theorem circleArc_speed (z : ℂ) (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (circleArc z θ) (Icc (0 : ℝ) 1) t‖ = ‖z‖*|θ| := by
  rw [(circleArc_hasDerivAt z θ t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one t ht)]
  simp only [norm_mul,rotationArc_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    mul_one,one_mul]

/-- Endpoint-chord control is independent of the radius and start direction. -/
theorem circleArc_speed_le_chord (z : ℂ) {θ : ℝ} (hθ : |θ| ≤ Real.pi)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (circleArc z θ) (Icc (0 : ℝ) 1) t‖ ≤
      (Real.pi/2)*dist (circleArc z θ 0) (circleArc z θ 1) := by
  rw [circleArc_speed z θ ht]
  have he : dist (circleArc z θ 0) (circleArc z θ 1) =
      ‖z‖*dist (rotationArc θ 0) (rotationArc θ 1) := by
    rw [dist_eq_norm,dist_eq_norm,circleArc,circleArc,← mul_sub,norm_mul]
  rw [he]
  have h := mul_le_mul_of_nonneg_left (rotationArc_speed_le_chord hθ ht) (norm_nonneg z)
  rw [rotationArc_speed θ ht] at h
  nlinarith [h]

theorem circleArc_start (z : ℂ) (θ : ℝ) : circleArc z θ 0 = z := by
  simp [circleArc,rotationArc]

/-- The argument of the actual quotient chooses a short arc ending at ANY
point on the same circle; no endpoint identity is assumed. -/
theorem circleArc_end_arg {z w : ℂ} (hz : z ≠ 0) (hn : ‖w‖ = ‖z‖) :
    circleArc z (Complex.arg (w/z)) 1 = w := by
  have hq : ‖w/z‖ = 1 := by rw [norm_div,hn,div_self (norm_ne_zero_iff.mpr hz)]
  have he := Complex.norm_mul_exp_arg_mul_I (w/z)
  rw [hq,Complex.ofReal_one,one_mul] at he
  simp only [circleArc,rotationArc,one_mul]
  rw [he]
  exact mul_div_cancel₀ w hz

/-- Every pair on an actual positive-radius circle is joined by an actual
smooth curve on that circle, with universal turning factor pi/2. -/
theorem sphere_hasControlledPaths {R : ℝ} (hR : 0 < R) :
    HasControlledPaths (Metric.sphere (0 : ℂ) R) (Real.pi/2) := by
  refine ⟨(half_pos Real.pi_pos).le,?_⟩
  intro z hz w hw
  have hzN : ‖z‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  have hwN : ‖w‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hw
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzN]; exact hR.ne')
  let θ := Complex.arg (w/z)
  have h0 := circleArc_start z θ
  have h1 := circleArc_end_arg hz0 (hwN.trans hzN.symm)
  refine ⟨circleArc z θ,?_,h0,h1,?_,?_⟩
  · intro t ht
    simpa only [Metric.mem_sphere,dist_zero_right,circleArc_norm] using hzN
  · intro t ht
    exact (circleArc_hasDerivAt z θ t).differentiableAt.differentiableWithinAt
  · intro t ht
    have h := circleArc_speed_le_chord z (Complex.abs_arg_le_pi (w/z)) ht
    simpa only [circleArc_start,h1] using h

end SteklovLean.Realization.Finite.ScaledHolder


