module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.Holder.SourceProductCLM
public import SteklovLean.Realization.Analytic.NeckC2HolderJet
public import SteklovLean.Realization.Analytic.NeckRadialInteriorCompatibility

@[expose] public section

/-! **prop:operator, lem:continuity: change of the length of a neck.** A `C³` change of variable `σ ↦ h σ` of the closed neck cylinders gives a bounded linear map `U ↦ U ∘ h` of the `C^{2,α}`
jets, by the chain rule, and of the sources. The bounds depend only on the bounds of the derivatives of `h`, not on the lengths. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_f46829ba_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A change of variable from the neck of half length `S₀` to that of half length `S`, with derivatives `h1`, `h2`. -/
structure NeckChange (S₀ S B : ℝ) (h h1 h2 : ℝ → ℝ) : Prop where
  mapsTo : ∀ x ∈ Icc (-S₀) S₀, h x ∈ Icc (-S) S
  deriv1 : ∀ x, HasDerivAt h (h1 x) x
  deriv2 : ∀ x, HasDerivAt h1 (h2 x) x
  one_le : 1 ≤ B
  bound1 : ∀ x, |h1 x| ≤ B
  bound2 : ∀ x, |h2 x| ≤ B
  lip2 : ∀ x y, |h2 x - h2 y| ≤ B * |x - y|

/-- A bounded Lipschitz function of `σ` as a Hölder function on the cylinder. -/
theorem bounded_lipschitz_holder {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) (hl : ∀ x y, |f x - f y| ≤ B * |x - y|) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {x y D : ℝ} (hD : |x - y| ≤ D) :
    |f x - f y| ≤ 2 * B * D ^ (α : ℝ) := by
  have h0 : 0 ≤ D := (abs_nonneg _).trans hD
  rcases le_total D 1 with h | h
  · have h1 : D ≤ D ^ (α : ℝ) := Real.self_le_rpow_of_le_one h0 h hα1
    have h2 := (hl x y).trans (mul_le_mul_of_nonneg_left (hD.trans h1) hB)
    have h3 : 0 ≤ B * D ^ (α : ℝ) := by positivity
    linarith
  · have h1 : 1 ≤ D ^ (α : ℝ) := Real.one_le_rpow h α.coe_nonneg
    have h2 := abs_sub (f x) (f y)
    nlinarith [hb x, hb y]

def heightWeight (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f) (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) (hl : ∀ x y, |f x - f y| ≤ B * |x - y|) : Source (AngularCylinder S) α :=
  ofBounded (BoundedContinuousFunction.ofNormedAddCommGroup (fun p : AngularCylinder S => f p.1.val) (hf.comp (continuous_subtype_val.comp continuous_fst)) B fun p => hb _) (2 * B)
    fun p q => bounded_lipschitz_holder hB hb hl hα1 (le_max_left (dist p.1 q.1) _)

section weight
variable {S : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f) (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) (hl : ∀ x y, |f x - f y| ≤ B * |x - y|)


theorem norm_heightWeight_le : ‖heightWeight S hα1 hf hB hb hl‖ ≤ 2 * B :=
  (norm_ofBounded_le _ (by positivity) _).trans (max_le ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => (hb _).trans (by linarith)) le_rfl)
end weight

namespace NeckChange
variable {S₀ S B : ℝ} {h h1 h2 : ℝ → ℝ} (H : NeckChange S₀ S B h h1 h2)
include H

theorem lip (x y : ℝ) : |h x - h y| ≤ B * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h1) (s := univ) (x := y) (y := x) (C := B) (fun z _ => (H.deriv1 z).hasDerivWithinAt) (fun z _ => H.bound1 z) convex_univ (mem_univ _) (mem_univ _)
  exact this

theorem lip1 (x y : ℝ) : |h1 x - h1 y| ≤ B * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h1) (f' := h2) (s := univ) (x := y) (y := x) (C := B) (fun z _ => (H.deriv2 z).hasDerivWithinAt) (fun z _ => H.bound2 z) convex_univ (mem_univ _) (mem_univ _)
  exact this

theorem continuous0 : Continuous h := continuous_iff_continuousAt.mpr fun x => (H.deriv1 x).continuousAt
theorem continuous1 : Continuous h1 := continuous_iff_continuousAt.mpr fun x => (H.deriv2 x).continuousAt
theorem continuous2 : Continuous h2 := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨B, zero_le_one.trans H.one_le⟩) fun x y => ?_).continuous
  exact H.lip2 x y

section source
variable {Y : Type*} [MetricSpace Y]

/-- The map of the points of the cylinders; `Y` is the circle or the closed half circle. -/
def point (p : (Icc (-S₀) S₀ × Y)) : (Icc (-S) S × Y) := (⟨h p.1.val, H.mapsTo _ p.1.2⟩, p.2)

theorem continuous_point : Continuous (H.point (Y := Y)) := ((H.continuous0.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd

theorem dist_point (p q : (Icc (-S₀) S₀ × Y)) : dist (H.point p) (H.point q) ≤ B * dist p q := by
  have hB := H.one_le
  refine max_le ((H.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) _) (by linarith))) ?_
  exact (le_max_right (dist p.1 q.1) _).trans (le_mul_of_one_le_left (dist_nonneg (x := p) (y := q)) hB)

section
variable {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
include hα1

theorem holder_point (q : Source (Icc (-S) S × Y) α) (x y : (Icc (-S₀) S₀ × Y)) : |values q (H.point x) - values q (H.point y)| ≤ B * ‖q‖ * dist x y ^ (α : ℝ) := by
  have hB := H.one_le
  refine (values_holder_bound q _ _).trans ?_
  have h3 : dist (H.point x) (H.point y) ^ (α : ℝ) ≤ B * dist x y ^ (α : ℝ) := by
    refine (Real.rpow_le_rpow dist_nonneg (H.dist_point x y) α.coe_nonneg).trans ?_
    rw [Real.mul_rpow (by linarith) dist_nonneg]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hB hα1).trans_eq (Real.rpow_one B)) (Real.rpow_nonneg dist_nonneg _)
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg q)).trans_eq (by ring)

/-- **`q ↦ q ∘ h` on the sources of a neck.** -/
def sourceCLM : Source (Icc (-S) S × Y) α →L[ℝ] Source (Icc (-S₀) S₀ × Y) α :=
  LinearMap.mkContinuous
    { toFun := fun q => ofBounded ((values q).compContinuous ⟨H.point, H.continuous_point⟩) (B * ‖q‖) (H.holder_point hα1 q)
      map_add' := fun u v => source_ext fun _ => rfl
      map_smul' := fun c u => source_ext fun _ => rfl } B fun q => by
    have hB := H.one_le
    have hn := norm_nonneg q
    refine (norm_ofBounded_le ((values q).compContinuous ⟨H.point, H.continuous_point⟩) (by positivity) (H.holder_point hα1 q)).trans (max_le ?_ le_rfl)
    exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => (abs_values_le_norm q _).trans (le_mul_of_one_le_left hn hB)


theorem norm_sourceCLM_apply_le (q : Source (Icc (-S) S × Y) α) : ‖H.sourceCLM hα1 q‖ ≤ B * ‖q‖ :=
  (ContinuousLinearMap.le_opNorm _ q).trans (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (zero_le_one.trans H.one_le) _) (norm_nonneg q))
end
end source

variable {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
include hα1

/-- Multiplication by `h'` and `h''`. -/
def weight1 : Source (AngularCylinder S₀) α →L[ℝ] Source (AngularCylinder S₀) α := sourceProductCLM (heightWeight S₀ hα1 H.continuous1 (zero_le_one.trans H.one_le) H.bound1 H.lip1)
def weight2 : Source (AngularCylinder S₀) α →L[ℝ] Source (AngularCylinder S₀) α := sourceProductCLM (heightWeight S₀ hα1 H.continuous2 (zero_le_one.trans H.one_le) H.bound2 H.lip2)

theorem weight1_values (q : Source (AngularCylinder S₀) α) (p : AngularCylinder S₀) : values (H.weight1 hα1 q) p = h1 p.1.val * values q p := rfl
theorem weight2_values (q : Source (AngularCylinder S₀) α) (p : AngularCylinder S₀) : values (H.weight2 hα1 q) p = h2 p.1.val * values q p := rfl

theorem norm_weight1_le (q : Source (AngularCylinder S₀) α) : ‖H.weight1 hα1 q‖ ≤ 4 * B * ‖q‖ := by
  refine (ContinuousLinearMap.le_opNorm _ q).trans (mul_le_mul_of_nonneg_right ((norm_sourceProductCLM_le _).trans ?_) (norm_nonneg q))
  linarith [norm_heightWeight_le (S := S₀) hα1 H.continuous1 (zero_le_one.trans H.one_le) H.bound1 H.lip1]
theorem norm_weight2_le (q : Source (AngularCylinder S₀) α) : ‖H.weight2 hα1 q‖ ≤ 4 * B * ‖q‖ := by
  refine (ContinuousLinearMap.le_opNorm _ q).trans (mul_le_mul_of_nonneg_right ((norm_sourceProductCLM_le _).trans ?_) (norm_nonneg q))
  linarith [norm_heightWeight_le (S := S₀) hα1 H.continuous2 (zero_le_one.trans H.one_le) H.bound2 H.lip2]

/-- The jet of `U ∘ h`: `u`, `h' u_σ`, `u_φ`, `h'² u_σσ + h'' u_σ`, `h' u_σφ`, `u_φφ`. -/
def ambient (U : NeckC2HolderAmbient S α) : NeckC2HolderAmbient S₀ α :=
  (H.sourceCLM hα1 U.1, H.weight1 hα1 (H.sourceCLM hα1 U.2.1), H.sourceCLM hα1 U.2.2.1,
    H.weight1 hα1 (H.weight1 hα1 (H.sourceCLM hα1 U.2.2.2.1)) + H.weight2 hα1 (H.sourceCLM hα1 U.2.1), H.weight1 hα1 (H.sourceCLM hα1 U.2.2.2.2.1), H.sourceCLM hα1 U.2.2.2.2.2)

omit H hα1 in
theorem radial_values {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (u : Source (AngularCylinder S) α) (x : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) : neckRadialExtension hS u θ x.val = values u (x, θ) :=
  intervalExtension_on_interval (by linarith : -S ≤ S) (neckSourceHeightSliceCLM S α θ u) x

omit H hα1 in
theorem continuous_radial {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (u : Source (AngularCylinder S) α) (θ : AddCircle (2 * Real.pi)) : Continuous (neckRadialExtension hS u θ) :=
  continuous_intervalExtension (by linarith : -S ≤ S) (neckSourceHeightSliceCLM S α θ u)

omit hα1 in
/-- The chain rule in the open neck. -/
theorem chain (hS : 0 ≤ S) {u v : Source (AngularCylinder S) α} (hu : (u, v) ∈ neckRadialCompatibleSubmodule hS α) (θ : AddCircle (2 * Real.pi)) {x : ℝ} (hx : x ∈ Ioo (-S₀) S₀) :
    HasDerivAt (fun y => neckRadialExtension hS u θ (h y)) (h1 x * neckRadialExtension hS v θ (h x)) x := by
  have hx' := H.mapsTo x (Ioo_subset_Icc_self hx)
  have d := neckRadialCompatible_hasDerivWithinAt hS u v hu ⟨h x, hx'⟩ θ
  rw [← radial_values hS v ⟨h x, hx'⟩ θ] at d
  have d2 := d.comp x ((H.deriv1 x).hasDerivWithinAt (s := Icc (-S₀) S₀)) H.mapsTo
  exact (d2.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).congr_deriv (mul_comm _ _)

theorem ambient_mem (hS₀ : 0 ≤ S₀) (hS : 0 ≤ S) {U : NeckC2HolderAmbient S α} (hU : U ∈ neckC2JetSubmodule hS α) : H.ambient hα1 U ∈ neckC2JetSubmodule hS₀ α := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := (mem_neckC2JetSubmodule_iff hS U).mp hU
  have c0 := H.continuous0
  have c1 := H.continuous1
  have c2 := H.continuous2
  have val (u : Source (AngularCylinder S) α) (x : Icc (-S₀) S₀) (θ : AddCircle (2 * Real.pi)) : values (H.sourceCLM hα1 u) (x, θ) = neckRadialExtension hS u θ (h x.val) :=
    (radial_values hS u ⟨h x.val, H.mapsTo _ x.2⟩ θ).symm
  have cr (u : Source (AngularCylinder S) α) (θ : AddCircle (2 * Real.pi)) : Continuous fun x => neckRadialExtension hS u θ (h x) := (continuous_radial hS u θ).comp c0
  refine (mem_neckC2JetSubmodule_iff hS₀ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact neckRadialCompatible_of_interior hS₀ _ _ fun θ => ⟨⟨_, cr U.1 θ⟩, ⟨_, c1.mul (cr U.2.1 θ)⟩, fun x => val _ x θ, fun x => congrArg (h1 x.val * ·) (val _ x θ), fun x hx => H.chain hS g0 θ hx⟩
  · refine neckRadialCompatible_of_interior hS₀ _ _ fun θ => ⟨⟨_, c1.mul (cr U.2.1 θ)⟩, ⟨_, (c1.mul (c1.mul (cr U.2.2.2.1 θ))).add (c2.mul (cr U.2.1 θ))⟩, fun x => congrArg (h1 x.val * ·) (val _ x θ), fun x => ?_, fun x hx => ?_⟩
    · exact congrArg₂ (· + ·) (congrArg (h1 x.val * ·) (congrArg (h1 x.val * ·) (val _ x θ))) (congrArg (h2 x.val * ·) (val _ x θ))
    · exact ((H.deriv2 x).mul (H.chain hS g1 θ hx)).congr_deriv (add_comm _ _)
  · exact neckRadialCompatible_of_interior hS₀ _ _ fun θ => ⟨⟨_, cr U.2.2.1 θ⟩, ⟨_, c1.mul (cr U.2.2.2.2.1 θ)⟩, fun x => val _ x θ, fun x => congrArg (h1 x.val * ·) (val _ x θ), fun x hx => H.chain hS g2 θ hx⟩
  · exact neckAngularCompatible_of_hasDerivAt S₀ _ _ fun t θ => neckAngularCompatible_hasDerivAt S _ _ g3 ⟨h t.val, H.mapsTo _ t.2⟩ θ
  · exact neckAngularCompatible_of_hasDerivAt S₀ _ _ fun t θ => (neckAngularCompatible_hasDerivAt S _ _ g4 ⟨h t.val, H.mapsTo _ t.2⟩ θ).const_mul (h1 t.val)
  · exact neckAngularCompatible_of_hasDerivAt S₀ _ _ fun t θ => neckAngularCompatible_hasDerivAt S _ _ g5 ⟨h t.val, H.mapsTo _ t.2⟩ θ

theorem norm_ambient_le (U : NeckC2HolderAmbient S α) : ‖H.ambient hα1 U‖ ≤ 20 * B ^ 3 * ‖U‖ := by
  have hB := H.one_le
  have hU := norm_nonneg U
  have c (j : Fin 6) := norm_neckC2CoordinateLinear_le S α j U
  have s (j : Fin 6) : ‖H.sourceCLM hα1 (neckC2CoordinateLinear S α j U)‖ ≤ B * ‖U‖ := (H.norm_sourceCLM_apply_le hα1 _).trans (mul_le_mul_of_nonneg_left (c j) (by linarith))
  have b2 : B ≤ B ^ 2 := le_self_pow₀ hB (by norm_num)
  have b3 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  have e0 (j : Fin 6) : ‖H.sourceCLM hα1 (neckC2CoordinateLinear S α j U)‖ ≤ 20 * B ^ 3 * ‖U‖ := (s j).trans (mul_le_mul_of_nonneg_right (by nlinarith) hU)
  have w1 (j : Fin 6) : ‖H.weight1 hα1 (H.sourceCLM hα1 (neckC2CoordinateLinear S α j U))‖ ≤ 4 * B ^ 2 * ‖U‖ :=
    (H.norm_weight1_le hα1 _).trans ((mul_le_mul_of_nonneg_left (s j) (by linarith)).trans_eq (by ring))
  have e1 (j : Fin 6) : ‖H.weight1 hα1 (H.sourceCLM hα1 (neckC2CoordinateLinear S α j U))‖ ≤ 20 * B ^ 3 * ‖U‖ := (w1 j).trans (mul_le_mul_of_nonneg_right (by nlinarith) hU)
  have e3 : ‖H.weight1 hα1 (H.weight1 hα1 (H.sourceCLM hα1 (neckC2CoordinateLinear S α 3 U))) + H.weight2 hα1 (H.sourceCLM hα1 (neckC2CoordinateLinear S α 1 U))‖ ≤ 20 * B ^ 3 * ‖U‖ := by
    refine (norm_add_le _ _).trans ?_
    have t1 := (H.norm_weight1_le hα1 (H.weight1 hα1 (H.sourceCLM hα1 (neckC2CoordinateLinear S α 3 U)))).trans (mul_le_mul_of_nonneg_left (w1 3) (by linarith))
    have t2 := (H.norm_weight2_le hα1 (H.sourceCLM hα1 (neckC2CoordinateLinear S α 1 U))).trans (mul_le_mul_of_nonneg_left (s 1) (by linarith))
    have t3 := mul_le_mul_of_nonneg_right b3 hU
    nlinarith
  exact max_le (e0 0) (max_le (e1 1) (max_le (e0 2) (max_le e3 (max_le (e1 4) (e0 5)))))

/-- **`U ↦ U ∘ h` on the `C^{2,α}` jets of a neck.** -/
def jetCLM (hS₀ : 0 ≤ S₀) (hS : 0 ≤ S) : NeckC2HolderJet hS α →L[ℝ] NeckC2HolderJet hS₀ α :=
  LinearMap.mkContinuous
    { toFun := fun U => ⟨H.ambient hα1 U.val, H.ambient_mem hα1 hS₀ hS U.2⟩
      map_add' := fun U V => Subtype.ext (by
        change H.ambient hα1 (U.val + V.val) = H.ambient hα1 U.val + H.ambient hα1 V.val
        simp only [ambient, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
        simp only [Prod.mk.injEq, true_and, and_true]
        abel)
      map_smul' := fun c U => Subtype.ext (by
        change H.ambient hα1 (c • U.val) = c • H.ambient hα1 U.val
        simp only [ambient, Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, smul_add]) } (20 * B ^ 3) fun U => H.norm_ambient_le hα1 U.val

theorem norm_jetCLM_le (hS₀ : 0 ≤ S₀) (hS : 0 ≤ S) : ‖H.jetCLM hα1 hS₀ hS‖ ≤ 20 * B ^ 3 :=
  LinearMap.mkContinuous_norm_le _ (by have := H.one_le; positivity) _

end NeckChange


end Steklov.Realization.Analytic.Neck
