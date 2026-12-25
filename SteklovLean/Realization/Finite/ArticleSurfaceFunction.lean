module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Regular functions on a surface in space: local restrictions of regular functions of
the ambient space. Near an immersed parametrization the parameters are such functions. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
variable {n : WithTop ℕ∞} {M P : Set ExteriorAmbient} {x : ExteriorAmbient}
  {f g : ExteriorAmbient → ℝ}

/-- Near `x` the function `f` on `M` is the restriction of a `C^n` function of the space. -/
def surfaceRegularAt (n : WithTop ℕ∞) (M : Set ExteriorAmbient) (f : ExteriorAmbient → ℝ)
    (x : ExteriorAmbient) : Prop :=
  ∃ G : ExteriorAmbient → ℝ, ContDiffAt ℝ n G x ∧ f =ᶠ[𝓝[M] x] G

theorem surfaceRegularAt.of_ambient (h : ContDiffAt ℝ n f x) : surfaceRegularAt n M f x :=
  ⟨f,h,EventuallyEq.rfl⟩


theorem surfaceRegularAt.contDiffWithinAt (h : surfaceRegularAt n M f x) (hx : x ∈ M) :
    ContDiffWithinAt ℝ n f M x := by
  obtain ⟨G,hG,e⟩ := h
  exact hG.contDiffWithinAt.congr_of_eventuallyEq e (e.self_of_nhdsWithin hx)

theorem surfaceRegularAt.add (hf : surfaceRegularAt n M f x) (hg : surfaceRegularAt n M g x) :
    surfaceRegularAt n M (fun y => f y + g y) x := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨fun y => F y + G y,hF.add hG,by filter_upwards [eF,eG] with y a b; rw [a,b]⟩

theorem surfaceRegularAt.mul (hf : surfaceRegularAt n M f x) (hg : surfaceRegularAt n M g x) :
    surfaceRegularAt n M (fun y => f y * g y) x := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨fun y => F y * G y,hF.mul hG,by filter_upwards [eF,eG] with y a b; rw [a,b]⟩

/-- The parameters of an immersion are locally regular functions of the space. -/
theorem immersion_local_parameters {Φ : Plane → ExteriorAmbient} {y : Plane} (hn : n ≠ 0)
    (hΦ : ContDiffAt ℝ n Φ y) (hi : Function.Injective (fderiv ℝ Φ y)) :
    ∃ Y : ExteriorAmbient → Plane, ContDiffAt ℝ n Y (Φ y) ∧ ∀ᶠ z in 𝓝 y, Y (Φ z) = z := by
  obtain ⟨L,hL⟩ := (fderiv ℝ Φ y).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let K := LinearMap.toContinuousLinearMap L
  let H : Plane → Plane := fun z => K (Φ z)
  have hH : ContDiffAt ℝ n H y := K.contDiff.contDiffAt.comp y hΦ
  have hd : HasFDerivAt H ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) :
      Plane →L[ℝ] Plane) y := by
    have h := K.hasFDerivAt.comp y (hΦ.differentiableAt hn).hasFDerivAt
    have e : K.comp (fderiv ℝ Φ y) = ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) :
        Plane →L[ℝ] Plane) := by
      apply ContinuousLinearMap.ext
      intro v
      exact LinearMap.congr_fun hL v
    rw [← e]
    exact h
  refine ⟨fun X => hH.localInverse hd hn (K X),?_,?_⟩
  · exact (hH.to_localInverse hd hn).comp (Φ y) K.contDiff.contDiffAt
  · exact hH.hasStrictFDerivAt' hd hn |>.eventually_left_inverse

/-- A function on the surface is regular when it is regular in the parameters of an
immersion whose image, over the domain `D`, is a neighbourhood in the surface. -/
theorem surfaceRegularAt.of_parameters {Φ : Plane → ExteriorAmbient} {y : Plane} {D : Set Plane}
    {φ : Plane → ℝ} (hn : n ≠ 0) (hΦ : ContDiffAt ℝ n Φ y)
    (hi : Function.Injective (fderiv ℝ Φ y)) (hφ : ContDiffAt ℝ n φ y)
    (hM : 𝓝[M] (Φ y) ≤ map Φ (𝓝[D] y)) (e : ∀ᶠ z in 𝓝[D] y, f (Φ z) = φ z) :
    surfaceRegularAt n M f (Φ y) := by
  obtain ⟨Y,hY,hl⟩ := immersion_local_parameters hn hΦ hi
  have e0 : Y (Φ y) = y := hl.self_of_nhds
  refine ⟨φ ∘ Y,(by rw [e0]; exact hφ : ContDiffAt ℝ n φ (Y (Φ y))).comp _ hY,?_⟩
  apply hM
  change ∀ᶠ z in 𝓝[D] y, f (Φ z) = φ (Y (Φ z))
  filter_upwards [e,hl.filter_mono nhdsWithin_le_nhds] with z h1 h2
  rw [h1,h2]

/-- The neighbourhood condition for an embedded patch which is a neighbourhood in `M`. -/
theorem patch_nhds_le {X : Type} [TopologicalSpace X] {G : X → ExteriorAmbient}
    (hG : IsInducing G) {Φ : Plane → ExteriorAmbient} {D : Set Plane} {q : X} {y : Plane}
    {lift : X → Plane} (hl : Tendsto lift (𝓝 q) (𝓝[D] y)) (e : ∀ᶠ p in 𝓝 q, Φ (lift p) = G p)
    (hM : range G ∈ 𝓝[M] (G q)) : 𝓝[M] (G q) ≤ map Φ (𝓝[D] y) := by
  have h1 : 𝓝[M] (G q) ≤ 𝓝[range G] (G q) := nhdsWithin_le_iff.mpr hM
  rw [← hG.map_nhds_eq] at h1
  refine h1.trans ?_
  intro S hS
  rw [mem_map] at hS ⊢
  filter_upwards [hl hS,e] with p h2 h3
  change G p ∈ S
  rw [← h3]
  exact h2

end SteklovLean.Realization.Finite.BridgeScale
