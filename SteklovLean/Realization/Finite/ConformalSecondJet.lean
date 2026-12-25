module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! Tangential contraction of the second derivative of a conformal map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The differentiated conformality identity in a fixed direction. -/
theorem conformalMap_secondJet_pair
    {f : E → F} {lam : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hl : DifferentiableAt ℝ lam x)
    (hconf : ∀ᶠ y in 𝓝 x, ∀ u v : E,
      inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y v) = lam y * inner ℝ u v)
    (a b c : E) :
    inner ℝ ((fderiv ℝ (fderiv ℝ f) x a) b) (fderiv ℝ f x c) +
      inner ℝ (fderiv ℝ f x b) ((fderiv ℝ (fderiv ℝ f) x a) c) =
        fderiv ℝ lam x a * inner ℝ b c := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ (fun y => fderiv ℝ f y b) x :=
    hd.clm_apply (differentiableAt_const _)
  have hc : DifferentiableAt ℝ (fun y => fderiv ℝ f y c) x :=
    hd.clm_apply (differentiableAt_const _)
  have he : (fun y => inner ℝ (fderiv ℝ f y b) (fderiv ℝ f y c)) =ᶠ[𝓝 x]
      (fun y => lam y * inner ℝ b c) := hconf.mono fun y hy => hy b c
  have h := congrArg (fun D : E →L[ℝ] ℝ => D a) he.fderiv_eq
  rw [fderiv_inner_apply ℝ hb hc, fderiv_fun_mul hl (differentiableAt_const _)] at h
  simp only [fderiv_const_apply, zero_apply, add_apply, smul_apply,
    smul_eq_mul, mul_zero, zero_add] at h
  have hbc : fderiv ℝ (fun y => fderiv ℝ f y b) x =
      (fderiv ℝ (fderiv ℝ f) x).flip b := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hcc : fderiv ℝ (fun y => fderiv ℝ f y c) x =
      (fderiv ℝ (fderiv ℝ f) x).flip c := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hbc, hcc] at h
  simpa only [ContinuousLinearMap.flip_apply, real_inner_comm, add_comm,
    mul_comm] using h

/-- The tangential part of the second derivative is determined by the
logarithmic conformal scale. -/
theorem conformalMap_secondJet_tangent
    {f : E → F} {lam : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hl : DifferentiableAt ℝ lam x)
    (hconf : ∀ᶠ y in 𝓝 x, ∀ u v : E,
      inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y v) = lam y * inner ℝ u v)
    (a b c : E) :
    2 * inner ℝ ((fderiv ℝ (fderiv ℝ f) x a) b) (fderiv ℝ f x c) =
      fderiv ℝ lam x a * inner ℝ b c + fderiv ℝ lam x b * inner ℝ a c -
      fderiv ℝ lam x c * inner ℝ a b := by
  have h1 := conformalMap_secondJet_pair hf hl hconf a b c
  have h2 := conformalMap_secondJet_pair hf hl hconf b a c
  have h3 := conformalMap_secondJet_pair hf hl hconf c a b
  have hs := (hf.isSymmSndFDerivAt (by norm_num)).eq
  rw [hs b a] at h2
  rw [hs c a, hs c b] at h3
  simp only [real_inner_comm] at h1 h2 h3 ⊢
  linarith

/-- Squared conformal scale of the rational sphere chart. -/
def sphereChartEuclideanScale (Y : ExteriorAmbient) : ℝ := (sphereChartDenom Y ^ 2)⁻¹


/-- In equal dimensions the tangential contraction determines the whole
second jet when the derivative is surjective. -/
theorem conformalMap_secondJet_eq
    {f : E → F} {lam : E → ℝ} {x g : E}
    (hf : ContDiffAt ℝ 2 f x) (hl : DifferentiableAt ℝ lam x)
    (hconf : ∀ᶠ y in 𝓝 x, ∀ u v : E,
      inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y v) = lam y * inner ℝ u v)
    (hg : ∀ v, fderiv ℝ lam x v = 2 * lam x * inner ℝ g v)
    (hsurj : Function.Surjective (fderiv ℝ f x))
    (a b : E) :
    (fderiv ℝ (fderiv ℝ f) x a) b =
      fderiv ℝ f x (inner ℝ g a • b + inner ℝ g b • a - inner ℝ a b • g) := by
  apply sub_eq_zero.mp
  apply (@inner_self_eq_zero ℝ _ _ _).mp
  have hcx : ∀ u v, inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) = lam x * inner ℝ u v :=
    hconf.self_of_nhds
  have hinner (d : F) : inner ℝ d
      ((fderiv ℝ (fderiv ℝ f) x a) b -
        fderiv ℝ f x (inner ℝ g a • b + inner ℝ g b • a - inner ℝ a b • g)) = 0 := by
    obtain ⟨v,hv⟩ := hsurj d
    subst d
    have hh := conformalMap_secondJet_tangent hf hl hconf a b v
    rw [hg a, hg b, hg v] at hh
    simp only [inner_sub_right, map_sub, map_add, map_smul, inner_add_right,
      real_inner_smul_right, hcx]
    simp only [real_inner_comm] at hh ⊢
    linarith
  exact hinner _

/-- The chart's actual second derivative on the unit ball is the
conformal Christoffel expression, with the explicit logarithmic scale. -/
theorem sphereChart_secondJet_eq
    (Y a b : ExteriorAmbient) (hY : ‖Y‖ < 1) :
    (fderiv ℝ (fderiv ℝ sphereChart) Y a) b =
      (fderiv ℝ sphereChart Y)
        (inner ℝ (-(sphereChartDenom Y)⁻¹ •
            (-(sphereChartXAxis) + (1/2 : ℝ) • Y)) a • b +
          inner ℝ (-(sphereChartDenom Y)⁻¹ •
            (-(sphereChartXAxis) + (1/2 : ℝ) • Y)) b • a -
          inner ℝ a b • (-(sphereChartDenom Y)⁻¹ •
            (-(sphereChartXAxis) + (1/2 : ℝ) • Y))) := by
  have hd := (sphereChartDenom_pos_of_norm_lt_one Y hY).ne'
  let g := -(sphereChartDenom Y)⁻¹ • (-(sphereChartXAxis) + (1/2 : ℝ) • Y)
  have hf : ContDiffAt ℝ 2 sphereChart Y :=
    (sphereChart_contDiffAt_of_denom_ne Y hd).of_le (by simp)
  have hl : DifferentiableAt ℝ sphereChartEuclideanScale Y :=
    ((sphereChartDenom_contDiff.contDiffAt.pow 2).inv (pow_ne_zero _ hd)).differentiableAt
      (by simp)
  have he : ∀ᶠ Z in 𝓝 Y, sphereChartDenom Z ≠ 0 :=
    sphereChartDenom_contDiff.continuous.continuousAt.eventually_ne hd
  have hconf : ∀ᶠ Z in 𝓝 Y, ∀ u v,
      inner ℝ (fderiv ℝ sphereChart Z u) (fderiv ℝ sphereChart Z v) =
        sphereChartEuclideanScale Z * inner ℝ u v := by
    filter_upwards [he] with Z hZ u v
    rw [sphereChart_fderiv_inner Z u v hZ]
    simp [sphereChartEuclideanScale, div_eq_mul_inv, mul_comm]
  have hsurj : Function.Surjective (fderiv ℝ sphereChart Y) := by
    have hnot : sphereChart Y + sphereChartXAxis ≠ 0 := by
      have h := sphereChart_addXAxis_norm_sq_eq_four_div Y hY
      intro hh
      rw [hh, norm_zero] at h
      have : 0 < sphereChartDenom Y := sphereChartDenom_pos_of_norm_lt_one Y hY
      have := div_pos (by norm_num : (0 : ℝ) < 4) this
      linarith
    have hi := (sphereChartInverse_contDiffAt_of_not_southPole (sphereChart Y) hnot)
    have hright : (fun Z => sphereChart (sphereChartInverse Z)) =ᶠ[𝓝 (sphereChart Y)] id := by
      have ho : ∀ᶠ Z in 𝓝 (sphereChart Y), Z + sphereChartXAxis ≠ 0 :=
        (continuous_id.add continuous_const).continuousAt.eventually_ne hnot
      filter_upwards [ho] with Z hZ
      exact sphereChart_rightInverse Z hZ
    have hinv := (hi.differentiableAt (by simp)).hasFDerivAt
    have hc : sphereChartInverse (sphereChart Y) = Y :=
      sphereChartInverse_leftInverse Y hY
    have hcomp := ((hf.differentiableAt (by norm_num)).hasFDerivAt)
    rw [← hc] at hcomp
    have h := (hcomp.comp (sphereChart Y) hinv).congr_of_eventuallyEq hright.symm
    have heq := h.unique (hasFDerivAt_id (sphereChart Y))
    rw [hc] at heq
    intro z
    refine ⟨fderiv ℝ sphereChartInverse (sphereChart Y) z, ?_⟩
    exact congrArg (fun L : ExteriorAmbient →L[ℝ] ExteriorAmbient => L z) heq
  have hg : ∀ v, fderiv ℝ sphereChartEuclideanScale Y v =
      2 * sphereChartEuclideanScale Y * inner ℝ g v := by
    intro v
    have hn := (sphereChartDenom_contDiff.contDiffAt (x := Y)).differentiableAt (by simp)
    unfold sphereChartEuclideanScale
    have hden : HasFDerivAt sphereChartDenom
        (-sphereChartFirstCoordinateCLM + (1/2 : ℝ) • innerSL ℝ Y) Y := by
      have h := (((hasFDerivAt_const (x := Y) (c := (1 : ℝ))).sub
        sphereChartFirstCoordinateCLM.hasFDerivAt).add
        ((hasStrictFDerivAt_norm_sq Y).hasFDerivAt.const_mul (1/4 : ℝ)))
      change HasFDerivAt (fun Z : ExteriorAmbient => 1 - Z.ofLp 0 + (1/4 : ℝ) * ‖Z‖^2) _ Y at h
      apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_fderiv
      · ext v
        simp [sphereChartFirstCoordinateCLM, innerSL_apply_apply, smul_eq_mul]
        <;> ring
      · intro Z
        unfold sphereChartDenom
        ring
    have hh := (hasDerivAt_inv (pow_ne_zero 2 hd)).comp_hasFDerivAt Y (hden.pow 2)
    rw [show fderiv ℝ (fun Z => (sphereChartDenom Z ^ 2)⁻¹) Y = _ from hh.fderiv]
    have haxis : inner ℝ sphereChartXAxis v = v.ofLp 0 := by
      simp [sphereChartXAxis, EuclideanSpace.inner_single_left]
    simp only [smul_apply, add_apply, neg_apply, innerSL_apply_apply,
      real_inner_smul_left, inner_add_left, inner_neg_left, haxis, g, smul_eq_mul]
    have hv : sphereChartFirstCoordinateCLM v = v.ofLp 0 := rfl
    rw [hv]
    field_simp [hd]
    <;> ring
  exact conformalMap_secondJet_eq hf hl hconf hg hsurj a b

/-- Normal contraction of the chart's second jet on orthogonal tangent
vectors. This is the term added to a graph's Euclidean second form. -/
theorem sphereChart_secondJet_normal
    (Y a b n : ExteriorAmbient) (hY : ‖Y‖ < 1)
    (hna : inner ℝ n a = 0) (hnb : inner ℝ n b = 0) :
    inner ℝ (fderiv ℝ sphereChart Y n)
      ((fderiv ℝ (fderiv ℝ sphereChart) Y a) b) =
      -(sphereChartEuclideanScale Y * inner ℝ a b) *
        inner ℝ (-(sphereChartDenom Y)⁻¹ •
          (-sphereChartXAxis + (1/2 : ℝ) • Y)) n := by
  rw [sphereChart_secondJet_eq Y a b hY,
    sphereChart_fderiv_inner Y n _ (sphereChartDenom_pos_of_norm_lt_one Y hY).ne']
  have h₁ : inner ℝ n a = 0 := hna
  have h₂ : inner ℝ n b = 0 := hnb
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h₁, h₂,
    mul_zero, zero_add, zero_sub, sphereChartEuclideanScale]
  rw [real_inner_comm n (-(sphereChartDenom Y)⁻¹ •
    (-sphereChartXAxis + (1/2 : ℝ) • Y))]
  simp only [real_inner_smul_right, inner_add_right, inner_neg_right]
  ring

end SteklovLean.Realization.Finite


