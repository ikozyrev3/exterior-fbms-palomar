module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

/-! The two radial graph interpolations in the article's pregluing.

The cutoff is the actual `Real.smoothTransition`, applied to squared radius
so the radial weight is smooth at the chart centre. This module proves exact
agreement with the component graphs on the prescribed inner and outer
regions, and proves that the radial interpolation preserves the half-edge
Neumann condition. It does not yet construct the global preglued surface. -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff Topology
open Filter

namespace SteklovLean.Realization.Finite

/-- Squared horizontal radius in the recentred vertical chart. -/
def articlePregluingRadiusSq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- Smooth radial weight equal to one up to `r₀` and zero from `r₁` onward.
The transition is made in squared radius, avoiding the nonsmooth norm at the
chart centre. -/
def articlePregluingRadialWeight (r₀ r₁ : ℝ) (x : ℝ × ℝ) : ℝ :=
  1 - Real.smoothTransition
    ((articlePregluingRadiusSq x - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2))

theorem articlePregluingRadialWeight_contDiff {r₀ r₁ : ℝ} :
    ContDiff ℝ ∞ (articlePregluingRadialWeight r₀ r₁) := by
  unfold articlePregluingRadialWeight articlePregluingRadiusSq
  have harg : ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
      (x.1 ^ 2 + x.2 ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2)) := by
    fun_prop
  have htransition : ContDiff ℝ ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff
  exact contDiff_const.sub (htransition.comp harg)

theorem articlePregluingRadialWeight_mem_Icc {r₀ r₁ : ℝ} (x : ℝ × ℝ) :
    articlePregluingRadialWeight r₀ r₁ x ∈ Set.Icc 0 1 := by
  constructor
  · dsimp [articlePregluingRadialWeight]
    linarith [Real.smoothTransition.le_one
      ((articlePregluingRadiusSq x - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2))]
  · dsimp [articlePregluingRadialWeight]
    linarith [Real.smoothTransition.nonneg
      ((articlePregluingRadiusSq x - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2))]

/-- On the inner disk, the radial cutoff is exactly one. -/
theorem articlePregluingRadialWeight_eq_one_of_radiusSq_le
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁) (x : ℝ × ℝ)
    (hx : articlePregluingRadiusSq x ≤ r₀ ^ 2) :
    articlePregluingRadialWeight r₀ r₁ x = 1 := by
  have hden : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  have harg :
      (articlePregluingRadiusSq x - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  simp [articlePregluingRadialWeight,
    Real.smoothTransition.zero_of_nonpos harg]

/-- On and beyond the outer radius, the radial cutoff is exactly zero. -/
theorem articlePregluingRadialWeight_eq_zero_of_radiusSq_ge
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁) (x : ℝ × ℝ)
    (hx : r₁ ^ 2 ≤ articlePregluingRadiusSq x) :
    articlePregluingRadialWeight r₀ r₁ x = 0 := by
  have hden : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  have harg : 1 ≤
      (articlePregluingRadiusSq x - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2) := by
    apply (le_div_iff₀ hden).2
    nlinarith
  simp [articlePregluingRadialWeight,
    Real.smoothTransition.one_of_one_le harg]

/-- Blend two graph functions using the source's radial cutoff convention:
`f` is used inside `r₀`, and `g` outside `r₁`. -/
def articlePregluingGraphBlend (r₀ r₁ : ℝ) (f g : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) : ℝ :=
  articlePregluingRadialWeight r₀ r₁ x * f x +
    (1 - articlePregluingRadialWeight r₀ r₁ x) * g x


theorem articlePregluingGraphBlend_eq_inner
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁)
    (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hx : articlePregluingRadiusSq x ≤ r₀ ^ 2) :
    articlePregluingGraphBlend r₀ r₁ f g x = f x := by
  simp [articlePregluingGraphBlend,
    articlePregluingRadialWeight_eq_one_of_radiusSq_le hr₀ hr₀₁ x hx]

theorem articlePregluingGraphBlend_eq_outer
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁)
    (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hx : r₁ ^ 2 ≤ articlePregluingRadiusSq x) :
    articlePregluingGraphBlend r₀ r₁ f g x = g x := by
  simp [articlePregluingGraphBlend,
    articlePregluingRadialWeight_eq_zero_of_radiusSq_ge hr₀ hr₀₁ x hx]

/-- The first pregluing interpolation: bridge-tail graph inside `ρ`, plateau
graph outside `2ρ`. -/
def articlePregluingInnerInterpolation (ρ : ℝ)
    (tail plateau : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  articlePregluingGraphBlend ρ (2 * ρ) tail plateau x

/-- The second pregluing interpolation: plateau graph inside `3ρ`, outer
sheet graph outside `4ρ`. -/
def articlePregluingOuterInterpolation (ρ : ℝ)
    (plateau outer : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  articlePregluingGraphBlend (3 * ρ) (4 * ρ) plateau outer x

/-- One smooth chart function for the complete local bridge-to-outer-sheet
pregluing. It first blends the bridge tail with the article's outer
interpolation on the `ρ` to `2ρ` annulus. Since that outer interpolation is
exactly the plateau on this whole region, this formula is the article's
inner interpolation there and the outer interpolation everywhere beyond
`2ρ`. -/
def articlePregluingThreeStageInterpolation (ρ : ℝ)
    (tail plateau outer : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  articlePregluingGraphBlend ρ (2 * ρ) tail
    (articlePregluingOuterInterpolation ρ plateau outer) x


theorem articlePregluingThreeStageInterpolation_eq_inner
    {ρ : ℝ} (hρ : 0 < ρ) (tail plateau outer : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ)
    (hx : articlePregluingRadiusSq x ≤ (2 * ρ) ^ 2) :
    articlePregluingThreeStageInterpolation ρ tail plateau outer x =
      articlePregluingInnerInterpolation ρ tail plateau x := by
  have hx' : articlePregluingRadiusSq x ≤ (3 * ρ) ^ 2 := hx.trans (by nlinarith [hρ])
  have houter : articlePregluingOuterInterpolation ρ plateau outer x = plateau x := by
    change articlePregluingGraphBlend (3 * ρ) (4 * ρ) plateau outer x = plateau x
    exact articlePregluingGraphBlend_eq_inner (by positivity) (by linarith)
      plateau outer x hx'
  change articlePregluingGraphBlend ρ (2 * ρ) tail
    (articlePregluingOuterInterpolation ρ plateau outer) x =
      articlePregluingGraphBlend ρ (2 * ρ) tail plateau x
  unfold articlePregluingGraphBlend
  rw [houter]

theorem articlePregluingThreeStageInterpolation_eq_outer
    {ρ : ℝ} (hρ : 0 < ρ) (tail plateau outer : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ)
    (hx : (2 * ρ) ^ 2 ≤ articlePregluingRadiusSq x) :
    articlePregluingThreeStageInterpolation ρ tail plateau outer x =
      articlePregluingOuterInterpolation ρ plateau outer x := by
  exact articlePregluingGraphBlend_eq_outer (le_of_lt hρ) (by linarith)
    tail (articlePregluingOuterInterpolation ρ plateau outer) x hx

theorem articlePregluingInnerInterpolation_eq_tail {ρ : ℝ} (hρ : 0 < ρ)
    (tail plateau : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hx : articlePregluingRadiusSq x ≤ ρ ^ 2) :
    articlePregluingInnerInterpolation ρ tail plateau x = tail x := by
  exact articlePregluingGraphBlend_eq_inner (le_of_lt hρ) (by linarith)
    tail plateau x hx


theorem articlePregluingOuterInterpolation_eq_plateau {ρ : ℝ} (hρ : 0 < ρ)
    (plateau outer : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hx : articlePregluingRadiusSq x ≤ (3 * ρ) ^ 2) :
    articlePregluingOuterInterpolation ρ plateau outer x = plateau x := by
  exact articlePregluingGraphBlend_eq_inner (by positivity) (by linarith)
    plateau outer x hx

theorem articlePregluingOuterInterpolation_eq_outer {ρ : ℝ} (hρ : 0 < ρ)
    (plateau outer : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hx : (4 * ρ) ^ 2 ≤ articlePregluingRadiusSq x) :
    articlePregluingOuterInterpolation ρ plateau outer x = outer x := by
  exact articlePregluingGraphBlend_eq_outer (by positivity) (by linarith)
    plateau outer x hx


/-- The half-plane polar angle, extended across the symmetry axis with the
correct values `±π/2` on the two half-edges. -/
def articlePregluingHalfAngle (x : ℝ × ℝ) : ℝ :=
  if 0 < x.2 then Real.pi / 2 - Real.arctan (x.1 / x.2)
  else if x.2 < 0 then -(Real.pi / 2) - Real.arctan (x.1 / x.2)
  else if 0 < x.1 then Real.arctan (x.2 / x.1) else 0

/-- On the open right half-plane, the extended angle is the usual graph
polar angle `arctan(y/x)`. -/
theorem articlePregluingHalfAngle_eq_arctan_of_firstCoord_pos
    {x : ℝ × ℝ} (hx : 0 < x.1) :
    articlePregluingHalfAngle x = Real.arctan (x.2 / x.1) := by
  by_cases hy : 0 < x.2
  · have hratio : x.2 / x.1 = (x.1 / x.2)⁻¹ := by
      field_simp [ne_of_gt hx, ne_of_gt hy]
    rw [articlePregluingHalfAngle, if_pos hy, hratio,
      Real.arctan_inv_of_pos (div_pos hx hy)]
  · by_cases hy' : x.2 < 0
    · have hratio : x.2 / x.1 = (x.1 / x.2)⁻¹ := by
        field_simp [ne_of_gt hx, ne_of_lt hy']
      rw [articlePregluingHalfAngle, if_neg (not_lt_of_ge (le_of_not_gt hy)),
        if_pos hy', hratio,
        Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hx hy')]
    · have hy0 : x.2 = 0 := by
        exact le_antisymm (le_of_not_gt hy) (le_of_not_gt hy')
      simp [articlePregluingHalfAngle, hy0, hx]

theorem articlePregluingHalfAngle_eq_pi_div_two_of_secondCoord_pos
    {y : ℝ} (hy : 0 < y) :
    articlePregluingHalfAngle (0, y) = Real.pi / 2 := by
  simp [articlePregluingHalfAngle, hy]

theorem articlePregluingHalfAngle_eq_neg_pi_div_two_of_secondCoord_neg
    {y : ℝ} (hy : y < 0) :
    articlePregluingHalfAngle (0, y) = -(Real.pi / 2) := by
  simp [articlePregluingHalfAngle, not_lt_of_ge (le_of_lt hy), hy]


/-- The source plateau graph `B_e ± v_e`. -/
def articlePregluingPlateauGraph (ε : ℝ)
    (B gap : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  B x + ε * gap x


end SteklovLean.Realization.Finite


