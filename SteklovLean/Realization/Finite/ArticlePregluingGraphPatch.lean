module

public import SteklovLean.Realization.Finite.ArticlePregluingInterpolation
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! Local free-boundary geometry for the article's half-centre graph collars.

The literal vertical graph is passed through the exact sphere chart. At the
boundary axis, a zero first-coordinate derivative makes its transverse edge
derivative radial to the sphere, while the boundary curve derivative is
orthogonal to it. The two charted derivatives are nonzero. The outer
interpolation theorem supplies the tangential derivative from its proved
smoothness. This is local edge geometry; it does not assemble bridge and sheet
patches into the global pregluing. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff RealInnerProductSpace
open Topology

namespace SteklovLean.Realization.Finite

/-- The literal vertical graph point in the sphere chart's three-dimensional
Euclidean coordinates. -/
def articlePregluingVerticalGraphPoint (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ExteriorAmbient :=
  p.1 • EuclideanSpace.single 0 1 +
    p.2 • EuclideanSpace.single 1 1 +
    f p • EuclideanSpace.single 2 1


@[simp] theorem articlePregluingVerticalGraphPoint_coord0
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (articlePregluingVerticalGraphPoint f p).ofLp 0 = p.1 := by
  simp [articlePregluingVerticalGraphPoint]

@[simp] theorem articlePregluingVerticalGraphPoint_coord1
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (articlePregluingVerticalGraphPoint f p).ofLp 1 = p.2 := by
  simp [articlePregluingVerticalGraphPoint]

@[simp] theorem articlePregluingVerticalGraphPoint_coord2
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (articlePregluingVerticalGraphPoint f p).ofLp 2 = f p := by
  simp [articlePregluingVerticalGraphPoint]


/-- Horizontal coordinate recovery for a vertical graph. -/
def articlePregluingVerticalGraphProjection (X : ExteriorAmbient) : ℝ × ℝ :=
  (X.ofLp 0, X.ofLp 1)

@[simp] theorem articlePregluingVerticalGraphProjection_point
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    articlePregluingVerticalGraphProjection
      (articlePregluingVerticalGraphPoint f p) = p := by
  ext <;> simp [articlePregluingVerticalGraphProjection]


/-- A vertical graph restricted to a domain only needs continuity of its
height on that domain. The two horizontal coordinates still recover the
parameter continuously. -/
theorem articlePregluingVerticalGraphPoint_restrict_isEmbedding_of_continuousOn
    {f : ℝ × ℝ → ℝ} (D : Set (ℝ × ℝ)) (hf : ContinuousOn f D) :
    IsEmbedding (fun p : D => articlePregluingVerticalGraphPoint f p.1) := by
  have hgraphOn : ContinuousOn
      (fun p : ℝ × ℝ => articlePregluingVerticalGraphPoint f p) D := by
    unfold articlePregluingVerticalGraphPoint
    fun_prop
  have hgraph : Continuous
      (fun p : D => articlePregluingVerticalGraphPoint f p.1) :=
    continuousOn_iff_continuous_domRestrict.mp hgraphOn
  have hprojection : Continuous articlePregluingVerticalGraphProjection := by
    unfold articlePregluingVerticalGraphProjection
    fun_prop
  have hleft : IsEmbedding
      (articlePregluingVerticalGraphProjection ∘
        (fun p : D => articlePregluingVerticalGraphPoint f p.1)) := by
    simpa [Function.comp_def, articlePregluingVerticalGraphProjection] using
      (IsEmbedding.subtypeVal : IsEmbedding (fun p : D => p.1))
  exact IsEmbedding.of_comp hgraph hprojection hleft


/-- The source radial interpolation is a convex combination of its two graph
heights, so a common absolute height bound is preserved pointwise. -/
theorem articlePregluingGraphBlend_abs_le_of_abs_le
    {r₀ r₁ : ℝ} (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (B : ℝ)
    (hf : |f x| ≤ B) (hg : |g x| ≤ B) :
    |articlePregluingGraphBlend r₀ r₁ f g x| ≤ B := by
  have hw := articlePregluingRadialWeight_mem_Icc (r₀ := r₀) (r₁ := r₁) x
  have h1w : 0 ≤ 1 - articlePregluingRadialWeight r₀ r₁ x := by
    exact sub_nonneg.mpr hw.2
  have hf' := abs_le.mp hf
  have hg' := abs_le.mp hg
  rw [abs_le]
  constructor
  · calc
      -B = articlePregluingRadialWeight r₀ r₁ x * (-B) +
          (1 - articlePregluingRadialWeight r₀ r₁ x) * (-B) := by ring
      _ ≤ articlePregluingRadialWeight r₀ r₁ x * f x +
          (1 - articlePregluingRadialWeight r₀ r₁ x) * g x := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hf'.1 hw.1)
          (mul_le_mul_of_nonneg_left hg'.1 h1w)
  · calc
      articlePregluingGraphBlend r₀ r₁ f g x =
          articlePregluingRadialWeight r₀ r₁ x * f x +
            (1 - articlePregluingRadialWeight r₀ r₁ x) * g x := rfl
      _ ≤ articlePregluingRadialWeight r₀ r₁ x * B +
          (1 - articlePregluingRadialWeight r₀ r₁ x) * B := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hf'.2 hw.1)
          (mul_le_mul_of_nonneg_left hg'.2 h1w)
      _ = B := by ring


end SteklovLean.Realization.Finite


