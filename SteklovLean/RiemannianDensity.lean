module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open Matrix Module MeasureTheory MeasureTheory.Measure Bundle

noncomputable section

/-! ## 1. The square root of the Gram determinant is a density -/

namespace LinearMap.BilinForm

variable {M n : Type*} [AddCommGroup M] [Module ℝ M] [Fintype n] [DecidableEq n]


end LinearMap.BilinForm

/-! ## 2. The matrix of the metric in a basis is the Gram matrix -/

namespace LinearMap.BilinForm

variable {E n : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype n] [DecidableEq n]


end LinearMap.BilinForm

/-! ## 3. `√det g` is the volume of the unit cell -/


/-! ## 4. The Riemannian density of a frame -/

namespace Bundle.RiemannianMetric

variable {B : Type*} {E : B → Type*}
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]

/-- The fibrewise bilinear form of a Riemannian metric. -/
def bilinForm (g : RiemannianMetric E) (b : B) : LinearMap.BilinForm ℝ (E b) :=
  (g.inner b).toBilinForm

@[simp] theorem bilinForm_apply (g : RiemannianMetric E) (b : B) (v w : E b) :
    g.bilinForm b v w = g.inner b v w := rfl

variable [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [h : RiemannianBundle E] {n : Type*} [Fintype n] [DecidableEq n] {b : B}


end Bundle.RiemannianMetric

section AxiomCheck


end AxiomCheck
