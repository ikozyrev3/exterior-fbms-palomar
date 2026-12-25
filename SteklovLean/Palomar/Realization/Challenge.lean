module
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Exterior free-boundary minimal surfaces of every type with at least two ends

I. Kozyrev, "Exterior free-boundary minimal surfaces of every topological type with at least two ends", Theorem A (`thm:main`), stated with Mathlib only.

For all `ℓ ≥ 2`, `b ≥ 1` and `γ ≥ 0` there is a connected, orientable, properly embedded minimal surface outside the open unit ball
of `ℝ³` which meets the unit sphere orthogonally along its boundary, has `ℓ` ends, `b` boundary components and genus `γ`, finite
total curvature, and parallel catenoidal ends of multiplicity one.

`MainSurfaceWitness` lists the properties of the surface, `MainTheorem` is the statement, `main_theorem` is the target.
The section "How the definitions are written" of `README.md` explains how the definitions are related to those of the article.
-/
@[expose] public section
open scoped ContDiff ContMDiff Manifold RealInnerProductSpace
noncomputable section
namespace RealizationChallenge
open Manifold

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev SurfaceModel : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2) :=
  modelWithCornersEuclideanHalfSpace 2
/-- A smooth immersion of the smooth surface `M`, possibly with boundary, into Euclidean three-space. -/
structure SurfaceImmersion (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] where
  toFun : M → Space
  isImmersion : IsImmersion SurfaceModel 𝓘(ℝ, Space) ∞ toFun

/-- The image of `v` under the differential of `X` in the preferred chart at `p`. The derivative is taken within
the model half-plane, so it is the one-sided derivative at a boundary point. -/
noncomputable def chartTangent {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) (v : Plane) : Space :=
  fderivWithin ℝ (X.toFun ∘ (extChartAt SurfaceModel p).symm)
    (Set.range SurfaceModel) (extChartAt SurfaceModel p p) v

/-- With `u = X₁`, `v = X₂` this is `|v|² X₁₁ - ⟪u, v⟫ (X₁₂ + X₂₁) + |u|² X₂₂`. Its normal part is the mean curvature
vector multiplied by the determinant of the first fundamental form. -/
noncomputable def meanCurvatureNumerator {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) : Space := by
  let f := X.toFun ∘ (extChartAt SurfaceModel p).symm
  let q := extChartAt SurfaceModel p p
  let e₁ : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₂ : Plane := WithLp.toLp 2 ![0, (1 : ℝ)]
  let u := chartTangent X p e₁
  let v := chartTangent X p e₂
  let h a b := fderivWithin ℝ
    (fun y ↦ fderivWithin ℝ f (Set.range SurfaceModel) y a)
    (Set.range SurfaceModel) q b
  exact (inner ℝ v v) • h e₁ e₁ -
    (inner ℝ u v) • (h e₁ e₂ + h e₂ e₁) + (inner ℝ u u) • h e₂ e₂

/-- The mean curvature vanishes at every interior point: the normal part of `meanCurvatureNumerator` is zero. -/
def IsMinimal {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) : Prop :=
  ∀ p, ¬ SurfaceModel.IsBoundaryPoint p →
    meanCurvatureNumerator X p ∈ Submodule.span ℝ
      {chartTangent X p (WithLp.toLp 2 ![(1 : ℝ), 0]),
       chartTangent X p (WithLp.toLp 2 ![0, (1 : ℝ)])}
/-- The free boundary condition at the boundary point `p`. The tangent vector `outwardConormal` has a unit image which is
orthogonal to the unit sphere, and a curve in `M` starts at `p` with the opposite velocity and does not enter the ball.
These data force the image of `outwardConormal` to be `-X p`, the condition `η = -X` of the article. -/
structure ExteriorFreeBoundaryPointData {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) (p : M) where
  boundary_point : SurfaceModel.IsBoundaryPoint p
  position_unit : ‖X.toFun p‖ = 1
  outwardConormal : TangentSpace SurfaceModel p
  conormal_unit :
    ‖mvfderiv SurfaceModel X.toFun p outwardConormal‖ = 1
  freeBoundary_orthogonal : ∀ w : Space,
    (inner ℝ (X.toFun p) w : ℝ) = 0 →
      (inner ℝ (mvfderiv SurfaceModel X.toFun p outwardConormal) w : ℝ) = 0
  inwardCurve : ℝ → M
  inwardCurve_zero : inwardCurve 0 = p
  inwardCurve_ambient_hasDerivWithinAt :
    HasDerivWithinAt (X.toFun ∘ inwardCurve)
      (-(mvfderiv SurfaceModel X.toFun p outwardConormal))
      (Set.Ici 0) 0
  exterior_domain :
    IsLocalMinOn (fun t ↦ ‖X.toFun (inwardCurve t)‖ ^ 2) (Set.Ici 0) 0

/-- The closed exterior `|x| ≥ 1` of the open unit ball. -/
def Exterior : Set Space := {x | 1 ≤ ‖x‖}

/-- The closed exterior as a space, the target of the proper map. -/
abbrev ExteriorPoint := {x : Space // x ∈ Exterior}
/-- The immersion as a map into the closed exterior. -/
def exteriorMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (hX : ∀ p, X.toFun p ∈ Exterior) : M → ExteriorPoint :=
  fun p => ⟨X.toFun p, hX p⟩
/-- The immersion maps into the closed exterior, is proper as a map into it, is injective, and meets the unit sphere exactly
at the boundary points of `M`. -/
structure ExteriorImmersionData {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) where
  maps_to_exterior : ∀ p, X.toFun p ∈ Exterior
  proper : IsProperMap (exteriorMap X maps_to_exterior)
  injective : Function.Injective X.toFun
  unit_sphere_preimage : ∀ p,
    ‖X.toFun p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p

/-- The point of the graph of `f` over `x`. -/
def graphPoint (f : Plane → ℝ) (x : Plane) : Space :=
  WithLp.toLp 2 ![x 0, x 1, f x]
/-- The open exterior of a disk in the horizontal coordinate plane. -/
abbrev PositiveExteriorBase (R : ℝ) := {x : Plane // R < ‖x‖}
/-- A regular end of multiplicity one. After the isometry `frame` of the space the open set `endSet` of `M` is the graph of the
smooth function `f` over the exterior of a disk, covered once by the homeomorphism `chart`, and
`f = growth * log r + verticalConstant + O(1/r)`. That `endSet` is an end of `M` is stated in `MainSurfaceWitness`. -/
structure ArticleRegularGraphEnd {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) where
  R : ℝ
  hR : 0 < R
  f : Plane → ℝ
  smooth : ContDiffOn ℝ ∞ f {x : Plane | R < ‖x‖}
  growth : ℝ
  verticalConstant : ℝ
  remainderConstant : ℝ
  remainderConstant_nonneg : 0 ≤ remainderConstant
  value_asymptotic : ∀ x : Plane, R ≤ ‖x‖ →
    |f x - (growth * Real.log ‖x‖ + verticalConstant)| ≤ remainderConstant / ‖x‖
  endSet : Set M
  endSet_open : IsOpen endSet
  chart : PositiveExteriorBase R ≃ₜ endSet
  frame : Space ≃ᵃⁱ[ℝ] Space
  immersion_chart : ∀ x, frame (X.toFun (chart x : M)) = graphPoint f x.1
/-- An end is catenoidal if its logarithmic growth is not zero. -/
def IsCatenoidalArticleEnd {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Prop :=
  E.growth ≠ 0
/-- The gradient of `f` tends to zero, so in the coordinates of `frame` the limiting tangent plane is horizontal. -/
def ArticleRegularGraphEnd.HasHorizontalGradientLimit {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, ∀ x : Plane, S ≤ ‖x‖ → ‖fderiv ℝ E.f x‖ < ε
/-- A normal of the limiting tangent plane: the vertical vector, carried back by the linear part of `frame`. -/
def ArticleRegularGraphEnd.limitingNormal {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Space :=
  E.frame.linearIsometryEquiv.symm (WithLp.toLp 2 ![0, 0, 1])
/-- All ends have limiting tangent planes, and these planes are parallel. -/
def HasParallelLimitingPlanes {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M}
    {ℓ : ℕ} (E : Fin ℓ → ArticleRegularGraphEnd X) : Prop :=
  (∀ i, (E i).HasHorizontalGradientLimit) ∧
    ∃ n : Space, n ≠ 0 ∧ ∀ i, ∃ c : ℝ, c ≠ 0 ∧
      (E i).limitingNormal = c • n
/-- The first singular homology group with rational coefficients. -/
abbrev FirstHomology (M : Type) [TopologicalSpace M] :=
  (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of M))
/-- The first rational homology has dimension `2γ`. For a closed connected orientable surface this says that the genus is `γ`. -/
def HasHomologicalGenus (M : Type) [TopologicalSpace M] (γ : ℕ) : Prop :=
  Nonempty (FirstHomology M ≃ₗ[ℚ] (Fin (2 * γ) → ℚ))

/-! ### The compactification and its genus

`K` is a compact surface with `b` boundary circles and `ℓ` marked points (punctures) off the boundary. A disk is glued to each
boundary circle, and the genus is read on the resulting closed surface. -/
/-- The standard unit circle as a subspace of the Euclidean plane. -/
abbrev UnitCircle := Metric.sphere (0 : Plane) 1

/-- The closed unit disk as a subspace of the Euclidean plane. -/
abbrev ClosedUnitDisk := Metric.closedBall (0 : Plane) 1
/-- The inclusion of the unit circle in the closed unit disk. -/
def circleToDisk (z : UnitCircle) : ClosedUnitDisk :=
  ⟨z.1, Metric.sphere_subset_closedBall z.2⟩
/-- `b` disjoint embedded circles and `ℓ` distinct points off these circles in a compact connected Hausdorff space. -/
structure MarkedCompactificationData (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M] (ℓ b : ℕ) where
  boundary : Set M
  boundaryParam : Fin b → UnitCircle → M
  boundaryParam_continuous : ∀ i, Continuous (boundaryParam i)
  boundaryParam_injective : ∀ i, Function.Injective (boundaryParam i)
  boundaryParam_disjoint : ∀ ⦃i j : Fin b⦄, i ≠ j →
    Disjoint (Set.range (boundaryParam i)) (Set.range (boundaryParam j))
  boundary_eq : boundary = ⋃ i : Fin b, Set.range (boundaryParam i)
  puncture : Fin ℓ → M
  puncture_injective : Function.Injective puncture
  puncture_not_boundary : ∀ i, puncture i ∉ boundary

namespace MarkedCompactificationData

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] {ℓ b : ℕ}
/-- The disjoint union of the space and of `b` closed disks. -/
abbrev CappingCarrier (M : Type) [TopologicalSpace M] (b : ℕ) :=
  M ⊕ (Fin b × ClosedUnitDisk)
/-- A point of the `i`-th circle is identified with the point of the boundary of the `i`-th disk with the same parameter. -/
def cappingStep (D : MarkedCompactificationData M ℓ b) :
    CappingCarrier M b → CappingCarrier M b → Prop
  | Sum.inl x, Sum.inr (i, z) =>
      ∃ w : UnitCircle, x = D.boundaryParam i w ∧ z = circleToDisk w
  | _, _ => False
theorem cappingStep_source_unique (D : MarkedCompactificationData M ℓ b)
    {x y z : CappingCarrier M b} (hxy : cappingStep D x y)
    (hxz : cappingStep D x z) : y = z := by
  cases x with
  | inr x => exact (hxy : False).elim
  | inl x =>
    cases y with
    | inl y => exact (hxy : False).elim
    | inr p => cases z with
      | inl z => exact (hxz : False).elim
      | inr q =>
        rcases hxy with ⟨w,hxw,hpw⟩
        rcases hxz with ⟨v,hxv,hqv⟩
        have hi : p.1 = q.1 := by
          by_contra hne
          exact Set.disjoint_left.mp (D.boundaryParam_disjoint hne)
            ⟨w,hxw.symm⟩ ⟨v,hxv.symm⟩
        have hwv : w = v := D.boundaryParam_injective p.1
          (hxw.symm.trans (by simpa [hi] using hxv))
        exact congrArg Sum.inr (Prod.ext hi (by
          calc p.2 = circleToDisk w := hpw
               _ = circleToDisk v := by rw [hwv]
               _ = q.2 := hqv.symm))

theorem cappingStep_target_unique (D : MarkedCompactificationData M ℓ b)
    {x y z : CappingCarrier M b} (hxz : cappingStep D x z)
    (hyz : cappingStep D y z) : x = y := by
  cases x with
  | inr x => exact (hxz : False).elim
  | inl x => cases y with
    | inr y => exact (hyz : False).elim
    | inl y => cases z with
      | inl z => exact (hxz : False).elim
      | inr q =>
        rcases hxz with ⟨w,hxw,hqw⟩
        rcases hyz with ⟨v,hyv,hqv⟩
        have hwv : w = v := Subtype.ext (by
          simpa [circleToDisk] using
            congrArg (fun q : ClosedUnitDisk => (q : Plane)) (hqw.symm.trans hqv))
        exact congrArg Sum.inl (hxw.trans (by rw [hwv]; exact hyv.symm))

theorem cappingStep_comp_impossible (D : MarkedCompactificationData M ℓ b)
    {x y z : CappingCarrier M b} (hxy : cappingStep D x y)
    (hyz : cappingStep D y z) : False := by
  cases x <;> cases y <;> cases z <;> first | exact (hxy : False) | exact (hyz : False)

theorem cappingStep_cross_impossible (D : MarkedCompactificationData M ℓ b)
    {x y z : CappingCarrier M b} (hxy : cappingStep D y x)
    (hzy : cappingStep D z y) : False := by
  cases x <;> cases y <;> cases z <;> first | exact (hxy : False) | exact (hzy : False)

theorem cappingRelation_trans (D : MarkedCompactificationData M ℓ b)
    {x y z : CappingCarrier M b}
    (hxy : x = y ∨ cappingStep D x y ∨ cappingStep D y x)
    (hyz : y = z ∨ cappingStep D y z ∨ cappingStep D z y) :
    x = z ∨ cappingStep D x z ∨ cappingStep D z x := by
  rcases hxy with rfl | hxy | hyx
  · exact hyz
  · rcases hyz with rfl | hyz | hzy
    · exact Or.inr (Or.inl hxy)
    · exact False.elim (cappingStep_comp_impossible D hxy hyz)
    · exact Or.inl (cappingStep_target_unique D hxy hzy)
  · rcases hyz with rfl | hyz | hzy
    · exact Or.inr (Or.inr hyx)
    · exact Or.inl (cappingStep_source_unique D hyx hyz)
    · exact False.elim (cappingStep_cross_impossible D hyx hzy)
/-- The equivalence relation of the gluing. -/
def cappingSetoid (D : MarkedCompactificationData M ℓ b) :
    Setoid (CappingCarrier M b) where
  r x y := x = y ∨ cappingStep D x y ∨ cappingStep D y x
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact Or.inl rfl
    · intro x y h
      rcases h with heq | hxy | hyx
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr hxy)
      · exact Or.inr (Or.inl hyx)
    · intro x y z hxy hyz
      exact cappingRelation_trans D hxy hyz
/-- The space with a disk glued to each circle. -/
abbrev CappedSpace (D : MarkedCompactificationData M ℓ b) :=
  Quotient (cappingSetoid D)
/-- The genus of the space with the disks is `γ`. -/
def HasCappedHomologicalGenus (D : MarkedCompactificationData M ℓ b)
    (γ : ℕ) : Prop :=
  HasHomologicalGenus (CappedSpace D) γ

end MarkedCompactificationData
namespace MarkedCompactificationData
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  [ConnectedSpace K] [T2Space K] {ℓ b : ℕ}
/-- The space without its punctures. -/
abbrev PuncturedCarrier (D : MarkedCompactificationData K ℓ b) :=
  {x : K // x ∉ Set.range D.puncture}
end MarkedCompactificationData
/-- `M` is homeomorphic to `K` without the punctures, and the boundary points of `M` correspond to the `b` circles. -/
structure SurfaceCompactification {M : Type} [TopologicalSpace M]
    [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K]
    [T2Space K] {ℓ b : ℕ} (D : MarkedCompactificationData K ℓ b) where
  sourceHomeomorph : M ≃ₜ MarkedCompactificationData.PuncturedCarrier D
  boundary_iff : ∀ p, SurfaceModel.IsBoundaryPoint p ↔
    (sourceHomeomorph p).val ∈ D.boundary

/-- `M` is conformally equivalent to `K` without the punctures: the identification is smooth, and it carries a smooth
Riemannian metric of `K` to the metric induced by the immersion, multiplied by a smooth positive function. -/
structure ConformalCompactification {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]
    {K : Type} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K]
    [T2Space K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold SurfaceModel ∞ K] {ℓ b : ℕ}
    {D : MarkedCompactificationData K ℓ b} (X : SurfaceImmersion M)
    (C : SurfaceCompactification X D) where
  metric : Bundle.ContMDiffRiemannianMetric SurfaceModel ∞ Plane
    (fun p : K => TangentSpace SurfaceModel p)
  inclusion_smooth : ContMDiff SurfaceModel SurfaceModel ∞
    (fun p => (C.sourceHomeomorph p).val)
  scale : M → ℝ
  scale_smooth : ContMDiff SurfaceModel 𝓘(ℝ, ℝ) ∞ scale
  scale_pos : ∀ p, 0 < scale p
  metric_conformal : ∀ p v w,
    metric.inner ((C.sourceHomeomorph p).val)
      (mfderiv SurfaceModel SurfaceModel (fun q => (C.sourceHomeomorph q).val) p v)
      (mfderiv SurfaceModel SurfaceModel (fun q => (C.sourceHomeomorph q).val) p w) =
    scale p * inner ℝ (mvfderiv SurfaceModel X.toFun p v)
      (mvfderiv SurfaceModel X.toFun p w)

/-! ### The second fundamental form and the total curvature

The derivatives are taken within the model half-plane, so they are the one-sided derivatives at boundary points. `|A|²` is the sum
of the squared norms of the normal parts of the second derivatives in an orthonormal frame of the induced metric. The immersion
is injective, so the integral over `M` is the integral over the image with respect to the two-dimensional Hausdorff measure. -/

/-- The second derivative of the immersion in the preferred chart at `p`. -/
noncomputable def chartHessian {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) (v w : Plane) : Space :=
  fderivWithin ℝ
    (fun y => fderivWithin ℝ
      (X.toFun ∘ (extChartAt SurfaceModel p).symm)
      (Set.range SurfaceModel) y v)
    (Set.range SurfaceModel) (extChartAt SurfaceModel p p) w

/-- The differential of the immersion in the preferred chart at `p`. -/
noncomputable def chartDifferential {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) : Plane →L[ℝ] Space :=
  fderivWithin ℝ (X.toFun ∘ (extChartAt SurfaceModel p).symm)
    (Set.range SurfaceModel) (extChartAt SurfaceModel p p)

/-- The tangent plane of the image at `X p`. -/
noncomputable def chartTangentImage {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) : Submodule ℝ Space :=
  LinearMap.range (chartDifferential X p).toLinearMap

def chartFrameE₁ : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
def chartFrameE₂ : Plane := WithLp.toLp 2 ![0, (1 : ℝ)]

/-- `e₂` minus its projection to `e₁` in the metric induced by `D`. -/
noncomputable def chartFrameW (D : Plane →L[ℝ] Space) : Plane :=
  chartFrameE₂ -
    ((inner ℝ (D chartFrameE₁) (D chartFrameE₂)) / ‖D chartFrameE₁‖ ^ 2) • chartFrameE₁

/-- `e₁`, normalized in the metric induced by `D`. The case of the zero norm does not occur for an immersion. -/
noncomputable def chartFrameFirst (D : Plane →L[ℝ] Space) : Plane :=
  if ‖D chartFrameE₁‖ = 0 then chartFrameE₁
  else (‖D chartFrameE₁‖⁻¹) • chartFrameE₁

/-- `chartFrameW D`, normalized in the metric induced by `D`. -/
noncomputable def chartFrameSecond (D : Plane →L[ℝ] Space) : Plane :=
  if ‖D (chartFrameW D)‖ = 0 then chartFrameE₂
  else (‖D (chartFrameW D)‖⁻¹) • chartFrameW D

/-- The orthonormal frame of the induced metric obtained from `e₁, e₂` by the Gram--Schmidt process. -/
noncomputable def orthonormalChartCoords {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) : Fin 2 → Plane :=
  fun i => if i = 0 then chartFrameFirst (chartDifferential X p)
    else chartFrameSecond (chartDifferential X p)

/-- The second fundamental form with values in the normal line. -/
noncomputable def chartSecondFundamentalNormal {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) (v w : Plane) : Space :=
  (chartTangentImage X p)ᗮ.starProjection (chartHessian X p v w)

/-- `|A|²` at `p`. -/
noncomputable def chartSecondFundamentalNormSq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    ‖chartSecondFundamentalNormal X p
      (orthonormalChartCoords X p i) (orthonormalChartCoords X p j)‖ ^ 2

/-- `|A|²` as a function on the image. The preimage of a point is unique because the immersion is injective. -/
noncomputable def curvatureDensityOnImage {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (_G : ExteriorImmersionData X) (y : Space) : ℝ := by
  classical
  exact if hy : y ∈ Set.range X.toFun then
    chartSecondFundamentalNormSq X (Classical.choose hy)
  else 0

/-- `∫ |A|² < ∞`. The normalization of the Hausdorff measure does not matter for finiteness. -/
def HasFiniteTotalCurvature {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    [MeasurableSpace Space] [BorelSpace Space]
    (X : SurfaceImmersion M) (G : ExteriorImmersionData X) : Prop := by
  exact @MeasureTheory.IntegrableOn Space ℝ ‹MeasurableSpace Space› _ _
    (curvatureDensityOnImage X G) (Set.range X.toFun)
    (@MeasureTheory.Measure.hausdorffMeasure Space inferInstance
      ‹MeasurableSpace Space› ‹BorelSpace Space› (2 : ℝ))

/-- A connected, orientable, properly embedded exterior free-boundary minimal surface of type `(ℓ, b, γ)` with finite total
curvature whose ends are parallel catenoidal ends of multiplicity one. The surface `M` and its immersion come first, then the
compactification `compactCarrier`, which gives the type, and then the `ℓ` ends: they are disjoint, their union is the complement of a
compact set, and each of them converges to its own puncture. -/
structure MainSurfaceWitness (ℓ b γ : ℕ)
    [MeasurableSpace Space] [BorelSpace Space] where
  M : Type
  [topology : TopologicalSpace M]
  [hausdorff : T2Space M]
  [connected : ConnectedSpace M]
  [charts : ChartedSpace (EuclideanHalfSpace 2) M]
  [manifold : IsManifold SurfaceModel ∞ M]
  immersion : SurfaceImmersion M
  exteriorData : ExteriorImmersionData immersion
  freeBoundary : ∀ p, SurfaceModel.IsBoundaryPoint p →
    Nonempty (ExteriorFreeBoundaryPointData immersion p)
  minimal : IsMinimal immersion
  continuousUnitNormal : ∃ N : M → Space, Continuous N ∧
    (∀ p, ‖N p‖ = 1) ∧
    (∀ p v, inner ℝ (N p) (chartTangent immersion p v) = 0)
  finiteCurvature : HasFiniteTotalCurvature immersion exteriorData
  compactCarrier : Type
  [compactTopology : TopologicalSpace compactCarrier]
  [compactSpace : CompactSpace compactCarrier]
  [compactConnected : ConnectedSpace compactCarrier]
  [compactHausdorff : T2Space compactCarrier]
  [compactCharts : ChartedSpace (EuclideanHalfSpace 2) compactCarrier]
  [compactManifold : IsManifold SurfaceModel ∞ compactCarrier]
  compactificationData : MarkedCompactificationData compactCarrier ℓ b
  compactification : SurfaceCompactification immersion compactificationData
  conformalCompactification : ConformalCompactification immersion compactification
  genus : MarkedCompactificationData.HasCappedHomologicalGenus
    compactificationData γ
  ends : Fin ℓ → ArticleRegularGraphEnd immersion
  catenoidalEnds : ∀ i, IsCatenoidalArticleEnd (ends i)
  parallelEnds : HasParallelLimitingPlanes ends
  endPuncture : Fin ℓ ≃ Fin ℓ
  endsDisjoint : ∀ ⦃i j : Fin ℓ⦄, i ≠ j →
    Disjoint (ends i).endSet (ends j).endSet
  endsExhaustOutsideCompact : ∃ core : Set M, IsCompact core ∧
    ∀ p, p ∉ core ↔ ∃ i, p ∈ (ends i).endSet
  endsConvergeToMarkedPunctures : ∀ i (U : Set compactCarrier),
    IsOpen U → compactificationData.puncture (endPuncture i) ∈ U →
    ∃ S : ℝ, ∀ x : Plane, (hRS : (ends i).R ≤ S) →
      (hx : S < ‖x‖) →
        (compactification.sourceHomeomorph
          ((ends i).chart ⟨x, lt_of_le_of_lt hRS hx⟩)).val ∈ U

/-- **The main theorem of the article**: for all `ℓ ≥ 2`, `b ≥ 1`, `γ ≥ 0` there is such a surface of type `(ℓ, b, γ)`. -/
def MainTheorem [MeasurableSpace Space] [BorelSpace Space] : Prop :=
  ∀ ℓ b γ : ℕ, 2 ≤ ℓ → 1 ≤ b → Nonempty (MainSurfaceWitness ℓ b γ)

/-- The target. The proof is in the Solution. -/
theorem main_theorem [MeasurableSpace Space] [BorelSpace Space] : MainTheorem := by
  sorry

end RealizationChallenge
