module

public import SteklovLean.MazetMendesTangentInjection

@[expose] public section

/-! # Actual local thickening of the Mazet–Mendes chart reading

The orthogonal complement of the derived differential supplies normal
directions. The thickened map has an invertible derivative, allowing the
inverse function theorem without a supplied ambient coordinate chart.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.MazetMendesLocalThickening
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts (boundaryChart exists_boundaryChart)
open MazetMendesHalfCylinder MazetMendesParametrization MazetMendesManifoldDifferential

/-- The smooth reading of the actual position in inverse boundary charts. -/
def reading (α : ℝ) (x : Model2) : Ambient :=
  position α (x 0) (x 1)

/-- Its actual ordinary differential at the chosen model point. -/
def readingDifferential (α : ℝ) (x : Model2) : Model2 →L[ℝ] Ambient :=
  fderiv ℝ (reading α) x

theorem readingDifferential_injective (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    Function.Injective (readingDifferential α x) :=
  MazetMendesTangentInjection.reading_injective hα hα1 x hx

/-- The actual tangent image, with no assumed tangent plane. -/
def tangentImage (α : ℝ) (x : Model2) : Submodule ℝ Ambient :=
  (readingDifferential α x).range

/-- Normal directions are the orthogonal complement of the actual tangent image. -/
abbrev Normal (α : ℝ) (x : Model2) :=
  ↥(tangentImage α x)ᗮ

/-- A derived linear isomorphism combining tangent and normal directions. -/
def splitting (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    (Model2 × Normal α x) ≃L[ℝ] Ambient :=
  ((LinearEquiv.ofInjective (readingDifferential α x).toLinearMap
    (readingDifferential_injective α x hα hα1 hx)).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (Normal α x))).trans
        ((tangentImage α x).prodEquivOfIsTopCompl _
          (tangentImage α x).isTopCompl_orthogonal)

theorem splitting_apply (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0)
    (v : Model2) (n : Normal α x) :
    splitting α x hα hα1 hx (v,n) = readingDifferential α x v + (n : Ambient) := by
  rfl

/-- The literal surface reading plus constant ambient normal directions. -/
def thickening (α : ℝ) (x : Model2)
    (p : Model2 × Normal α x) : Ambient :=
  reading α p.1 + (p.2 : Ambient)

theorem thickening_zero (α : ℝ) (x y : Model2) :
    thickening α x (y,0) = reading α y := by
  simp [thickening]

theorem thickening_contDiff (α : ℝ) (x : Model2) :
    ContDiff ℝ ∞ (thickening α x) := by
  exact ((reading_smooth α).comp contDiff_fst).add
    (((tangentImage α x)ᗮ).subtypeL.contDiff.comp contDiff_snd)

theorem thickening_hasFDerivAt (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    HasFDerivAt (thickening α x)
      (splitting α x hα hα1 hx).toContinuousLinearMap (x,0) := by
  have hread : HasFDerivAt (reading α) (readingDifferential α x) x :=
    ((reading_smooth α).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h := (hread.comp (x,(0 : Normal α x)) (hasFDerivAt_fst (p := (x, (0 : Normal α x))))).add
    (((tangentImage α x)ᗮ).subtypeL.hasFDerivAt.comp (x,(0 : Normal α x))
      (hasFDerivAt_snd (p := (x, (0 : Normal α x)))))
  have heq :
      (readingDifferential α x).comp (ContinuousLinearMap.fst ℝ Model2 (Normal α x)) +
        ((tangentImage α x)ᗮ).subtypeL.comp
          (ContinuousLinearMap.snd ℝ Model2 (Normal α x)) =
      (splitting α x hα hα1 hx).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    exact (splitting_apply α x hα hα1 hx p.1 p.2).symm
  exact heq ▸ h

/-- A derived local ambient thickening homeomorphism around the chosen
surface point, constructed by the inverse function theorem. -/
def localThickening (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    OpenPartialHomeomorph (Model2 × Normal α x) Ambient :=
  (thickening_contDiff α x).contDiffAt.toOpenPartialHomeomorph
    (thickening α x) (thickening_hasFDerivAt α x hα hα1 hx) (by simp)

/-- The entire forward reading is the actual surface plus normal displacement. -/
theorem localThickening_apply (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0)
    (p : Model2 × Normal α x) :
    localThickening α x hα hα1 hx p = reading α p.1 + (p.2 : Ambient) := rfl

theorem mem_localThickening_source (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    (x, (0 : Normal α x)) ∈ (localThickening α x hα hα1 hx).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

theorem mem_localThickening_target (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    reading α x ∈ (localThickening α x hα hα1 hx).target := by
  have h := (localThickening α x hα hα1 hx).map_source
    (mem_localThickening_source α x hα hα1 hx)
  simpa only [localThickening_apply, Submodule.coe_zero, add_zero] using h

/-- On the actual local surface slice the derived inverse has zero normal
coordinate and recovers the original surface coordinates exactly. -/
theorem localThickening_symm_reading (α : ℝ) (x y : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0)
    (hy : (y, (0 : Normal α x)) ∈ (localThickening α x hα hα1 hx).source) :
    (localThickening α x hα hα1 hx).symm (reading α y) = (y,0) := by
  have h := (localThickening α x hα hα1 hx).left_inv hy
  simpa only [localThickening_apply, Submodule.coe_zero, add_zero] using h

/-- The constructed inverse ambient reading is actually smooth at the
surface point, not merely a topological inverse. -/
theorem localThickening_symm_contDiffAt (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    ContDiffAt ℝ ∞ (localThickening α x hα hα1 hx).symm (reading α x) := by
  have h := (thickening_contDiff α x).contDiffAt.to_localInverse
    (thickening_hasFDerivAt α x hα hα1 hx) (by simp)
  change ContDiffAt ℝ ∞ (localThickening α x hα hα1 hx).symm
    (thickening α x (x,0)) at h
  simpa only [thickening_zero] using h


/-- An actual ambient local coordinate map valued in the original ambient
model. Its inverse is supplied by the derived smooth thickening. -/
def ambientChart (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    OpenPartialHomeomorph Ambient Ambient :=
  (localThickening α x hα hα1 hx).symm.trans
    (splitting α x hα hα1 hx).toHomeomorph.toOpenPartialHomeomorph

/-- The literal surface takes the required linear inclusion form in the
constructed ambient coordinates, wherever the local slice is defined. -/
theorem ambientChart_surface_normalForm (α a : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) (p : EuclideanHalfSpace 2)
    (hp : (p.1, (0 : Normal α x)) ∈ (localThickening α x hα hα1 hx).source) :
    ambientChart α x hα hα1 hx
      (exteriorPosition α ((boundaryChart 0 a).symm p)) =
        splitting α x hα hα1 hx (p.1,0) := by
  rw [chart_reading]
  change splitting α x hα hα1 hx
    ((localThickening α x hα hα1 hx).symm (reading α p.1)) = _
  rw [localThickening_symm_reading α x p.1 hα hα1 hx hp]

theorem ambientChart_contDiffAt (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    ContDiffAt ℝ ∞ (ambientChart α x hα hα1 hx) (reading α x) :=
  (splitting α x hα hα1 hx).contDiff.contDiffAt.comp _
    (localThickening_symm_contDiffAt α x hα hα1 hx)

/-- The inverse of the constructed ambient chart has a global smooth
extension given by the literal thickening after a linear inverse. -/
theorem ambientChart_symm_contDiff (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    ContDiff ℝ ∞ (ambientChart α x hα hα1 hx).symm :=
  (thickening_contDiff α x).comp (splitting α x hα hα1 hx).symm.contDiff

/-- A genuine compatible ambient C² chart around the actual surface point.
Its forward reading is the derived normal-form coordinate map. -/
theorem exists_compatible_ambientChart (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    ∃ c : OpenPartialHomeomorph Ambient Ambient,
      reading α x ∈ c.source ∧
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient) 2 Ambient ∧
      (c : Ambient → Ambient) = ambientChart α x hα hα1 hx := by
  let e := ambientChart α x hα hα1 hx
  obtain ⟨U, hU, hdiff⟩ := (ambientChart_contDiffAt α x hα hα1 hx).contDiffOn
    (m := 2) (by simp) (by simp)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  have hxE : reading α x ∈ e.source := by
    change reading α x ∈ (ambientChart α x hα hα1 hx).source
    simp only [ambientChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source,
      Set.preimage_univ, Set.inter_univ]
    exact mem_localThickening_target α x hα hα1 hx
  refine ⟨e.restr V, ?_, ?_, rfl⟩
  · rw [e.restr_source' V hVopen]
    exact ⟨hxE, hxV⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · apply ContDiffOn.contMDiffOn
      change ContDiffOn ℝ 2 e ((e.restr V).source)
      exact hdiff.mono (fun y hy ↦ hVU (interior_subset hy.2))
    · apply ContDiffOn.contMDiffOn
      exact (ambientChart_symm_contDiff α x hα hα1 hx).of_le
        (by simp) |>.contDiffOn


/-- The normal space has the derived dimension one. -/
theorem normal_finrank (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    Module.finrank ℝ (Normal α x) = 1 := by
  have h := (splitting α x hα hα1 hx).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h
  simp only [Model2, Ambient, finrank_euclideanSpace_fin] at h
  omega

/-- A derived identification of each actual normal space with the fixed
Euclidean one-dimensional complement, needed for the global immersion. -/
def normalEquiv (α : ℝ) (x : Model2)
    (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) (hx : 0 ≤ x 0) :
    Normal α x ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (LinearEquiv.ofFinrankEq (Normal α x) (EuclideanSpace ℝ (Fin 1))
    (by rw [normal_finrank α x hα hα1 hx]; simp)).toContinuousLinearEquiv


end SteklovLean.MazetMendesLocalThickening


