module

public import SteklovLean.Realization.Assembly.ChartMass
public import SteklovLean.Realization.Assembly.ImageArea

@[expose] public section

/-! # The Hausdorff measure and the area of the surface

The two-dimensional Hausdorff measure on the surface is at most a universal multiple of the area of the compactification theory. So
finite total curvature holds for the Hausdorff measure, which is used in the model statement. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Filter Metric Function Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace ENNReal NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

variable {S : Set E3} (P : (X : ↥S) → SmoothPatch S X)

/-- The comparison near a point. -/
theorem hausdorff_near (X : ↥S) : letI := surfaceCharts P; haveI := surface_isManifold P
    ∃ O ∈ 𝓝 X, ∀ E ⊆ O, MeasurableSet E → μH[2] E ≤ 18*articleAreaMeasure (articleImmersion P) E := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  have ch := (P X).surfaceChart X.2
  obtain ⟨U,hU,main⟩ := image_hausdorff ch.smooth ch.inj
  let f : ↥S → Plane := fun Z => planeCoord.symm ((P X).G Z)
  have cf : ContinuousAt f X := planeCoord.symm.continuous.continuousAt.comp
    (((P X).smoothG.continuousOn.continuousAt ((P X).openW.mem_nhds (P X).mem)).comp continuous_subtype_val.continuousAt)
  have oW : {Z : ↥S | Z.val ∈ (P X).W} ∈ 𝓝 X := ((P X).openW.preimage continuous_subtype_val).mem_nhds (P X).mem
  refine ⟨_,inter_mem oW (cf.preimage_mem_nhds hU),fun E hE mE => ?_⟩
  let C := {z : Plane | ∃ Z ∈ E, planeCoord z = (P X).G Z}
  obtain ⟨mC,eq⟩ := chart_lintegral P X (a := fun _ => 1) (b := fun z => ENNReal.ofReal (areaRoot (fderiv ℝ (P X).param z)))
    measurable_const (fun Z _ => one_mul _) mE fun Z hZ => (hE hZ).1
  rw [setLIntegral_one] at eq
  have im : Subtype.val '' E = (P X).param '' C := by
    ext Y
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      refine ⟨f Z,⟨Z,hZ,planeCoord.apply_symm_apply _⟩,?_⟩
      change (P X).F (planeCoord (planeCoord.symm _)) = _
      rw [planeCoord.apply_symm_apply]
      exact ((P X).back Z ⟨Z.2,(hE hZ).1⟩).2.2
    · rintro ⟨z,⟨Z,hZ,e⟩,rfl⟩
      refine ⟨Z,hZ,?_⟩
      change _ = (P X).F (planeCoord z)
      rw [e]
      exact ((P X).back Z ⟨Z.2,(hE hZ).1⟩).2.2.symm
  have sub : C ⊆ U := by
    rintro z ⟨Z,hZ,e⟩
    have : z = f Z := by rw [← planeCoord.symm_apply_apply z,e]
    rw [this]
    exact (hE hZ).2
  rw [eq,← isometry_subtype_coe.hausdorffMeasure_image (.inl (by norm_num)) E,im]
  exact main C sub mC.nullMeasurableSet

/-- **The Hausdorff measure is at most `18` times the area.** -/
theorem hausdorff_le_area : letI := surfaceCharts P; haveI := surface_isManifold P
    (μH[2] : Measure ↥S) ≤ (18:ℝ≥0∞) • articleAreaMeasure (articleImmersion P) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  refine Measure.le_iff.mpr fun E mE => ?_
  rcases isEmpty_or_nonempty ↥S with h | h
  · rw [eq_empty_of_isEmpty E,measure_empty]
    exact zero_le
  choose O hO main using hausdorff_near P
  obtain ⟨t,ct,cov⟩ := TopologicalSpace.countable_cover_nhds fun X => interior_mem_nhds.mpr (hO X)
  have ne : t.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e] at cov
    exact empty_ne_univ (by simpa only [biUnion_empty] using cov)
  obtain ⟨x,rfl⟩ := ct.exists_eq_range ne
  let D : ℕ → Set ↥S := disjointed fun n => interior (O (x n))
  have mD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed (fun n => isOpen_interior.measurableSet) n
  have uD : ⋃ n, D n = univ := by rw [iUnion_disjointed,← cov,biUnion_range]
  have eE : E = ⋃ n, E ∩ D n := by rw [← inter_iUnion,uD,inter_univ]
  have dis : Pairwise (Function.onFun Disjoint fun n => E ∩ D n) := fun i j n =>
    (disjoint_disjointed _ n).mono inter_subset_right inter_subset_right
  calc μH[2] E = μH[2] (⋃ n, E ∩ D n) := by rw [← eE]
    _ ≤ ∑' n, μH[2] (E ∩ D n) := measure_iUnion_le _
    _ ≤ ∑' n, 18*articleAreaMeasure (articleImmersion P) (E ∩ D n) := ENNReal.tsum_le_tsum fun n =>
        main (x n) _ (inter_subset_right.trans ((disjointed_subset _ n).trans interior_subset)) (mE.inter (mD n))
    _ = 18*articleAreaMeasure (articleImmersion P) E := by
        rw [ENNReal.tsum_mul_left,← measure_iUnion dis fun n => mE.inter (mD n),← eE]

/-- **Finite total curvature for the Hausdorff measure.** -/
theorem finiteCurvature_hausdorff : letI := surfaceCharts P; haveI := surface_isManifold P
    ∀ A : ArticleExteriorMinimalSurface (articleImmersion P), A.HasFiniteTotalCurvature →
      Integrable (articleVectorIISquared (articleImmersion P)) (μH[2] : Measure ↥S) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  intro A h
  exact Integrable.mono_measure (Integrable.smul_measure (h : Integrable _ _) (by norm_num)) (hausdorff_le_area P)

/-- **Finite total curvature in the sense of the model statement.** -/
theorem surface_finiteCurvature (cl : IsClosed S) (ext : S ⊆ {X | 1 ≤ ‖X‖}) : letI := surfaceCharts P; haveI := surface_isManifold P
    ∀ A : ArticleExteriorMinimalSurface (articleImmersion P), A.HasFiniteTotalCurvature →
      RealizationChallenge.HasFiniteTotalCurvature (surfaceImmersion P) (surface_exterior P cl ext) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  intro A h
  have emb : MeasurableEmbedding (Subtype.val : ↥S → E3) := .subtype_coe cl.measurableSet
  have rg : range (surfaceImmersion P).toFun = range (Subtype.val : ↥S → E3) := rfl
  change IntegrableOn (RealizationChallenge.curvatureDensityOnImage (surfaceImmersion P) (surface_exterior P cl ext))
    (range (surfaceImmersion P).toFun) μH[2]
  rw [rg,IntegrableOn,← isometry_subtype_coe.map_hausdorffMeasure (.inl (by norm_num)),emb.integrable_map_iff]
  refine (finiteCurvature_hausdorff P A h).congr (Eventually.of_forall fun X => ?_)
  refine Eq.trans ?_ (RealizationChallenge.curvatureDensityOnImage_eq_of_value (surfaceImmersion P) (surface_exterior P cl ext)
    (p := X) (y := X.val) rfl).symm
  rw [RealizationChallenge.SurfaceImmersion.chartSecondFundamentalNormSq_eq_intrinsicSecondFundamentalHilbertSchmidtSq]
  exact Finset.sum_comm


end SteklovLean.Realization.Assembly
