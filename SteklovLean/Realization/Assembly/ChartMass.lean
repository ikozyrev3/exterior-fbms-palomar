module

public import SteklovLean.ChartTransport
public import SteklovLean.Realization.Assembly.CurvaturePoint
public import SteklovLean.Realization.Finite.ArticleGaussianCurvature

@[expose] public section

/-! # The curvature measure in a patch

The integral of `|A|²` for the area of the compactification theory over a part of a patch is the integral of `curvatureDensity`. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Filter Metric Function Manifold MeasureTheory Bundle
open scoped Manifold ContDiff RealInnerProductSpace ENNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionPullbackMetric
open HigherCodimensionStandardExteriorFBMS (standardBasis)

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Plane" => ℝ × ℝ

variable {S : Set E3} (P : (X : ↥S) → SmoothPatch S X)

theorem planeCoord_preserving : MeasurePreserving (planeCoord : Plane → E2) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp (volume_preserving_finTwoArrow ℝ).symm
  have e : (planeCoord : Plane → E2) = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm ∘ MeasurableEquiv.finTwoArrow.symm := by
    funext z
    rfl
  rw [e]
  exact h


theorem chart_value (X : ↥S) {Z : ↥S} (h : Z.val ∈ (P X).W) : letI := surfaceCharts P; extChartAt (𝓡∂ 2) X Z = (P X).G Z :=
  (P X).chart_val X h

/-- The coordinate frame of a patch at another point. -/
theorem frame_differential (X Z : ↥S) (h : Z.val ∈ (P X).W) (v : E2) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    ambientDifferential (articleImmersion P) Z (chartFrameFib (𝓡∂ 2) X Z v) = fderiv ℝ (P X).F ((P X).G Z) v := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  have b := (P X).back Z ⟨Z.2,h⟩
  have r : (P X).G Z ∈ range (𝓡∂ 2) := by rw [range_modelWithCornersEuclideanHalfSpace]; exact b.2.1
  have uD := (𝓡∂ 2).uniqueDiffOn (𝕜 := ℝ) _ r
  have sX : Z ∈ (extChartAt (𝓡∂ 2) X).source := by rw [extChartAt_source]; exact h
  have hc := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ 2) (x := X) (y := Z) (z := Z) ⟨sX,mem_extChartAt_source Z⟩
  rw [chart_value P X h] at hc
  obtain ⟨oZ,-⟩ := centre_mem P Z
  have dZ : HasFDerivAt (P Z).F (fderiv ℝ (P Z).F ((P Z).G Z)) ((P Z).G Z) := (((P Z).smoothAt oZ).differentiableAt (by simp)).hasFDerivAt
  have val : (extChartAt (𝓡∂ 2) Z ∘ (extChartAt (𝓡∂ 2) X).symm) ((P X).G Z) = (P Z).G Z := by
    rw [← chart_value P X h]
    simp only [comp_apply]
    rw [(extChartAt (𝓡∂ 2) X).left_inv sX,chart_centre P Z]
  have comp := HasFDerivAt.comp_hasFDerivWithinAt ((P X).G Z) (by rw [val]; exact dZ) hc
  have ev : (P X).F =ᶠ[𝓝[range (𝓡∂ 2)] ((P X).G Z)] (P Z).F ∘ (extChartAt (𝓡∂ 2) Z ∘ (extChartAt (𝓡∂ 2) X).symm) := by
    have cs : ContinuousWithinAt (extChartAt (𝓡∂ 2) X).symm (range (𝓡∂ 2)) ((P X).G Z) := by
      rw [← chart_value P X h]
      exact (continuousAt_extChartAt_symm'' ((extChartAt (𝓡∂ 2) X).map_source sX)).continuousWithinAt
    have back : (extChartAt (𝓡∂ 2) X).symm ((P X).G Z) = Z := by
      rw [← chart_value P X h]
      exact (extChartAt (𝓡∂ 2) X).left_inv sX
    have nW : {Y : ↥S | Y.val ∈ (P Z).W} ∈ 𝓝 ((extChartAt (𝓡∂ 2) X).symm ((P X).G Z)) := by
      rw [back]
      exact ((P Z).openW.preimage continuous_subtype_val).mem_nhds (P Z).mem
    filter_upwards [cs nW,self_mem_nhdsWithin,nhdsWithin_le_nhds ((P X).openO.mem_nhds b.1)] with y y₁ y₂ y₃
    have in₁ := chart_inclusion P X y₃ y₂
    simp only [comp_apply] at in₁ ⊢
    rw [chart_value P Z y₁,((P Z).back _ ⟨Subtype.property _,y₁⟩).2.2,in₁]
  have dX := (((P X).smoothAt b.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt (s := range (𝓡∂ 2))
  have eq := uD.eq dX (comp.congr_of_eventuallyEq ev (ev.self_of_nhdsWithin r))
  rw [eq]
  exact article_differential P Z _

/-- The area density of the compactification theory in a patch. -/
theorem chart_areaRoot (X : ↥S) {y : E2} (o : y ∈ (P X).O) (r : 0 ≤ y 0) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    let g := pullbackContMDiffRiemannianMetric (articleImmersion P)
    letI : RiemannianBundle (fun p : ↥S ↦ TangentSpace (𝓡∂ 2) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E2 (fun p : ↥S ↦ TangentSpace (𝓡∂ 2) p) := ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
    riemannianChartDensity (𝓡∂ 2) standardBasis X y = ENNReal.ofReal (areaRoot (fderiv ℝ (P X).param (planeCoord.symm y))) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  intro g
  letI : RiemannianBundle (fun p : ↥S ↦ TangentSpace (𝓡∂ 2) p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E2 (fun p : ↥S ↦ TangentSpace (𝓡∂ 2) p) := ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  have m := (P X).maps y o r
  let Z : ↥S := ⟨(P X).F y,m.1⟩
  have GZ : (P X).G Z = y := (P X).left y o
  have ey : extChartAt (𝓡∂ 2) X Z = y := (chart_value P X m.2).trans GZ
  have sX : Z ∈ (extChartAt (𝓡∂ 2) X).source := by rw [extChartAt_source]; exact m.2
  have ty : y ∈ (extChartAt (𝓡∂ 2) X).target := by rw [← ey]; exact (extChartAt (𝓡∂ 2) X).map_source sX
  have sy : (extChartAt (𝓡∂ 2) X).symm y = Z := by rw [← ey]; exact (extChartAt (𝓡∂ 2) X).left_inv sX
  rw [riemannianChartDensity_of_mem _ _ _ ty,sy]
  have gr (i j : Fin 2) : chartGram (𝓡∂ 2) standardBasis X Z i j =
      ⟪fderiv ℝ (P X).F y (standardBasis i),fderiv ℝ (P X).F y (standardBasis j)⟫ := by
    rw [chartGram_apply]
    have e (v : E2) := frame_differential P X Z m.2 v
    rw [GZ] at e
    rw [← e,← e]
    rfl
  have s₀ : planeCoord (1,0) = standardBasis 0 := by
    ext i; fin_cases i <;> simp [standardBasis,FullChartAffineWeakJet.halfSpaceBasis,planeCoord_e₁]
  have s₁ : planeCoord (0,1) = standardBasis 1 := by
    ext i; fin_cases i <;> simp [standardBasis,FullChartAffineWeakJet.halfSpaceBasis,planeCoord_e₂]
  have pd (v : Plane) : fderiv ℝ (P X).param (planeCoord.symm y) v = fderiv ℝ (P X).F y (planeCoord v) := by
    rw [(P X).fderiv_param (by rw [planeCoord.apply_symm_apply]; exact o),planeCoord.apply_symm_apply]
    rfl
  unfold areaRoot
  rw [Matrix.det_fin_two,gr,gr,gr,gr,pd,pd,s₀,s₁,real_inner_comm (fderiv ℝ (P X).F y (standardBasis 0)) (fderiv ℝ (P X).F y (standardBasis 1)),
    pow_two]

/-- **Integration in a patch** for the area of the compactification theory; `b` is the integrand multiplied by the area density. -/
theorem chart_lintegral (X : ↥S) {a : ↥S → ℝ≥0∞} (ma : Measurable a) {b : Plane → ℝ≥0∞}
    (hab : ∀ Z : ↥S, Z.val ∈ (P X).W → a Z*ENNReal.ofReal (areaRoot (fderiv ℝ (P X).param (planeCoord.symm ((P X).G Z)))) =
      b (planeCoord.symm ((P X).G Z))) {E : Set ↥S} (hE : MeasurableSet E) (sub : ∀ Z ∈ E, Z.val ∈ (P X).W) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    MeasurableSet {z : Plane | ∃ Z ∈ E, planeCoord z = (P X).G Z} ∧ ∫⁻ Z in E, a Z ∂articleAreaMeasure (articleImmersion P) =
      ∫⁻ z in {z : Plane | ∃ Z ∈ E, planeCoord z = (P X).G Z}, b z := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  classical
  let g := pullbackContMDiffRiemannianMetric (articleImmersion P)
  letI : RiemannianBundle (fun p : ↥S ↦ TangentSpace (𝓡∂ 2) p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E2 (fun p : ↥S ↦ TangentSpace (𝓡∂ 2) p) := ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  let T := (extChartAt (𝓡∂ 2) X).target
  let C : Set E2 := {y | y ∈ T ∧ (extChartAt (𝓡∂ 2) X).symm y ∈ E}
  have mT : MeasurableSet T := SteklovLean.measurableSet_extChartAt_target (I := 𝓡∂ 2) X
  have vol : (standardBasis.addHaar : Measure E2) = volume := by
    have : standardBasis = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      refine Module.Basis.eq_of_apply_eq fun i => ?_
      simp [standardBasis,FullChartAffineWeakJet.halfSpaceBasis]
    rw [this,OrthonormalBasis.addHaar_eq_volume]
  have srcE : E ⊆ (chartAt (EuclideanHalfSpace 2) X).source := sub
  have key := ChartTransport.lintegral_riemannianMeasure_chart (M := ↥S) (𝓡∂ 2) standardBasis.addHaar standardBasis X (ma.indicator hE)
  have left : ∫⁻ Z in E, a Z ∂articleAreaMeasure (articleImmersion P) =
      ∫⁻ Z in (chartAt (EuclideanHalfSpace 2) X).source, E.indicator a Z ∂(Pointwise.riemannianMeasure (M := ↥S) (𝓡∂ 2) standardBasis.addHaar standardBasis) := by
    rw [setLIntegral_indicator hE,inter_eq_left.mpr srcE]
    rfl
  have mC : MeasurableSet C := by
    have c := (continuousOn_extChartAt_symm (I := 𝓡∂ 2) X).measurable_piecewise (g := fun _ => X) continuousOn_const mT
    have : C = T ∩ (T.piecewise (extChartAt (𝓡∂ 2) X).symm fun _ => X) ⁻¹' E := by
      ext y
      refine and_congr_right fun hy => ?_
      rw [mem_preimage,piecewise_eq_of_mem _ _ _ hy]
    rw [this]
    exact mT.inter (c hE)
  have tgt {y : E2} (hy : y ∈ T) : y ∈ (P X).O ∧ 0 ≤ y 0 ∧ ((extChartAt (𝓡∂ 2) X).symm y).val ∈ (P X).W ∧
      (P X).G ((extChartAt (𝓡∂ 2) X).symm y) = y := by
    have s := (extChartAt (𝓡∂ 2) X).map_target hy
    rw [extChartAt_source] at s
    have w : ((extChartAt (𝓡∂ 2) X).symm y).val ∈ (P X).W := s
    have e : (P X).G ((extChartAt (𝓡∂ 2) X).symm y) = y := (chart_value P X w).symm.trans ((extChartAt (𝓡∂ 2) X).right_inv hy)
    have b := (P X).back _ ⟨Subtype.property _,w⟩
    rw [e] at b
    exact ⟨b.1,b.2.1,w,e⟩
  have right : ∫⁻ y in T, E.indicator a ((extChartAt (𝓡∂ 2) X).symm y)*riemannianChartDensity (𝓡∂ 2) standardBasis X y =
      ∫⁻ y in C, b (planeCoord.symm y) := by
    have : ∫⁻ y in T, C.indicator (fun y => b (planeCoord.symm y)) y =
        ∫⁻ y in C, b (planeCoord.symm y) := by
      rw [setLIntegral_indicator mC,inter_eq_left.mpr fun y hy => hy.1]
    rw [← this]
    refine setLIntegral_congr_fun mT fun y hy => ?_
    obtain ⟨o,r,w,e⟩ := tgt hy
    by_cases hm : (extChartAt (𝓡∂ 2) X).symm y ∈ E
    · have mm : y ∈ C := ⟨hy,hm⟩
      have d := hab ((extChartAt (𝓡∂ 2) X).symm y) w
      rw [e] at d
      simp only [indicator_of_mem hm,indicator_of_mem mm]
      rw [← d]
      congr 1
      exact chart_areaRoot P X o r
    · have mm : y ∉ C := fun q => hm q.2
      simp only [indicator_of_notMem hm,indicator_of_notMem mm,zero_mul]
  have set : (planeCoord : Plane → E2) ⁻¹' C = {z : Plane | ∃ Z ∈ E, planeCoord z = (P X).G Z} := by
    ext z
    constructor
    · intro hz
      exact ⟨_,hz.2,(tgt hz.1).2.2.2.symm⟩
    · rintro ⟨Z,hZ,e⟩
      have s : Z ∈ (extChartAt (𝓡∂ 2) X).source := by rw [extChartAt_source]; exact sub Z hZ
      have e' : planeCoord z = extChartAt (𝓡∂ 2) X Z := e.trans (chart_value P X (sub Z hZ)).symm
      constructor
      · rw [e']; exact (extChartAt (𝓡∂ 2) X).map_source s
      · rw [e',(extChartAt (𝓡∂ 2) X).left_inv s]; exact hZ
  rw [← set]
  refine ⟨planeCoord.continuous.measurable mC,left.trans (key.trans ?_)⟩
  rw [vol]
  refine right.trans ?_
  have p := planeCoord_preserving.setLIntegral_comp_preimage_emb planeCoord.toHomeomorph.measurableEmbedding
    (fun y => b (planeCoord.symm y)) C
  rw [← p]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- **The curvature measure in a patch.** -/
theorem chart_mass (h : MinimalSet S) (X : ↥S) {E : Set ↥S} (hE : MeasurableSet E) (sub : ∀ Z ∈ E, Z.val ∈ (P X).W) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    ∫⁻ Z in E, ENNReal.ofReal (articleVectorIISquared (articleImmersion P) Z) ∂articleAreaMeasure (articleImmersion P) =
      ∫⁻ z in {z : Plane | ∃ Z ∈ E, planeCoord z = (P X).G Z}, ENNReal.ofReal (curvatureDensity (P X).param z) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨A⟩ := article_surface P h
  refine (chart_lintegral P X (a := fun Z => ENNReal.ofReal (articleVectorIISquared (articleImmersion P) Z))
    (b := fun z => ENNReal.ofReal (curvatureDensity (P X).param z)) A.curvatureSquared_continuous.measurable.ennreal_ofReal
    (fun Z hZ => ?_) hE sub).2
  rw [← article_density_patch P h.normal (P X) Z hZ,ENNReal.ofReal_mul (articleVectorIISquared_nonneg _ _)]


end SteklovLean.Realization.Assembly
