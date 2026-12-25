module

public import SteklovLean.Realization.Assembly.AlmostJets
public import SteklovLean.Realization.Assembly.ChartMass

@[expose] public section

/-! # Finite total curvature in the compactification theory

A surface with finitely many parametrized pieces of finite total curvature has finite total curvature in the sense of
`ArticleExteriorMinimalSurface.HasFiniteTotalCurvature`. -/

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

/-- The curvature measure of the surface. -/
def curvatureMass : Measure ↥S :=
  letI := surfaceCharts P
  haveI := surface_isManifold P
  articleCurvatureMeasure (articleImmersion P)

theorem mass_apply {E : Set ↥S} (hE : MeasurableSet E) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    curvatureMass P E = ∫⁻ Z in E, ENNReal.ofReal (articleVectorIISquared (articleImmersion P) Z) ∂articleAreaMeasure (articleImmersion P) :=
  withDensity_apply _ hE

/-- The part of a surface in a patch whose parameters form a null set has no curvature. -/
theorem mass_null (h : MinimalSet S) (X : ↥S) {E : Set ↥S} (sub : ∀ Z ∈ E, Z.val ∈ (P X).W) {N : Set Plane} (hN : volume N = 0)
    (co : ∀ Z ∈ E, planeCoord.symm ((P X).G Z) ∈ N) : curvatureMass P E = 0 := by
  classical
  let N' := toMeasurable volume N
  have mN : MeasurableSet N' := measurableSet_toMeasurable _ _
  have zN : volume N' = 0 := (measure_toMeasurable _).trans hN
  let W : Set ↥S := {Z | Z.val ∈ (P X).W}
  have oW : IsOpen W := (P X).openW.preimage continuous_subtype_val
  let f : ↥S → Plane := fun Z => planeCoord.symm ((P X).G Z)
  have cf : ContinuousOn f W := planeCoord.symm.continuous.comp_continuousOn
    ((P X).smoothG.continuousOn.comp continuous_subtype_val.continuousOn fun Z hZ => hZ)
  let E' : Set ↥S := W ∩ f ⁻¹' N'
  have mE : MeasurableSet E' := by
    have c := cf.measurable_piecewise (g := fun _ => (0 : Plane)) continuousOn_const oW.measurableSet
    have : E' = W ∩ (W.piecewise f fun _ => 0) ⁻¹' N' := by
      ext Z
      refine and_congr_right fun hZ => ?_
      rw [mem_preimage,mem_preimage,piecewise_eq_of_mem _ _ _ hZ]
    rw [this]
    exact oW.measurableSet.inter (c mN)
  have le : E ⊆ E' := fun Z hZ => ⟨sub Z hZ,subset_toMeasurable _ _ (co Z hZ)⟩
  refine measure_mono_null le ?_
  rw [mass_apply P mE,chart_mass P h X mE fun Z hZ => hZ.1]
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ zN)
  rintro z ⟨Z,hZ,e⟩
  have : z = f Z := by simp only [f]; rw [← e,planeCoord.symm_apply_apply]
  rw [this]
  exact hZ.2

/-- The curvature of a small immersed piece. -/
theorem mass_piece (h : MinimalSet S) (X : ↥S) {Γ : Plane → E3} {T : Set Plane} (hT : MeasurableSet T)
    (cΓ : ∀ y ∈ T, ContDiffAt ℝ 2 Γ y) (iΓ : ∀ y ∈ T, Injective (fderiv ℝ Γ y)) (mS : MapsTo Γ T S) (mW : MapsTo Γ T (P X).W)
    (inj : InjOn Γ T) : curvatureMass P {Z | Z.val ∈ Γ '' T} = ∫⁻ y in T, ENNReal.ofReal (curvatureDensity Γ y) := by
  let J : Plane → Plane := fun y => planeCoord.symm ((P X).G (Γ y))
  have cJ (y) (hy : y ∈ T) : ContDiffAt ℝ 2 J y := by
    have g : ContDiffAt ℝ 2 (P X).G (Γ y) := ((P X).smoothG.contDiffAt ((P X).openW.mem_nhds (mW hy))).of_le (by simp)
    exact planeCoord.symm.contDiff.contDiffAt.comp y (g.comp y (cΓ y hy))
  have bk (y) (hy : y ∈ T) := (P X).back (Γ y) ⟨mS hy,mW hy⟩
  have pJ (y) (hy : y ∈ T) : (P X).param (J y) = Γ y := by
    change (P X).F (planeCoord (planeCoord.symm _)) = _
    rw [planeCoord.apply_symm_apply]
    exact (bk y hy).2.2
  have cP (y) (hy : y ∈ T) : ContDiffAt ℝ 2 (P X).param (J y) ∧ Injective (fderiv ℝ (P X).param (J y)) := by
    have c := ((P X).move (mW hy)).surfaceChart (mS hy)
    exact ⟨c.smooth,c.inj⟩
  have iJ : InjOn J T := fun y hy z hz e => inj hy hz (by rw [← pJ y hy,← pJ z hz,e])
  have mE : MeasurableSet {Z : ↥S | Z.val ∈ Γ '' T} :=
    (hT.image_of_continuousOn_injOn (fun y hy => (cΓ y hy).continuousAt.continuousWithinAt) inj).preimage measurable_subtype_coe
  rw [mass_apply P mE,chart_mass P h X mE (by rintro Z ⟨y,hy,e⟩; rw [← e]; exact mW hy)]
  have im : {z : Plane | ∃ Z ∈ {Z : ↥S | Z.val ∈ Γ '' T}, planeCoord z = (P X).G Z} = J '' T := by
    ext z
    constructor
    · rintro ⟨Z,⟨y,hy,e⟩,q⟩
      refine ⟨y,hy,?_⟩
      simp only [J]
      rw [e,← q,planeCoord.symm_apply_apply]
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨Γ y,mS hy⟩,⟨y,hy,rfl⟩,planeCoord.apply_symm_apply _⟩
  rw [im,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT
    (fun y hy => ((cJ y hy).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt) iJ]
  have jets := ae_two_jet hT cΓ (g := (P X).param ∘ J) (fun y hy => (cP y hy).1.comp y (cJ y hy)) fun y hy => (pJ y hy).symm
  refine lintegral_congr_ae ?_
  filter_upwards [jets,ae_restrict_mem hT] with y e hy
  rw [(density_comp (cP y hy).1 (cJ y hy) (iΓ y hy) e.1 e.2 (cP y hy).2).1,ENNReal.ofReal_mul (abs_nonneg _)]

/-- An immersion is injective near a point. -/
theorem immersion_injOn {Γ : Plane → E3} {y : Plane} (c : ContDiffAt ℝ 2 Γ y) (i : Injective (fderiv ℝ Γ y)) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ InjOn Γ U := by
  obtain ⟨Y,-,hY⟩ := immersion_local_parameters (n := 2) (by norm_num) c i
  obtain ⟨U,hU,oU,yU⟩ := _root_.eventually_nhds_iff.mp hY
  exact ⟨U,oU,yU,fun a ha b hb e => by rw [← hU a ha,← hU b hb,e]⟩

/-- **The curvature of an immersed piece** is at most the integral of the density. -/
theorem mass_immersed (h : MinimalSet S) {Γ : Plane → E3} {K : Set Plane} (hK : MeasurableSet K)
    (cΓ : ∀ y ∈ K, ContDiffAt ℝ 2 Γ y) (iΓ : ∀ y ∈ K, Injective (fderiv ℝ Γ y)) (mS : MapsTo Γ K S) :
    curvatureMass P {Z | Z.val ∈ Γ '' K} ≤ ∫⁻ y in K, ENNReal.ofReal (curvatureDensity Γ y) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀,hy₀⟩
  · simp
  have loc (y : Plane) : ∃ (U : Set Plane), IsOpen U ∧ (y ∈ K → y ∈ U ∧ InjOn Γ (K ∩ U) ∧ ∃ X : ↥S, MapsTo Γ (K ∩ U) (P X).W) := by
    by_cases hy : y ∈ K
    · obtain ⟨U,oU,yU,iU⟩ := immersion_injOn (cΓ y hy) (iΓ y hy)
      have ev := (cΓ y hy).continuousAt.eventually ((P ⟨Γ y,mS hy⟩).openW.mem_nhds (P ⟨Γ y,mS hy⟩).mem)
      obtain ⟨V,hV,oV,yV⟩ := _root_.eventually_nhds_iff.mp ev
      exact ⟨U ∩ V,oU.inter oV,fun _ => ⟨⟨yU,yV⟩,iU.mono fun z hz => hz.2.1,_,fun z hz => hV z hz.2.2⟩⟩
    · exact ⟨∅,isOpen_empty,fun q => absurd q hy⟩
  choose U oU hU using loc
  obtain ⟨t,tK,ct,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin fun y (hy : y ∈ K) =>
    mem_nhdsWithin_of_mem_nhds ((oU y).mem_nhds (hU y hy).1)
  have nt : t.Nonempty := by
    obtain ⟨y,hy,-⟩ := mem_iUnion₂.mp (cov hy₀)
    exact ⟨y,hy⟩
  obtain ⟨f,rfl⟩ := ct.exists_eq_range nt
  let V : ℕ → Set Plane := disjointed fun k => U (f k)
  have VU (k) : V k ⊆ U (f k) := disjointed_subset _ k
  let T : ℕ → Set Plane := fun k => K ∩ V k
  have mT (k) : MeasurableSet (T k) := hK.inter (MeasurableSet.disjointed (fun k => (oU (f k)).measurableSet) k)
  have un : ⋃ k, T k = K := by
    rw [← inter_iUnion,iUnion_disjointed]
    refine inter_eq_left.mpr (cov.trans ?_)
    rw [biUnion_range]
  have each (k) : curvatureMass P {Z | Z.val ∈ Γ '' T k} = ∫⁻ y in T k, ENNReal.ofReal (curvatureDensity Γ y) := by
    obtain ⟨-,i,X,m⟩ := hU (f k) (tK (mem_range_self k))
    have s : T k ⊆ K ∩ U (f k) := inter_subset_inter_right _ (VU k)
    exact mass_piece P h X (mT k) (fun y hy => cΓ y hy.1) (fun y hy => iΓ y hy.1) (fun y hy => mS hy.1) (m.mono_left s) (i.mono s)
  calc curvatureMass P {Z | Z.val ∈ Γ '' K} ≤ curvatureMass P (⋃ k, {Z | Z.val ∈ Γ '' T k}) := by
        refine measure_mono ?_
        rintro Z ⟨y,hy,e⟩
        rw [← un] at hy
        obtain ⟨k,hk⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨k,y,hk,e⟩
    _ ≤ ∑' k, curvatureMass P {Z | Z.val ∈ Γ '' T k} := measure_iUnion_le _
    _ = ∑' k, ∫⁻ y in T k, ENNReal.ofReal (curvatureDensity Γ y) := by simp only [each]
    _ = ∫⁻ y in K, ENNReal.ofReal (curvatureDensity Γ y) := by
        rw [← lintegral_iUnion mT ((disjoint_disjointed _).mono fun i j d => d.mono inter_subset_right inter_subset_right),un]

/-- The image of a null set of parameters under a locally Lipschitz map has no curvature. -/
theorem mass_lipschitz (h : MinimalSet S) {Γ : Plane → E3} {N : Set Plane} (hN : volume N = 0) (mS : MapsTo Γ N S)
    (lip : ∀ y ∈ N, ∃ U ∈ 𝓝[N] y, ∃ C : ℝ≥0, LipschitzOnWith C Γ U) : curvatureMass P {Z | Z.val ∈ Γ '' N} = 0 := by
  have loc (y) (hy : y ∈ N) : ∃ U ∈ 𝓝[N] y, U ⊆ N ∧ curvatureMass P {Z | Z.val ∈ Γ '' U} = 0 := by
    obtain ⟨U,hU,C,lU⟩ := lip y hy
    let X : ↥S := ⟨Γ y,mS hy⟩
    have yU : y ∈ U := mem_of_mem_nhdsWithin hy hU
    have cG : ContDiffAt ℝ 1 (fun Z => planeCoord.symm ((P X).G Z)) (Γ y) :=
      planeCoord.symm.contDiff.contDiffAt.comp _ ((((P X).smoothG.contDiffAt ((P X).openW.mem_nhds (P X).mem))).of_le (by simp))
    obtain ⟨C',V,hV,lV⟩ := cG.exists_lipschitzOnWith
    have cΓ : Tendsto Γ (𝓝[U] y) (𝓝 (Γ y)) := lU.continuousOn y yU
    have pre : Γ ⁻¹' (V ∩ (P X).W) ∈ 𝓝[N] y := by
      have q := cΓ (inter_mem hV ((P X).openW.mem_nhds (P X).mem))
      have le : 𝓝[N] y ≤ 𝓝[U] y := le_inf inf_le_left (le_principal_iff.mpr hU)
      exact le q
    refine ⟨N ∩ U ∩ Γ ⁻¹' (V ∩ (P X).W),inter_mem (inter_mem self_mem_nhdsWithin hU) pre,fun z hz => hz.1.1,?_⟩
    let U' := N ∩ U ∩ Γ ⁻¹' (V ∩ (P X).W)
    have l : LipschitzOnWith (C'*C) ((fun Z => planeCoord.symm ((P X).G Z)) ∘ Γ) U' :=
      lV.comp (lU.mono fun z hz => hz.1.2) fun z hz => hz.2.1
    refine mass_null P h X (N := ((fun Z => planeCoord.symm ((P X).G Z)) ∘ Γ) '' U') ?_ ?_ ?_
    · rintro Z ⟨z,hz,e⟩
      rw [← e]
      exact hz.2.2
    · rw [← hausdorffMeasure_prod_real]
      have := l.hausdorffMeasure_image_le (d := 2) (by norm_num)
      refine le_antisymm (this.trans ?_) zero_le
      have z : μH[2] U' = 0 := by
        rw [hausdorffMeasure_prod_real]
        exact measure_mono_null (fun z hz => hz.1.1) hN
      rw [z,mul_zero]
    · rintro Z ⟨z,hz,e⟩
      exact ⟨z,hz,by simp only [comp_apply]; rw [e]⟩
  choose! U hU sU zU using loc
  obtain ⟨t,tN,ct,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  refine measure_mono_null (t := ⋃ y ∈ t, {Z : ↥S | Z.val ∈ Γ '' U y}) ?_ ((measure_biUnion_null_iff ct).mpr fun y hy => zU y (tN hy))
  rintro Z ⟨y,hy,e⟩
  obtain ⟨x,hx,q⟩ := mem_iUnion₂.mp (cov hy)
  exact mem_iUnion₂.mpr ⟨x,hx,y,q,e⟩

/-- The curvature of a piece of finite total curvature. -/
theorem mass_curvaturePiece (h : MinimalSet S) {M : Set E3} {Ψ : E3 → E3} (mΨ : MapsTo Ψ M S)
    (lip : ∀ X ∈ M, ∃ U ∈ 𝓝[M] X, ∃ C : ℝ≥0, LipschitzOnWith C Ψ U) {Φ : Plane → E3} {K : Set Plane} (p : curvaturePiece M Ψ Φ K) :
    curvatureMass P {Z | Z.val ∈ Ψ '' (Φ '' K)} < ⊤ := by
  obtain ⟨nK,mK,iK,ae,int⟩ := p
  let good : Plane → Prop := fun y => ContDiffAt ℝ 2 (Ψ ∘ Φ) y ∧ Injective (fderiv ℝ (Ψ ∘ Φ) y)
  obtain ⟨t,tK,mt,et⟩ := nK.exists_measurable_subset_ae_eq
  have bad : volume (K ∩ {y | ¬ good y}) = 0 := by
    have := (ae_restrict_iff'₀ nK).mp ae
    have z := ae_iff.mp this
    refine measure_mono_null (fun y hy => ?_) z
    exact fun q => hy.2 (q hy.1)
  let B := toMeasurable volume (K ∩ {y | ¬ good y})
  let K₀ := t \ B
  have mK₀ : MeasurableSet K₀ := mt.diff (measurableSet_toMeasurable _ _)
  have gK (y) (hy : y ∈ K₀) : good y := by
    by_contra n
    exact hy.2 (subset_toMeasurable _ _ ⟨tK hy.1,n⟩)
  have nul : volume (K \ K₀) = 0 := by
    have : K \ K₀ ⊆ (K \ t) ∪ B := by
      intro y hy
      by_cases q : y ∈ t
      · right; by_contra n; exact hy.2 ⟨q,n⟩
      · left; exact ⟨hy.1,q⟩
    exact measure_mono_null this (measure_union_null (ae_le_set.mp et.symm.le) ((measure_toMeasurable _).trans bad))
  have m₁ : curvatureMass P {Z | Z.val ∈ (Ψ ∘ Φ) '' K₀} < ⊤ := by
    refine (mass_immersed P h mK₀ (fun y hy => (gK y hy).1) (fun y hy => (gK y hy).2) fun y hy => mΨ (mK (tK hy.1))).trans_lt ?_
    have i : IntegrableOn (curvatureDensity (Ψ ∘ Φ)) K₀ := int.mono_set fun y hy => tK hy.1
    exact (lintegral_mono fun y => Real.ofReal_le_enorm _).trans_lt i.2
  have m₂ : curvatureMass P {Z | Z.val ∈ (Ψ ∘ Φ) '' (K \ K₀)} = 0 := by
    refine mass_lipschitz P h nul (fun y hy => mΨ (mK hy.1)) fun y hy => ?_
    obtain ⟨U,hU,C,lU⟩ := lip (Φ y) (mK hy.1)
    obtain ⟨C',V,hV,lV⟩ := ((iK y hy.1).1.of_le (m := 1) (by norm_num)).exists_lipschitzOnWith
    have t : Tendsto Φ (𝓝[K \ K₀] y) (𝓝[M] (Φ y)) := tendsto_nhdsWithin_iff.mpr
      ⟨(iK y hy.1).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,by filter_upwards [self_mem_nhdsWithin] with z hz using mK hz.1⟩
    exact ⟨V ∩ Φ ⁻¹' U,inter_mem (nhdsWithin_le_nhds hV) (t hU),C*C',lU.comp (lV.mono inter_subset_left) fun z hz => hz.2⟩
  have cov : {Z : ↥S | Z.val ∈ Ψ '' (Φ '' K)} ⊆ {Z | Z.val ∈ (Ψ ∘ Φ) '' K₀} ∪ {Z | Z.val ∈ (Ψ ∘ Φ) '' (K \ K₀)} := by
    rintro Z ⟨_,⟨y,hy,rfl⟩,e⟩
    by_cases q : y ∈ K₀
    · exact Or.inl ⟨y,q,e⟩
    · exact Or.inr ⟨y,⟨hy,q⟩,e⟩
  refine (measure_mono cov).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [m₂,add_zero]
  exact m₁

/-- **Finite total curvature** of the graph over `M`, as the hypothesis of the compactification theory. -/
theorem article_finiteCurvature (h : MinimalSet S) {M : Set E3} {Ψ : E3 → E3} (mΨ : MapsTo Ψ M S) (sΨ : S ⊆ Ψ '' M)
    (lip : ∀ X ∈ M, ∃ U ∈ 𝓝[M] X, ∃ C : ℝ≥0, LipschitzOnWith C Ψ U) (f : finiteCurvature M Ψ) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    ∀ A : ArticleExteriorMinimalSurface (articleImmersion P), A.HasFiniteTotalCurvature := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  intro A
  obtain ⟨n,Φ,K,cov,p⟩ := f
  have fin : curvatureMass P univ < ⊤ := by
    have : (univ : Set ↥S) ⊆ ⋃ i, {Z | Z.val ∈ Ψ '' (Φ i '' K i)} := by
      intro Z _
      obtain ⟨X,hX,e⟩ := sΨ Z.2
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hX)
      exact mem_iUnion.mpr ⟨i,X,hi,e⟩
    refine (measure_mono this).trans_lt ((measure_iUnion_fintype_le _ _).trans_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun i _ => mass_curvaturePiece P h mΨ lip (p i)
  rw [mass_apply P MeasurableSet.univ,Measure.restrict_univ] at fin
  exact A.finiteTotalCurvature_iff_lintegral.mpr fin


end SteklovLean.Realization.Assembly
