module

public import SteklovLean.Realization.Assembly.SmoothPatch

@[expose] public section

/-! # The smooth structure of a surface with smooth patches

A set `M` with a smooth patch around each of its points is a smooth surface with boundary, modelled on the half plane; its boundary
consists of the points on the sphere, and the inclusion into the space is an immersion. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "H2" => EuclideanHalfSpace 2

theorem model_symm {x : E2} (h : 0 ≤ x 0) : ((𝓡∂ 2).symm x).val = x :=
  (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h)

variable {M : Set E3} {X : E3}

/-- The parametrization of a patch as a map to `M`. -/
def SmoothPatch.lift (P : SmoothPatch M X) (X₀ : ↥M) (x : E2) : ↥M := by
  classical exact if h : P.F x ∈ M then ⟨P.F x,h⟩ else X₀

theorem SmoothPatch.lift_val (P : SmoothPatch M X) (X₀ : ↥M) {x : E2} (h : P.F x ∈ M) : (P.lift X₀ x).val = P.F x := by
  unfold SmoothPatch.lift
  rw [dite_eq_left h]

/-- The chart of `M` given by a patch. -/
def SmoothPatch.chart (P : SmoothPatch M X) (X₀ : ↥M) : OpenPartialHomeomorph ↥M H2 where
  toFun Z := (𝓡∂ 2).symm (P.G Z)
  invFun x := P.lift X₀ x.val
  source := Subtype.val ⁻¹' P.W
  target := Subtype.val ⁻¹' P.O
  map_source' Z hZ := by
    have a := P.back Z ⟨Z.2,hZ⟩
    change ((𝓡∂ 2).symm (P.G Z)).val ∈ P.O
    rw [model_symm a.2.1]
    exact a.1
  map_target' x hx := by
    have a := P.maps x.val hx x.2
    change (P.lift X₀ x.val).val ∈ P.W
    rw [P.lift_val X₀ a.1]
    exact a.2
  left_inv' Z hZ := by
    have a := P.back Z ⟨Z.2,hZ⟩
    have e : P.F ((𝓡∂ 2).symm (P.G Z)).val = Z := by rw [model_symm a.2.1,a.2.2]
    have m : P.F ((𝓡∂ 2).symm (P.G Z)).val ∈ M := by rw [e]; exact Z.2
    exact Subtype.ext ((P.lift_val X₀ m).trans e)
  right_inv' x hx := by
    have a := P.maps x.val hx x.2
    change (𝓡∂ 2).symm (P.G (P.lift X₀ x.val).val) = x
    rw [P.lift_val X₀ a.1,P.left _ hx]
    exact (𝓡∂ 2).left_inv x
  open_source := P.openW.preimage continuous_subtype_val
  open_target := P.openO.preimage continuous_subtype_val
  continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn
    (P.smoothG.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (P.smoothF.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h).congr fun x hx => ?_
    have a := P.maps x.val hx x.2
    exact P.lift_val X₀ a.1

theorem SmoothPatch.chart_val (P : SmoothPatch M X) (X₀ : ↥M) {Z : ↥M} (h : Z.val ∈ P.W) : (P.chart X₀ Z).val = P.G Z :=
  model_symm (P.back Z ⟨Z.2,h⟩).2.1

theorem SmoothPatch.chart_symm (P : SmoothPatch M X) (X₀ : ↥M) {x : H2} (h : x.val ∈ P.O) : ((P.chart X₀).symm x).val = P.F x.val := by
  have a := P.maps x.val h x.2
  exact P.lift_val X₀ a.1

/-- The atlas of the patches. -/
@[reducible] def surfaceCharts (P : (X : ↥M) → SmoothPatch M X) : ChartedSpace H2 ↥M where
  atlas := range fun X => (P X).chart X
  chartAt X := (P X).chart X
  mem_chart_source X := (P X).mem
  chart_mem_atlas X := mem_range_self X

theorem surface_isManifold (P : (X : ↥M) → SmoothPatch M X) :
    letI := surfaceCharts P
    IsManifold (𝓡∂ 2) ∞ ↥M := by
  letI := surfaceCharts P
  refine isManifold_of_contDiffOn (𝓡∂ 2) ∞ ↥M ?_
  rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
  have key : ∀ x ∈ (𝓡∂ 2).symm ⁻¹' (((P X).chart X).symm ≫ₕ (P Y).chart Y).source ∩ range (𝓡∂ 2),
      x ∈ (P X).O ∧ (P X).F x ∈ (P Y).W ∧
        ((𝓡∂ 2) ∘ (((P X).chart X).symm ≫ₕ (P Y).chart Y) ∘ (𝓡∂ 2).symm) x = (P Y).G ((P X).F x) := by
    rintro x ⟨hx,hr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hr
    have e : ((𝓡∂ 2).symm x).val = x := model_symm hr
    have h₁ : ((𝓡∂ 2).symm x).val ∈ (P X).O := hx.1
    have h₂ : (((P X).chart X).symm ((𝓡∂ 2).symm x)).val ∈ (P Y).W := hx.2
    refine ⟨by rwa [e] at h₁,by rwa [(P X).chart_symm X h₁,e] at h₂,?_⟩
    change ((P Y).chart Y (((P X).chart X).symm ((𝓡∂ 2).symm x))).val = _
    rw [(P Y).chart_val Y h₂,(P X).chart_symm X h₁,e]
  intro x hx
  have a := key x hx
  have c := ((P Y).smoothG.contDiffAt ((P Y).openW.mem_nhds a.2.1)).comp x ((P X).smoothF.contDiffAt ((P X).openO.mem_nhds a.1))
  exact c.contDiffWithinAt.congr (fun z hz => (key z hz).2.2) a.2.2

theorem surface_boundary (P : (X : ↥M) → SmoothPatch M X) (X : ↥M) :
    letI := surfaceCharts P
    (𝓡∂ 2).IsBoundaryPoint X ↔ ‖X.val‖ = 1 := by
  letI := surfaceCharts P
  rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
  have a := (P X).back X ⟨X.2,(P X).mem⟩
  have r := (P X).rim _ a.1 a.2.1
  rw [a.2.2] at r
  change 0 = ((P X).chart X X).val 0 ↔ _
  rw [(P X).chart_val X (P X).mem,eq_comm]
  exact r

/-- The inverse function theorem with a smooth chart. -/
theorem smooth_local_chart {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {H : V → W} {U : Set V} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) {y : V} (hy : y ∈ U) {L : V ≃L[ℝ] W}
    (hL : fderiv ℝ H y = L) : ∃ e : OpenPartialHomeomorph V W, y ∈ e.source ∧ e.source ⊆ U ∧ (e : V → W) = H ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have c : ContDiffAt ℝ ∞ H y := hH.contDiffAt (hU.mem_nhds hy)
  have d : HasFDerivAt H (L : V →L[ℝ] W) y := by rw [← hL]; exact (c.differentiableAt (by simp)).hasFDerivAt
  let e := c.toOpenPartialHomeomorph H d (by simp)
  have eH : (e : V → W) = H := c.toOpenPartialHomeomorph_coe d (by simp)
  have ys : y ∈ e.source := c.mem_toOpenPartialHomeomorph_source d (by simp)
  have inv : ∀ᶠ z in 𝓝 y, z ∈ U ∧ fderiv ℝ H z ∈ range ((↑) : (V ≃L[ℝ] W) → V →L[ℝ] W) := by
    refine Eventually.and (hU.mem_nhds hy) ?_
    have f : ContinuousAt (fderiv ℝ H) y := (c.fderiv_right (m := 0) (by simp)).continuousAt
    exact f.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L,hL.symm⟩)
  obtain ⟨A,hA,oA,yA⟩ := _root_.eventually_nhds_iff.mp inv
  refine ⟨e.restrOpen A oA,⟨ys,yA⟩,fun z hz => (hA z hz.2).1,eH,?_⟩
  intro x hx
  have h₁ : x ∈ e.target := hx.1
  have h₂ : e.symm x ∈ A := hx.2
  obtain ⟨zU,L',hL'⟩ := hA _ h₂
  have c' := hH.contDiffAt (hU.mem_nhds zU)
  refine (e.contDiffAt_symm (f₀' := L') h₁ ?_ ?_).contDiffWithinAt
  · rw [eH,hL']
    exact (c'.differentiableAt (by simp)).hasFDerivAt
  · rw [eH]
    exact c'

/-- A patch straightens the surface: in suitable smooth coordinates of the space it is the inclusion of the coordinate plane. -/
theorem SmoothPatch.straighten (P : SmoothPatch M X) (hX : X ∈ M) : ∃ (A : (E2 × ℝ) ≃L[ℝ] E3) (e : OpenPartialHomeomorph E3 E3),
    X ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ x ∈ P.O, e (P.F x) = A (x,0) := by
  have b := P.back X ⟨hX,P.mem⟩
  have dG : HasFDerivAt P.G (fderiv ℝ P.G X) X :=
    ((P.smoothG.contDiffAt (P.openW.mem_nhds P.mem)).differentiableAt (by simp)).hasFDerivAt
  have dF : HasFDerivAt P.F (fderiv ℝ P.F (P.G X)) (P.G X) :=
    ((P.smoothF.contDiffAt (P.openO.mem_nhds b.1)).differentiableAt (by simp)).hasFDerivAt
  let g := fderiv ℝ P.G X
  let f := fderiv ℝ P.F (P.G X)
  have gf : g.comp f = ContinuousLinearMap.id ℝ E2 := by
    have dG' : HasFDerivAt P.G g (P.F (P.G X)) := by rw [b.2.2]; exact dG
    refine (dG'.comp (P.G X) dF).unique ((hasFDerivAt_id (P.G X)).congr_of_eventuallyEq ?_)
    filter_upwards [P.openO.mem_nhds b.1] with x hx
    exact P.left x hx
  have surj : Surjective g.toLinearMap := fun v => ⟨f v,congrArg (fun T : E2 →L[ℝ] E2 => T v) gf⟩
  have dim : Module.finrank ℝ (LinearMap.ker g.toLinearMap) = 1 := by
    have := g.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top] at this
    simp only [finrank_euclideanSpace,Fintype.card_fin] at this
    omega
  obtain ⟨n,n₀,hn⟩ := finrank_eq_one_iff'.mp dim
  let H : E3 → E2 × ℝ := fun Z => (P.G Z,⟪n.val,Z-P.F (P.G Z)⟫)
  let U := P.W ∩ P.G ⁻¹' P.O
  have oU : IsOpen U := P.smoothG.continuousOn.isOpen_inter_preimage P.openW P.openO
  have cH : ContDiffOn ℝ ∞ H U := by
    have cG := P.smoothG.mono (inter_subset_left : U ⊆ P.W)
    exact cG.prodMk (contDiffOn_const.inner ℝ (contDiffOn_id.sub (P.smoothF.comp cG fun _ h => h.2)))
  have dH : HasFDerivAt H (g.prod ((innerSL ℝ n.val).comp (ContinuousLinearMap.id ℝ E3-f.comp g))) X :=
    dG.prodMk ((innerSL ℝ n.val).hasFDerivAt.comp X ((hasFDerivAt_id X).sub (dF.comp X dG)))
  have inj : Injective (fderiv ℝ H X).toLinearMap := by
    rw [dH.fderiv]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h₁ : g v = 0 := congrArg Prod.fst hv
    have h₂ : ⟪n.val,v-f (g v)⟫ = 0 := congrArg Prod.snd hv
    rw [h₁,map_zero,sub_zero] at h₂
    obtain ⟨c,hc⟩ := hn ⟨v,h₁⟩
    have hc' : c • n.val = v := congrArg Subtype.val hc
    rw [← hc',real_inner_smul_right,mul_eq_zero] at h₂
    rcases h₂ with h | h
    · rw [← hc',h,zero_smul]
    · exact absurd (Subtype.ext (inner_self_eq_zero.mp h)) n₀
  let L := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ H X).toLinearMap inj (by simp)).toContinuousLinearEquiv
  obtain ⟨e,h₁,h₂,h₃,h₄⟩ := smooth_local_chart oU cH ⟨P.mem,b.1⟩ (L := L) (ContinuousLinearMap.ext fun v => rfl)
  let A : (E2 × ℝ) ≃L[ℝ] E3 := L.symm
  refine ⟨A,e.trans A.toHomeomorph.toOpenPartialHomeomorph,⟨h₁,mem_univ _⟩,?_,?_,?_⟩
  · have : ContDiffOn ℝ ∞ (A ∘ H) e.source := A.contDiff.comp_contDiffOn (cH.mono h₂)
    refine (this.mono inter_subset_left).congr fun Z _ => ?_
    change A (e Z) = A (H Z)
    rw [h₃]
  · exact h₄.comp A.symm.contDiff.contDiffOn fun x hx => hx.2
  · intro x hx
    change A (e (P.F x)) = _
    rw [h₃]
    change A (P.G (P.F x),⟪n.val,P.F x-P.F (P.G (P.F x))⟫) = _
    rw [P.left x hx,sub_self,inner_zero_right]

/-- **The inclusion is an immersion.** -/
theorem surface_immersion (P : (X : ↥M) → SmoothPatch M X) {n : ℕ∞ω} (hn : n ≤ ∞) :
    letI := surfaceCharts P
    IsImmersion (𝓡∂ 2) 𝓘(ℝ,E3) n (Subtype.val : ↥M → E3) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  refine IsImmersionOfComplement.isImmersion (F := ℝ) fun X => ?_
  obtain ⟨A,e,h₁,h₂,h₃,h₄⟩ := (P X).straighten X.2
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E3) ∞ E3 := by
    rw [IsManifold.mem_maximalAtlas_iff]
    apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
    rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp] using h₂
    · simpa [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp] using h₃
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt A (chartAt H2 X) e
    (mem_chart_source H2 X) h₁ (IsManifold.maximalAtlas_subset_of_le hn (IsManifold.chart_mem_maximalAtlas X))
    (IsManifold.maximalAtlas_subset_of_le hn he) ?_
  intro x hx
  rw [OpenPartialHomeomorph.extend_target] at hx
  have r : 0 ≤ x 0 := by
    have := hx.2
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have o : ((𝓡∂ 2).symm x).val ∈ (P X).O := hx.1
  change e (((P X).chart X).symm ((𝓡∂ 2).symm x)).val = A (x,0)
  rw [(P X).chart_symm X o,h₄ _ o,model_symm r]


end SteklovLean.Realization.Assembly
