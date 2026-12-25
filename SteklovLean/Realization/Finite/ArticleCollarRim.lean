module

public import SteklovLean.Realization.Finite.ArticleCollarGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The outer semicircle of the interpolation chart and the actual sheet cut. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def collarArc (ρ : ℝ) := {y : Plane | 0 ≤ y.1 ∧ physicalRadiusFlatDisplacement y = 4*ρ}

theorem collarArc_subset {ρ : ℝ} (hr : 0 ≤ ρ) : collarArc ρ ⊆ halfAnnulus ρ :=
  fun _ hy => ⟨hy.1,by linarith [hy.2],hy.2.le⟩

theorem collarArc_approach {ρ : ℝ} (hr : 0 < ρ) {y : Plane} (hy : y ∈ collarArc ρ) :
    y ∈ closure {z ∈ halfAnnulus ρ | physicalRadiusFlatDisplacement z < 4*ρ} := by
  have h : (1:ℝ) ∈ closure (Ico (3/4:ℝ) 1) := by
    rw [closure_Ico (by norm_num)]
    norm_num
  have H := (show Continuous (fun t : ℝ => t • y) by fun_prop).continuousWithinAt.mem_closure_image h
  rw [one_smul] at H
  refine closure_mono ?_ H
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have he : physicalRadiusFlatDisplacement (t • y) = t*(4*ρ) := by
    rw [← hy.2]
    apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _)
      (mul_nonneg ht0 (physicalRadiusFlatDisplacement_nonneg _))).mp
    rw [physicalRadiusFlatDisplacement_sq,mul_pow,physicalRadiusFlatDisplacement_sq]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  exact ⟨⟨mul_nonneg ht0 hy.1,by rw [he]; nlinarith,by rw [he]; nlinarith⟩,by rw [he]; nlinarith⟩

theorem collarAtlas.source_retained (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (i : Fin 2) (j : V) {y : Plane} (hy : y ∈ halfAnnulus (Real.sqrt τ)) :
    h.source i j y ∈ verticalSheets A τ d i ↔ physicalRadiusFlatDisplacement y = 4*Real.sqrt τ := by
  let q := h.source i j y
  let X := rimFrame c (A.boundaryAngle j) (h.sheet i j y)
  obtain ⟨hp,hq,he⟩ := h.source_spec i j hy
  have hu : centreDistance (seamPole A (.inr j)) q < 16*Real.sqrt τ :=
    hq.trans_lt (by linarith [Real.sqrt_pos.mpr ht])
  have htest : verticalCutTest A (Real.sqrt τ) (.inr j) (h.sheet i j y) ↔
      physicalRadiusFlatDisplacement y = 4*Real.sqrt τ := by
    change halfCutTest (Real.sqrt τ) X ↔ _
    rw [halfCutTest_iff (h.frame_ne i j ht hy)]
    have e : physicalRadiusFlatDisplacement y ^ 2 =
        (sphereChartInverse X).ofLp 0 ^ 2 + (sphereChartInverse X).ofLp 1 ^ 2 := by
      rw [physicalRadiusFlatDisplacement_sq]
      change ((sphereChartInverse X).ofLp 0,(sphereChartInverse X).ofLp 1) = y at he
      exact congrArg (fun z : Plane => z.1^2 + z.2^2) he.symm
    rw [← e,sq_le_sq₀ (by positivity) (physicalRadiusFlatDisplacement_nonneg _)]
    exact ⟨fun a => le_antisymm hy.2.2 a,fun a => a.ge⟩
  constructor
  · intro H
    exact htest.mp ((mem_iInter.mp H.2 (.inr j)).resolve_left hu.not_ge)
  · intro H
    refine ⟨hp.1.1,mem_iInter.mpr fun k => ?_⟩
    by_cases e : Sum.inr j = k
    · subst k
      exact Or.inr (htest.mpr H)
    · left
      change 16*Real.sqrt τ ≤ centreDistance (seamPole A k) q
      exact le_of_not_gt fun hk => disjoint_left.mp (hs e) hu.le hk.le

theorem collarAtlas.arc_frontier (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (i : Fin 2) (j : V) :
    MapsTo (h.source i j) (collarArc (Real.sqrt τ))
      (frontier (removedRegion A τ d i (.inr j))) := by
  intro y hy
  have hr := Real.sqrt_pos.mpr ht
  have ha := collarArc_subset hr.le hy
  have hret := (h.source_retained ht hs i j ha).mpr hy.2
  refine ⟨?_,fun hi => (interior_subset hi).2 hret⟩
  have hc := ((h.source_lipschitz i j).continuousOn y ha).mono
    (show {z ∈ halfAnnulus (Real.sqrt τ) | physicalRadiusFlatDisplacement z < 4*Real.sqrt τ}
      ⊆ halfAnnulus (Real.sqrt τ) from fun _ hz => hz.1)
  refine closure_mono ?_ (hc.mem_closure_image (collarArc_approach hr hy))
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  exact ⟨(h.source_spec i j hz).2.1.trans_lt (by linarith),
    fun hm => hz'.ne ((h.source_retained ht hs i j hz).mp hm)⟩

theorem collar_axis :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1/2 →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (q : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ),
      ‖collarLift θ q‖ < ε → |f q| < ε →
      let y := collarCoord c θ (outerSheet c f q)
      0 ≤ y.1 ∧ (y.1 = 0 ↔ (q.1 : ℝ) = Real.artanh c) := by
  obtain ⟨a,ha,H⟩ := uniform_collarChart_error (half_pos one_pos) le_rfl
  obtain ⟨b,hb,E⟩ := outerSheet_sphere
  refine ⟨min a b,by positivity,?_⟩
  intro d hd hd1 c θ q f hq hf y
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  let p := boundaryCylinderPoint c q.2
  let g := fun _ : HalfCylinder (Real.artanh c) => f q
  let u := (collarLift θ p,g p)
  let v := (collarLift θ q,f q)
  let t := (q.1 : ℝ)-Real.artanh c
  have ht : 0 ≤ t := sub_nonneg.mpr q.1.property
  have hv : ‖v‖ < a := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (lt_min_iff.mp hq).1 (lt_min_iff.mp hf).1
  have hu : ‖u‖ < a := by
    have h := (norm_snd_le (collarLift θ q)).trans_lt (lt_min_iff.mp hq).1
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs]
    refine max_lt (max_lt ?_ h) (lt_min_iff.mp hf).1
    change ‖Real.artanh c-Real.artanh c‖ < _
    simpa using ha
  have h0 : (collarCoord c θ (outerSheet c g p)).1 = 0 := by
    change (sphereChartInverse (rimFrame c θ (outerSheet c g p))).ofLp 0 = 0
    rw [sphereChartInverse_axis_coord,rimFrame_norm,E hc.1 hc.2 g q.2 (lt_min_iff.mp hf).2]
    ring
  have he : v.1-u.1 = (t,0) := by
    simp [u,v,p,collarLift,boundaryCylinderPoint,t]
  have hn : ‖v-u‖ = t := by
    rw [Prod.norm_def,Prod.fst_sub,he,Prod.norm_def,Prod.snd_sub]
    change max (max ‖t‖ ‖(0:ℝ)‖) ‖f q-f q‖ = _
    simp [Real.norm_eq_abs,abs_of_nonneg ht,ht]
  have hi := (norm_fst_le _).trans (H hd hd1 θ u v hu hv)
  change ‖(collarChart (edgeMark c θ.toReal,v)).1.1 -
    (collarChart (edgeMark c θ.toReal,u)).1.1 - c*(v.1-u.1).1‖ ≤ 1/2/2*‖v-u‖ at hi
  rw [he,hn,show (collarChart (edgeMark c θ.toReal,u)).1 = _ from collarChart_graph θ p g,
    h0,sub_zero,show (collarChart (edgeMark c θ.toReal,v)).1 = _ from collarChart_graph θ q f,
    Real.norm_eq_abs] at hi
  change |y.1-c*t| ≤ _ at hi
  have hl : t/4 ≤ y.1 := by linarith [abs_le.mp hi,mul_le_mul_of_nonneg_right hc2 ht]
  refine ⟨by linarith,fun e => sub_eq_zero.mp (show t = 0 by linarith),fun e => ?_⟩
  rw [show t = 0 from sub_eq_zero.mpr e,mul_zero,sub_zero,mul_zero] at hi
  exact abs_nonpos_iff.mp hi

end SteklovLean.Realization.Finite.BridgeScale
