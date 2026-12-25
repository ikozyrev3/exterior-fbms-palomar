module

public import SteklovLean.Realization.Finite.ArticleCollarFrontier
public import SteklovLean.Realization.Finite.ArticleVerticalCollarChart
public import SteklovLean.Realization.Finite.BoundaryFiniteHalfDiskAssembly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Compare the signed outer heights to the unperturbed physical middle graph. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c τ d r : ℝ} {U V : Type}

theorem verticalCollar_graph (θ : Real.Angle) (q : HalfCylinder (Real.artanh c))
    (f : HalfCylinder (Real.artanh c) → ℝ) :
    (verticalCollar (edgeMark c θ.toReal,(collarLift θ q,f q))).2 =
      rimHeight c θ (outerSheet c f q) := by
  let u := θ.toReal+Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))
  have hu : (u : AddCircle (2*Real.pi)) = q.2 := by
    unfold u
    rw [AddCircle.coe_add,show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal _,
      show ((Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))) : AddCircle (2*Real.pi)) = q.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,
      add_sub_cancel]
  have h : (annulusCylinderPosition c q,articleAnnulusCylinderNormal c q) =
      collarPhase (edgeMark c θ.toReal,(collarLift θ q,f q)) := by
    change (_,_) = AnnulusGraph.normalPhase c (Real.artanh c+((q.1 : ℝ)-Real.artanh c),u)
    rw [add_sub_cancel]
    have eq : q = (q.1,(u : AddCircle (2*Real.pi))) := Prod.ext rfl hu.symm
    conv_lhs => rw [eq,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
    rfl
  change _ = rimHeight c θ (AnnulusGraph.endpoint ((annulusCylinderPosition c q,
    articleAnnulusCylinderNormal c q),f q))
  rw [h]
  rfl

theorem native_collar_base (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) (w : Plane) (hw : 0 ≤ w.1) :
    (collarChart (edgeMark c θ,(w,0))).1 = nativeBoundaryHorizontal c θ w ∧
    (verticalCollar (edgeMark c θ,(w,0))).2 = nativeBoundaryChartHeight c θ w := by
  let t := Real.artanh c+w.1
  let a := θ+w.2
  let P := annulusPosition c t a
  let N := annulusNormal t a
  obtain ⟨δ,C,hδ,_,H⟩ := endpoint_displacement
  have hn := annulusNormal_unit t a
  rw [real_inner_self_eq_norm_sq] at hn
  have he := H P N 0 (annulusPosition_norm_ge_one_of_boundary hc hc1
    (le_add_of_nonneg_right hw)) (by unfold N; nlinarith [norm_nonneg (annulusNormal t a)])
    (by simpa using hδ.le)
  rw [abs_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at he
  unfold collarChart verticalCollar
  have hh : AnnulusGraph.endpoint (collarPhase (edgeMark c θ,(w,0)),(0:ℝ)) = P := he
  dsimp only
  rw [hh]
  exact ⟨rfl,rfl⟩

theorem native_collar_source {A : FiniteDoublingData c U V} [Fintype U] [Fintype V]
    (θ : Real.Angle) (w : Plane) (hc : 0 < c) (hw : 0 ≤ w.1) :
    let q := collarSource c θ (c • w)
    finiteDoublingVerticalHalfGapPullback θ.toReal τ d A w =
      nativeBoundaryVerticalDenom c θ.toReal w * finiteDoublingField τ d A q := by
  intro q
  have ht := le_add_of_nonneg_right (a := Real.artanh c) hw
  have hq : q = (⟨Real.artanh c+w.1,ht⟩,((θ.toReal+w.2 : ℝ) : Real.Angle)) := by
    apply Prod.ext
    · apply Subtype.ext
      simp [q,collarSource,mul_div_cancel_left₀ _ hc.ne',max_eq_left hw]
    · simp [q,collarSource,mul_div_cancel_left₀ _ hc.ne']
  rw [hq]
  unfold finiteDoublingVerticalHalfGapPullback
  rw [dite_eq_left ht]
  simp only [nativeBoundaryVerticalDenom,finiteDoublingBridgeUpperGraph,finiteDoublingBridgeLowerGraph]
  ring_nf
  rfl

theorem gap_field_pos {A : FiniteDoublingData c U V} [Fintype U] [Fintype V]
    (θ : Real.Angle) (w : Plane) (hc : 0 < c) (hw : 0 ≤ w.1)
    (hp : 0 < finiteDoublingVerticalHalfGapPullback θ.toReal τ d A w) :
    0 < finiteDoublingField τ d A (collarSource c θ (c • w)) := by
  rw [native_collar_source θ w hc hw] at hp
  have hn (Y : ExteriorAmbient) : 0 ≤ sphereChartDenom Y := by
    have h := PiLp.norm_apply_le Y 0
    rw [Real.norm_eq_abs] at h
    unfold sphereChartDenom
    nlinarith [le_abs_self (Y.ofLp 0),sq_nonneg (‖Y‖-2)]
  exact pos_of_mul_pos_right hp (hn _)

variable [Fintype U] [Fintype V]

theorem collar_signed_order :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d < 1/2 → 0 < τ → Real.sqrt τ ≤ δ →
    ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
    separateShells A τ → collarBound A τ d (1/4) →
    (∀ q ∈ collarSet A (Real.sqrt τ), |finiteDoublingField τ d A q| ≤ Real.sqrt τ) →
    ∀ {r : ℝ} (h : collarAtlas A τ d r) (j : V) (x : Plane), x ∈ halfAnnulus (Real.sqrt τ) →
    let c := realizationCriticalParameter d
    let θ := Real.Angle.toReal (A.boundaryAngle j)
    ∀ w : Plane, 0 ≤ w.1 → ‖w‖ ≤ 4*‖x‖ → nativeBoundaryHorizontal c θ w = x →
    0 < finiteDoublingVerticalHalfGapPullback θ τ d A w →
    h.height 0 j x < nativeBoundaryChartHeight c θ w ∧
      nativeBoundaryChartHeight c θ w < h.height 1 j x := by
  obtain ⟨ε,hε,H⟩ := verticalCollar_order
  obtain ⟨η,hη,G⟩ := uniform_collarChart_error (m := 1/16) (by norm_num) (by norm_num)
  obtain ⟨s,hs,B⟩ := halfBox_mem_collar (U := U) (V := V)
  refine ⟨min (min (ε/720) (η/32)) (min s (1/720)),by positivity,?_⟩
  intro d τ hd hd1 ht hδ A hsep hb hf r h j x hx c θ w hw hwn he hp
  let ρ := Real.sqrt τ
  change ρ ≤ _ at hδ
  simp only [le_min_iff] at hδ
  obtain ⟨⟨hε',hη'⟩,hs',h1⟩ := hδ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  let a := A.boundaryAngle j
  let p := collarSource c a (c • w)
  obtain ⟨hl,hu⟩ := halfAnnulus_norm hx
  have hw16 : ‖w‖ ≤ 16*ρ := by change ‖x‖ ≤ 4*ρ at hu; linarith
  have hw0 : ‖(w,(0:ℝ))‖ = ‖w‖ := by simp [Prod.norm_def]
  have base := native_collar_base hc0 hc1 θ w hw
  have hbox : c • w ∈ halfBox x (ρ/2) := by
    refine ⟨mul_nonneg hc0.le hw,?_⟩
    have g := G hd hd1.le a 0 (w,0) (by simpa using hη) (by rw [hw0];linarith)
    change ‖(collarChart (edgeMark c θ,(w,0))).1 - (collarChart (edgeMark c θ,0)).1 -
      c • (w-0)‖ ≤ 1/16/2 * ‖(w,(0:ℝ))-0‖ at g
    rw [base.1,he,collarChart_zero hc0 hc1,sub_zero,sub_zero,sub_zero,hw0,norm_sub_rev] at g
    linarith
  obtain ⟨hpc,hpl,hpe⟩ := B hc hc1 ht hs' A hsep j x hl hu _ hbox
  rw [inv_smul_smul₀ hc0.ne'] at hpe
  have hfp := gap_field_pos a w hc0 hw hp
  have bound (i : Fin 2) :
      let f := doublingSheets τ d A i
      let q := h.source i j x
      |f q-f p| ≤ 1/2*|f q| ∧
        |h.height i j x-nativeBoundaryChartHeight c θ w-f q| ≤ 1/4*|f q| := by
    intro f q
    obtain ⟨hq,hq15,hqe⟩ := h.source_spec i j hx
    have hq360 : ‖collarLift a q‖ ≤ 360*ρ :=
      (collarLift_le_distance (critical_neck_lower hd hd1) a q).trans
        (by change centreDistance (boundaryCylinderPoint c a) q ≤ 15*ρ at hq15; linarith)
    have hfn : |f q| ≤ ρ := by
      unfold f doublingSheets
      split <;> simpa using hf q hq.1
    have hqε : ‖(collarLift a q,f q)‖ < ε := by
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_lt (by linarith) (by linarith)
    have eq : (collarChart (edgeMark c θ,(collarLift a q,f q))).1 =
        (collarChart (edgeMark c θ,(w,0))).1 :=
      (collarChart_graph a q f).trans (hqe.trans (base.1.trans he).symm)
    have hv := H hd hd1.le a (w,0) (collarLift a q,f q) (by rw [hw0];linarith) hqε eq
    change ‖collarLift a q-w‖ ≤ |f q-0| ∧
      |(verticalCollar (edgeMark c θ,(collarLift a q,f q))).2 -
      (verticalCollar (edgeMark c θ,(w,0))).2 - (f q-0)| ≤ 1/4*|f q-0| at hv
    rw [sub_zero,base.2,verticalCollar_graph] at hv
    have hm := collarLift_difference a p q (by rw [hpe];linarith) (by linarith)
    rw [hpe] at hm
    exact ⟨(hb i p hpc q hq.1).trans (by linarith [hv.1]),hv.2⟩
  have L := bound 0
  have R := bound 1
  dsimp only [doublingSheets] at L R
  simp only [ite_true,ite_false,one_ne_zero] at L R
  change 0 < finiteDoublingField τ d A p at hfp
  constructor
  · rcases le_total 0 (finiteDoublingField τ d A (h.source 0 j x)) with e|e
    · rw [abs_neg,abs_of_nonneg e] at L
      linarith [abs_le.mp L.1,abs_le.mp L.2]
    · rw [abs_of_nonneg (neg_nonneg.mpr e)] at L
      linarith [abs_le.mp L.1]
  · rcases le_total 0 (finiteDoublingField τ d A (h.source 1 j x)) with e|e
    · rw [abs_of_nonneg e] at R
      linarith [abs_le.mp R.1,abs_le.mp R.2]
    · rw [abs_of_nonpos e] at R
      linarith [abs_le.mp R.1]

end SteklovLean.Realization.Finite.BridgeScale
