module

public import SteklovLean.Realization.Finite.ArticleStackingCollarAtlas
public import SteklovLean.Realization.Finite.ArticleStackingEdgeChart
public import SteklovLean.Realization.Finite.ArticleVerticalCollarChart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Vertical graphs of the two sheets adjacent to a half bridge over the
interpolation half annulus, in the moved cut frame. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
private abbrev Box := Plane × ℝ
private abbrev Frame := ℝ × (ℝ × ℝ)

private def vert := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

/-- Vertical coordinate of the normal flow in the moved cut frame. -/
def cutVerticalChart (c : ℝ) (z : Frame × Box) : Box :=
  (z.2.1,vert (sphereChartInverse (cutCollarPoint c z)))

private theorem axis_ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
  intro e
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  norm_num [sphereChartXAxis] at h

theorem cutVerticalChart_zero (c θ : ℝ) (w : Box) :
    cutVerticalChart c ((θ,(0,0)),w) = verticalCollar (edgeMark c θ,w) := by
  unfold cutVerticalChart verticalCollar cutCollarPoint
  dsimp only
  rw [articleHalfRecenteringQTranspose_zero_parameters]
  rfl

theorem cutVerticalChart_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (cutVerticalChart c) ((θ,(0,0)),0) := by
  let x : Frame × Box := ((θ,(0,0)),0)
  have hi : ContDiffAt ℝ ∞ sphereChartInverse (cutCollarPoint c x) := by
    rw [cutCollarPoint_centre hc hc1 θ]
    exact (sphereChartInverse_contDiffAt_of_not_southPole _ axis_ne).of_le (by simp)
  exact (show ContDiffAt ℝ ∞ (fun z : Frame × Box => z.2.1) x by fun_prop).prodMk
    (vert.contDiff.contDiffAt.comp x (hi.comp x (cutCollarPoint_smooth hc hc1 θ)))

theorem cutVerticalChart_linear {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    horizontalPartialDerivative (cutVerticalChart c) ((θ,(0,0)),0) =
      (1:ℝ) • ContinuousLinearMap.id ℝ Box := by
  rw [one_smul,← verticalCollar_linear hc hc1 θ]
  unfold horizontalPartialDerivative
  congr 1
  funext w
  exact cutVerticalChart_zero c θ w

theorem cutVerticalChart_error {m : ℝ} (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (θ : Real.Angle) (b p : ℝ) (x y : Box), |b| < ε → |p| < ε →
      ‖x‖ < ε → ‖y‖ < ε →
      |(cutVerticalChart (4/5) ((θ.toReal,(b,p)),y)).2 -
        (cutVerticalChart (4/5) ((θ.toReal,(b,p)),x)).2 - (y.2-x.2)| ≤ m*‖y-x‖ := by
  let K : Set (Frame × Box) := (fun t : ℝ => ((t,(0,0)),0)) '' Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨ε,hε,H⟩ := uniform_nearby_linearization (cutVerticalChart (4/5)) 1 K hK hm
    (by rintro _ ⟨t,_,rfl⟩; exact cutVerticalChart_smooth (by norm_num) (by norm_num) t)
    (by rintro _ ⟨t,_,rfl⟩; exact cutVerticalChart_linear (by norm_num) (by norm_num) t)
  refine ⟨ε,hε,?_⟩
  intro θ b p x y hb hp hx hy
  have h := H ((θ.toReal,(0,0)),0) ⟨_,abs_le.mp (Real.Angle.abs_toReal_le_pi θ),rfl⟩
    (θ.toReal,(b,p)) (by simp [Prod.dist_eq,hb,hp])
    x (by simpa [mem_ball] using hx) y (by simpa [mem_ball] using hy)
  rw [one_smul] at h
  exact (norm_snd_le _).trans h

/-- Height of an ambient point in the moved cut frame. -/
def stackCutHeight (θ : Real.Angle) (b p : ℝ) (Z : ExteriorAmbient) : ℝ :=
  (sphereChartInverse (stackCutFrame θ b p Z)).ofLp 2

theorem stackVerticalChart_graph (θ : Real.Angle) (b p : ℝ) (q : stackCylinder)
    (f : stackCylinder → ℝ) :
    (cutVerticalChart (4/5) ((θ.toReal,(b,p)),(collarLift θ q,f q))).2 =
      stackCutHeight θ b p (outerSheet (4/5) f q) := by
  let u := θ.toReal+Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))
  have hu : (u : AddCircle (2*Real.pi)) = q.2 := by
    unfold u
    rw [AddCircle.coe_add,show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal _,
      show ((Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))) : AddCircle (2*Real.pi)) =
        q.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,add_sub_cancel]
  have h : (annulusCylinderPosition (4/5) q,articleAnnulusCylinderNormal (4/5) q) =
      collarPhase (edgeMark (4/5) θ.toReal,(collarLift θ q,f q)) := by
    change (_,_) = AnnulusGraph.normalPhase (4/5)
      (Real.artanh (4/5)+((q.1 : ℝ)-Real.artanh (4/5)),u)
    rw [add_sub_cancel]
    have eq : q = (q.1,(u : AddCircle (2*Real.pi))) := Prod.ext rfl hu.symm
    conv_lhs => rw [eq,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
    rfl
  change _ = stackCutHeight θ b p (AnnulusGraph.endpoint ((annulusCylinderPosition (4/5) q,
    articleAnnulusCylinderNormal (4/5) q),f q))
  rw [h]
  rfl

/-- Two points with the same horizontal coordinates are ordered vertically as
their normal heights, and their base points differ by a small multiple of the
height difference. -/
theorem stack_vertical_order :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (θ : Real.Angle) (b p : ℝ) (x y : Box), |b| < ε → |p| < ε →
      ‖x‖ < ε → ‖y‖ < ε →
      (cutCollarChart (4/5) ((θ.toReal,(b,p)),y)).1 =
        (cutCollarChart (4/5) ((θ.toReal,(b,p)),x)).1 →
      ‖y.1-x.1‖ ≤ 1/16*|y.2-x.2| ∧
      |(cutVerticalChart (4/5) ((θ.toReal,(b,p)),y)).2 -
        (cutVerticalChart (4/5) ((θ.toReal,(b,p)),x)).2 - (y.2-x.2)| ≤ 1/16*|y.2-x.2| := by
  obtain ⟨r,hr,H⟩ := stackCollarChart_error (m := 1/40) (by norm_num)
  obtain ⟨s,hs,G⟩ := cutVerticalChart_error (m := 1/16) (by norm_num)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro θ b p x y hb hp hx hy he
  rw [lt_min_iff] at hb hp hx hy
  have h := H θ b p x y hb.1 hp.1 hx.1 hy.1
  rw [he,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 4/5)] at h
  have hn : ‖y-x‖ = max ‖y.1-x.1‖ |y.2-x.2| := rfl
  have hu : ‖y.1-x.1‖ ≤ |y.2-x.2| := by
    by_contra! hlt
    rw [hn,max_eq_left hlt.le] at h
    linarith [abs_nonneg (y.2-x.2)]
  rw [hn,max_eq_right hu] at h
  have h2 := G θ b p x y hb.2 hp.2 hx.2 hy.2
  rw [hn,max_eq_right hu] at h2
  exact ⟨by linarith [abs_nonneg (y.2-x.2)],h2⟩

/-- A sheet as a vertical graph: `g` is the base point and `h` the height over
the half annulus of the mark. -/
structure stackSheetGraph (θ : Real.Angle) (b p ρ : ℝ) (f : stackCylinder → ℝ)
    (S : Set stackCylinder) (g : Plane → stackCylinder) (h : Plane → ℝ) : Prop where
  base : ∀ y ∈ halfAnnulus ρ, g y ∈ S ∧
    centreDistance (boundaryCylinderPoint (4/5) θ) (g y) ≤ 15*ρ
  continuous_base : ContinuousOn g (halfAnnulus ρ)
  continuous_height : ContinuousOn h (halfAnnulus ρ)
  lipschitz_base : LipschitzOnWith 4 g (halfAnnulus ρ)
  base_lift : ∀ y ∈ halfAnnulus ρ, ‖collarLift θ (g y)‖ ≤ 10*ρ
  near_identity : ∀ x ∈ halfAnnulus ρ, ∀ y ∈ halfAnnulus ρ,
    ‖y - x - (4/5:ℝ) • (collarLift θ (g y) - collarLift θ (g x))‖ ≤
      1/40*‖collarLift θ (g y) - collarLift θ (g x)‖
  height_le : ∀ y ∈ halfAnnulus ρ, |h y| ≤ ρ
  horizontal : ∀ y ∈ halfAnnulus ρ, stackCollarCoord θ b p (outerSheet (4/5) f (g y)) = y
  graph : ∀ y ∈ halfAnnulus ρ,
    stackFrame θ b p (sphereChart (articlePregluingVerticalGraphPoint h y)) =
      outerSheet (4/5) f (g y)
  rim : ∀ y ∈ halfAnnulus ρ, y.1 = 0 → g y = boundaryCylinderPoint (4/5) (g y).2

theorem stackFrame_cutFrame (θ : Real.Angle) (b p : ℝ) (Z : ExteriorAmbient) :
    stackFrame θ b p (stackCutFrame θ b p Z) = Z := by
  have h := stackCutFrame_frame θ b p ((stackFrame θ b p).symm Z)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h,LinearIsometryEquiv.apply_symm_apply]

theorem stackCut_ne {θ : Real.Angle} {b p : ℝ} {Z : ExteriorAmbient}
    (h : stackCollarCoord θ b p Z ≠ 0) : stackCutFrame θ b p Z + sphereChartXAxis ≠ 0 := by
  intro he
  apply h
  change ((sphereChartInverse (stackCutFrame θ b p Z)).ofLp 0,
    (sphereChartInverse (stackCutFrame θ b p Z)).ofLp 1) = 0
  simp [sphereChartInverse,he]

theorem stackCut_chart {θ : Real.Angle} {b p : ℝ} {Z : ExteriorAmbient}
    (h : stackCollarCoord θ b p Z ≠ 0) (H : Plane → ℝ)
    (e : H (stackCollarCoord θ b p Z) = stackCutHeight θ b p Z) :
    stackFrame θ b p (sphereChart (articlePregluingVerticalGraphPoint H
      (stackCollarCoord θ b p Z))) = Z := by
  have hp : articlePregluingVerticalGraphPoint H (stackCollarCoord θ b p Z) =
      sphereChartInverse (stackCutFrame θ b p Z) := by
    have h0 : (stackCollarCoord θ b p Z).1 = (sphereChartInverse (stackCutFrame θ b p Z)).ofLp 0 := rfl
    have h1 : (stackCollarCoord θ b p Z).2 = (sphereChartInverse (stackCutFrame θ b p Z)).ofLp 1 := rfl
    have h2 : H (stackCollarCoord θ b p Z) =
      (sphereChartInverse (stackCutFrame θ b p Z)).ofLp 2 := e
    ext k
    fin_cases k <;> simp [articlePregluingVerticalGraphPoint,h0,h1,h2]
  rw [hp,sphereChart_rightInverse _ (stackCut_ne h),stackFrame_cutFrame]

/-- Coverage and the Lipschitz inverse give a sheet graph. -/
theorem stackSheetGraph_of_atlas {θ : Real.Angle} {b p ρ : ℝ} {f : stackCylinder → ℝ}
    {S T : Set stackCylinder} (hρ : 0 < ρ)
    (hl : ∀ x ∈ T, ∀ y ∈ T, collarMetric x y ≤
      4*‖stackCollarCoord θ b p (outerSheet (4/5) f y) -
        stackCollarCoord θ b p (outerSheet (4/5) f x)‖ ∧
      ‖stackCollarCoord θ b p (outerSheet (4/5) f y) -
        stackCollarCoord θ b p (outerSheet (4/5) f x) -
          (4/5:ℝ) • (collarLift θ y - collarLift θ x)‖ ≤ 1/40*‖collarLift θ y - collarLift θ x‖)
    (hT : T ⊆ S) (hf : ContinuousOn (outerSheet (4/5) f) S)
    (hv : ∀ x ∈ T, ‖collarLift θ x‖ ≤ 10*ρ →
      |stackCutHeight θ b p (outerSheet (4/5) f x)| ≤ ρ)
    (hc : ∀ y ∈ wideHalfAnnulus ρ, ∃ x ∈ T,
        centreDistance (boundaryCylinderPoint (4/5) θ) x ≤ 15*ρ ∧ ‖collarLift θ x‖ ≤ 10*ρ ∧
        stackCollarCoord θ b p (outerSheet (4/5) f x) = y ∧
        (y.1 = 0 → x = boundaryCylinderPoint (4/5) x.2)) :
    ∃ (g : Plane → stackCylinder) (h : Plane → ℝ), stackSheetGraph θ b p ρ f S g h ∧
      (∀ y ∈ halfAnnulus ρ, g y ∈ T ∧ ‖collarLift θ (g y)‖ ≤ 10*ρ) ∧
      ∀ y, h y = stackCutHeight θ b p (outerSheet (4/5) f (g y)) := by
  classical
  let g : Plane → stackCylinder := fun y => if hy : y ∈ wideHalfAnnulus ρ then (hc y hy).choose
    else boundaryCylinderPoint (4/5) θ
  have hg (y) (hy : y ∈ halfAnnulus ρ) : g y ∈ T ∧
      centreDistance (boundaryCylinderPoint (4/5) θ) (g y) ≤ 15*ρ ∧ ‖collarLift θ (g y)‖ ≤ 10*ρ ∧
      stackCollarCoord θ b p (outerSheet (4/5) f (g y)) = y ∧
      (y.1 = 0 → g y = boundaryCylinderPoint (4/5) (g y).2) := by
    have hw := halfAnnulus_subset_wide hρ.le hy
    simp only [g,dite_eq_left hw]
    exact (hc y hw).choose_spec
  let h := fun y => stackCutHeight θ b p (outerSheet (4/5) f (g y))
  have hne (y) (hy : y ∈ halfAnnulus ρ) :
      stackCollarCoord θ b p (outerSheet (4/5) f (g y)) ≠ 0 := by
    rw [(hg y hy).2.2.2.1]
    intro e
    have := (halfAnnulus_norm hy).1
    rw [e,norm_zero] at this
    linarith
  have hgl : LipschitzOnWith 4 g (halfAnnulus ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have := (hl _ (hg y hy).1 _ (hg x hx).1).1
    rw [(hg x hx).2.2.2.1,(hg y hy).2.2.2.1] at this
    rw [dist_eq_norm]
    exact (collar_dist _ _).trans this
  have hgc : ContinuousOn g (halfAnnulus ρ) := hgl.continuousOn
  have hsc : ContinuousOn (fun y => outerSheet (4/5) f (g y)) (halfAnnulus ρ) :=
    hf.comp hgc fun y hy => hT (hg y hy).1
  refine ⟨g,h,⟨fun y hy => ⟨hT (hg y hy).1,(hg y hy).2.1⟩,hgc,?_,hgl,
    fun y hy => (hg y hy).2.2.1,fun x hx y hy => by
      have := (hl _ (hg x hx).1 _ (hg y hy).1).2
      rwa [(hg x hx).2.2.2.1,(hg y hy).2.2.2.1] at this,
    fun y hy => hv _ (hg y hy).1 (hg y hy).2.2.1,fun y hy => (hg y hy).2.2.2.1,?_,
    fun y hy => (hg y hy).2.2.2.2⟩,fun y hy => ⟨(hg y hy).1,(hg y hy).2.2.1⟩,fun _ => rfl⟩
  · intro y hy
    have h1 := (stackFrame θ b p).symm.continuous.continuousAt.comp_continuousWithinAt (hsc y hy)
    have e (Z) : (stackFrame θ b p).symm Z = stackCutFrame θ b p Z := by
      rw [LinearIsometryEquiv.symm_apply_eq,stackFrame_cutFrame]
    have h2 : ContinuousWithinAt (fun y => stackCutFrame θ b p (outerSheet (4/5) f (g y)))
        (halfAnnulus ρ) y := h1.congr (fun x _ => (e _).symm) (e _).symm
    have hi := (sphereChartInverse_contDiffAt_of_not_southPole _
      (stackCut_ne (hne y hy))).continuousAt
    have h3 := hi.comp_continuousWithinAt
      (f := fun y => stackCutFrame θ b p (outerSheet (4/5) f (g y))) h2
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
      (f := fun y => sphereChartInverse (stackCutFrame θ b p (outerSheet (4/5) f (g y)))) h3
  intro y hy
  have e := (hg y hy).2.2.2.1
  have := stackCut_chart (hne y hy) h (by rw [e])
  rwa [e] at this

/-- Points of a sheet between `ρ` and `15ρ` from one of its marks are retained
from the balls of all its marks. -/
theorem stack_near_mark_base {N : ℕ → ℕ} {M k : ℕ} {w : (i : ℕ) → Fin (N i+1) → Real.Angle}
    {z : StackingNormalizedHeightInput N M} {d ρ : ℝ}
    (sep : stackingPhaseMetricSeparated N M w z.2.1 d) (hρ : ρ < d/100)
    (j : stackMarks (M+2) (stackingHeightSourceCount N) k) {x : stackCylinder}
    (h1 : ρ ≤ centreDistance (stackCentre (stackingPhysicalAngle N M w z) j) x)
    (h2 : centreDistance (stackCentre (stackingPhysicalAngle N M w z) j) x ≤ 15*ρ) :
    x ∈ stackBase (stackingPhysicalAngle N M w z) (M+2) ρ k := by
  intro l
  by_cases hjl : l = j
  · subst l
    exact h1
  have h5 := stack_marks_separated sep l j hjl
  let P := fun q : stackCylinder => annulusCylinderPosition (4/5) q
  let a := stackingPhysicalAngle N M w z
  have h6 := dist_triangle (P (stackCentre a l)) (P x) (P (stackCentre a j))
  rw [dist_comm (P x)] at h6
  have hd : 0 ≤ centreDistance (stackCentre a j) x := dist_nonneg
  change ρ ≤ dist (P (stackCentre a l)) (P x)
  change dist (P (stackCentre a j)) (P x) ≤ 15*ρ at h2
  change ρ ≤ dist (P (stackCentre a j)) (P x) at h1
  change 4/15*d ≤ dist (P (stackCentre a l)) (P (stackCentre a j)) at h5
  linarith

/-- Near a half centre, the two adjacent physical sheets are ordered vertical
graphs over the interpolation half annulus of the moved cut frame. -/
theorem stack_adjacent_graphs (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N M), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < M+2 → ∀ j, ∀ b p : ℝ, |b| ≤ κ*ρ → |p| ≤ κ*ρ →
      ∃ (g₁ g₂ : Plane → stackCylinder) (h₁ h₂ : Plane → ℝ),
        stackSheetGraph (a i j) b p ρ (u i) (stackBase a (M+2) ρ i) g₁ h₁ ∧
        stackSheetGraph (a i j) b p ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂ h₂ ∧
        ∀ y ∈ halfAnnulus ρ, h₁ y < h₂ y := by
  obtain ⟨κ,r,hκ,hr,atlas⟩ := stack_collar_atlas N M hd
  obtain ⟨κ',hκ',mark⟩ := cutCollarChart_mark
  obtain ⟨ε,hε,vert_err⟩ := cutVerticalChart_error (m := 1/40) (by norm_num)
  obtain ⟨ε',hε',order⟩ := stack_vertical_order
  refine ⟨min κ κ',by positivity,?_⟩
  let L := 40 * stackSize N M * stackPoleBound (min (d/6) 1) / q^M
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [atlas,stack_collar_height N M (by norm_num : (0:ℝ) < 1/4),
    stack_collar_lipschitz N M (half_pos one_pos),stack_physical_embeddings N M,
    self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (Real.exp_pos (-C)),h.eventually_lt_const (Real.exp_pos (-(10*C))),
    h.eventually_lt_const (Real.exp_pos (-12)),h.eventually_lt_const (Real.exp_pos (-L)),
    hrt.eventually_lt_const (by positivity : 0 < ε/(20*(κ'+1))),
    hrt.eventually_lt_const (by positivity : 0 < ε'/(20*(κ'+1))),
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/40),
    hrt.eventually_lt_const (by positivity : 0 < d/100)]
    with τ atl height lip emb ht ht1 hC hC10 h12 hL he1 he2 hρ1 hρd
  change 0 < τ at ht
  intro w z hz sep data α a u ρ i hi j b p hb hp
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have logb {c : ℝ} (hc : τ < Real.exp (-c)) : c < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hc,neg_le_abs (Real.log τ)]
  have hs : ‖z.2.2‖ < |Real.log τ| := hz.trans (logb hC)
  have hbκ := hb.trans (mul_le_mul_of_nonneg_right (min_le_left κ κ') pos.le)
  have hpκ := hp.trans (mul_le_mul_of_nonneg_right (min_le_left κ κ') pos.le)
  have hbκ' := hb.trans (mul_le_mul_of_nonneg_right (min_le_right κ κ') pos.le)
  have hpκ' := hp.trans (mul_le_mul_of_nonneg_right (min_le_right κ κ') pos.le)
  let θ := a i j
  have small {e : ℝ} (he : ρ < e/(20*(κ'+1))) : κ'*ρ < e ∧ 10*ρ < e := by
    have := (lt_div_iff₀ (by positivity)).mp he
    have hm := mul_pos hκ' pos
    constructor <;> linarith
  obtain ⟨s1,s2⟩ := small he1
  obtain ⟨s3,s4⟩ := small he2
  -- one adjacent sheet
  have sheet (k : ℕ) (hk : k ∈ Finset.Icc 1 (M+2)) (hik : i = k-1 ∨ i = k) :
      ∃ (g : Plane → stackCylinder) (h : Plane → ℝ),
        stackSheetGraph θ b p ρ (u k) (stackBase a (M+2) ρ k) g h ∧
        (∀ y ∈ halfAnnulus ρ, g y ∈ stackCollarPatch a (M+2) ρ k r θ ∧
          ‖collarLift θ (g y)‖ ≤ 10*ρ) ∧
        ∀ y, h y = stackCutHeight θ b p (outerSheet (4/5) (u k) (g y)) := by
    let J : stackMarks (M+2) (stackingHeightSourceCount N) k := ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩
    obtain ⟨A,B⟩ := atl w q z hq hq1 hs sep data k hk J b p hbκ hpκ
    have hlog := logb h12
    have cont : ContinuousOn (outerSheet (4/5) (u k)) (stackBase a (M+2) ρ k) := by
      have sub : stackBase a (M+2) ρ k ⊆ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
        intro x hx
        have hh := stackBase_retained a ht ht1 hlog hx
        have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
          (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
        exact ⟨fun hi j => le.trans (hh.1 hi j),fun hi j => le.trans (hh.2 hi j)⟩
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((emb w q z hq hq1 hs data).1 k hk _ sub (stackBase_closed a ρ)).1.continuous
    refine stackSheetGraph_of_atlas pos A (fun x hx => hx.1.1) cont ?_ B
    intro x hx hx10
    have hf := height w q z hq hq1 hs data k hk x hx.1.1 θ hx.2.2
    have hW : ‖(collarLift θ x,u k x)‖ ≤ 10*ρ := by
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_le hx10 (hf.trans (by linarith))
    have h1 := vert_err θ b p 0 (collarLift θ x,u k x) (hbκ'.trans_lt s1) (hpκ'.trans_lt s1)
      (by simpa using hε) (hW.trans_lt s2)
    have h2 := (mark pos (by linarith) hbκ' hpκ' θ.toReal).2
    change |(cutVerticalChart (4/5) ((θ.toReal,(b,p)),0)).2| ≤ _ at h2
    rw [stackVerticalChart_graph,sub_zero] at h1
    change |_ - _ - (u k x - 0)| ≤ _ at h1
    rw [sub_zero] at h1
    change |u k x| ≤ 1/4*ρ at hf
    rw [abs_le] at h1 h2 hf ⊢
    constructor <;> linarith [h1.1,h1.2]
  have k1 : i ∈ Finset.Icc 1 (M+2) := Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩
  have k2 : i+1 ∈ Finset.Icc 1 (M+2) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨g₁,h₁,G₁,T₁,e₁⟩ := sheet i k1 (Or.inr rfl)
  obtain ⟨g₂,h₂,G₂,T₂,e₂⟩ := sheet (i+1) k2 (Or.inl rfl)
  refine ⟨g₁,g₂,h₁,h₂,G₁,G₂,fun y hy => ?_⟩
  let x₁ := g₁ y
  let x₂ := g₂ y
  obtain ⟨t₁,l₁⟩ := T₁ y hy
  obtain ⟨t₂,l₂⟩ := T₂ y hy
  have f₁ := height w q z hq hq1 hs data i k1 x₁ t₁.1.1 θ t₁.2.2
  have f₂ := height w q z hq hq1 hs data (i+1) k2 x₂ t₂.1.1 θ t₂.2.2
  change |u i x₁| ≤ 1/4*ρ at f₁
  change |u (i+1) x₂| ≤ 1/4*ρ at f₂
  obtain ⟨o1,o2⟩ := order θ b p (collarLift θ x₁,u i x₁) (collarLift θ x₂,u (i+1) x₂)
    (hbκ'.trans_lt s3) (hpκ'.trans_lt s3)
    (by rw [Prod.norm_def,Real.norm_eq_abs]; exact max_lt (l₁.trans_lt s4) (by linarith))
    (by rw [Prod.norm_def,Real.norm_eq_abs]; exact max_lt (l₂.trans_lt s4) (by linarith))
    (by rw [stackCollarChart_graph,stackCollarChart_graph,G₁.horizontal y hy,G₂.horizontal y hy])
  rw [stackVerticalChart_graph,stackVerticalChart_graph,← e₁ y,← e₂ y] at o2
  change ‖collarLift θ x₂ - collarLift θ x₁‖ ≤ 1/16*|u (i+1) x₂ - u i x₁| at o1
  change |h₂ y - h₁ y - (u (i+1) x₂ - u i x₁)| ≤ 1/16*|u (i+1) x₂ - u i x₁| at o2
  -- the base point of the lower sheet also lies in the domain of the upper one
  let J₁ : stackMarks (M+2) (stackingHeightSourceCount N) i := ⟨⟨⟨i,hi.2⟩,hi.1,Or.inr rfl⟩,j⟩
  let J₂ : stackMarks (M+2) (stackingHeightSourceCount N) (i+1) := ⟨⟨⟨i,hi.2⟩,hi.1,Or.inl rfl⟩,j⟩
  have m₁ : x₁ ∈ stackBase a (M+2) ρ (i+1) :=
    stack_near_mark_base sep hρd J₂ (t₁.1.1 J₁) (G₁.base y hy).2
  have lp := lip w q z hq hq1 hs data (i+1) k2 x₁ ⟨m₁,t₁.1.2⟩ x₂ t₂.1
  change |u (i+1) x₂ - u (i+1) x₁| ≤ _ at lp
  have ld := collarLift_difference θ x₁ x₂ (l₁.trans_lt (by linarith)) (l₂.trans_lt (by linarith))
  have big : 4 * stackSize N M * stackPoleBound (min (d/6) 1) < q^M * (|Real.log τ|/10) := by
    have := (div_lt_iff₀ (by positivity : 0 < q^M)).mp (logb hL)
    linarith
  have po := stack_physical_order hq hq1 ht hd hz (logb hC10) sep data big i (i+1) hi.1 (by omega)
    (Nat.lt_succ_self i) x₁ (stackBase_retained a ht ht1 (logb h12) t₁.1.1)
    (stackBase_retained a ht ht1 (logb h12) m₁)
  change u i x₁ < u (i+1) x₁ at po
  have D : 0 < u (i+1) x₂ - u i x₁ := by
    by_contra! hD
    rw [abs_of_nonpos hD] at o1
    linarith [(abs_le.mp lp).1]
  rw [abs_of_pos D] at o2
  linarith [(abs_le.mp o2).1]

/-- The points of a sheet graph at radius `4ρ` are retained by the vertical cuts. -/
theorem stackSheetGraph.cut_mem {ell k : ℕ} {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {o s : (i : ℕ) → Fin (n i) → ℝ} {ρ : ℝ} {f : stackCylinder → ℝ} {J : stackMarks ell n k}
    {g : Plane → stackCylinder} {h : Plane → ℝ} (hρ : 0 < ρ)
    (G : stackSheetGraph (a J.1.val.val J.2) (o J.1.val.val J.2) (s J.1.val.val J.2) ρ f
      (stackBase a ell ρ k) g h)
    (sep : ∀ l, l ≠ J → 31*ρ ≤ centreDistance (stackCentre a l) (stackCentre a J))
    {y : Plane} (hy : y ∈ halfAnnulus ρ) (hr : (4*ρ)^2 ≤ y.1^2 + y.2^2) :
    g y ∈ stackCut a o s ell ρ k f := by
  refine ⟨(G.base y hy).1,mem_iInter.mpr fun l => ?_⟩
  by_cases hl : l = J
  · subst l
    right
    have e := G.horizontal y hy
    have hne : stackCollarCoord (a J.1.val.val J.2) (o J.1.val.val J.2) (s J.1.val.val J.2)
        (outerSheet (4/5) f (g y)) ≠ 0 := by
      rw [e]
      intro e0
      have := (halfAnnulus_norm hy).1
      rw [e0,norm_zero] at this
      linarith
    refine (stackCutFrame_test _ _ _ ρ _ (stackCut_ne hne)).mpr ?_
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    change (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 0 = y.1 at e1
    change (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 1 = y.2 at e2
    change (4*ρ)^2 ≤ (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 0 ^ 2 +
      (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 1 ^ 2
    rwa [e1,e2]
  left
  let P := fun q : stackCylinder => annulusCylinderPosition (4/5) q
  have h5 := sep l hl
  have h6 := dist_triangle (P (stackCentre a l)) (P (g y)) (P (stackCentre a J))
  rw [dist_comm (P (g y))] at h6
  have h7 : dist (P (stackCentre a J)) (P (g y)) ≤ 15*ρ := (G.base y hy).2
  change 31*ρ ≤ dist (P (stackCentre a l)) (P (stackCentre a J)) at h5
  change 16*ρ ≤ dist (P (stackCentre a l)) (P (g y))
  linarith

end SteklovLean.Realization.Finite.BridgeScale
