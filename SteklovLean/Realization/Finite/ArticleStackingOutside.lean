module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import SteklovLean.Realization.Finite.ArticleStackingCollarAtlas
public import SteklovLean.Realization.Finite.ArticleStackingSphereSlice
public import SteklovLean.Realization.Finite.ArticleWideOpen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Open half bands on the cut sheets of the stacking, on the outer side of every
attaching arc, and the relative interior of a cut sheet. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

private abbrev Plane := ℝ × ℝ

section
variable {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle) (o s : (i : ℕ) → Fin (n i) → ℝ)

/-- Chart coordinates of a sheet point at one of its marks. -/
def markCoord {ell k : ℕ} (f : stackCylinder → ℝ) (j : stackMarks ell n k) (x : stackCylinder) :
    Plane :=
  stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
    (outerSheet (4/5) f x)

/-- Local geometry of one cut sheet at its marks. -/
structure stackCutLocal (ell k : ℕ) (ρ : ℝ) (f : stackCylinder → ℝ) : Prop where
  cont : ContinuousOn (outerSheet (4/5) f) (stackBase a ell ρ k)
  sep : ∀ j l : stackMarks ell n k, l ≠ j →
    33*ρ ≤ centreDistance (stackCentre a l) (stackCentre a j)
  ext : ∀ x ∈ stackBase a ell ρ k, 1 ≤ ‖outerSheet (4/5) f x‖ ∧
    (‖outerSheet (4/5) f x‖ = 1 ↔ (x.1 : ℝ) = Real.artanh (4/5))
  band : ∀ x ∈ stackBase a ell ρ k, ∀ j : stackMarks ell n k,
    centreDistance (stackCentre a j) x ≤ 16*ρ →
    stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
      (outerSheet (4/5) f x) + sphereChartXAxis ≠ 0 ∧
    (centreDistance (stackCentre a j) x ≤ 2*ρ →
      ¬ stackCutTest a o s ρ j (outerSheet (4/5) f x)) ∧
    (159/10*ρ ≤ centreDistance (stackCentre a j) x →
      stackCutTest a o s ρ j (outerSheet (4/5) f x))
  lip : ∀ j : stackMarks ell n k, ∀ x ∈ stackBase a ell ρ k, ∀ y ∈ stackBase a ell ρ k,
    centreDistance (stackCentre a j) x ≤ 16*ρ → centreDistance (stackCentre a j) y ≤ 16*ρ →
    collarMetric x y ≤ 4*‖markCoord a o s f j y - markCoord a o s f j x‖
  cover : ∀ j : stackMarks ell n k, ∀ y ∈ wideHalfAnnulus ρ, ∃ x ∈ stackBase a ell ρ k,
    centreDistance (stackCentre a j) x ≤ 15*ρ ∧ markCoord a o s f j x = y

variable {a o s} {ell k : ℕ} {ρ : ℝ} {f : stackCylinder → ℝ}

theorem stackCutLocal.inj (h : stackCutLocal a o s ell k ρ f) (j : stackMarks ell n k)
    {x y : stackCylinder} (hx : x ∈ stackBase a ell ρ k) (hy : y ∈ stackBase a ell ρ k)
    (nx : centreDistance (stackCentre a j) x ≤ 16*ρ) (ny : centreDistance (stackCentre a j) y ≤ 16*ρ)
    (e : markCoord a o s f j x = markCoord a o s f j y) : x = y := by
  have h1 := h.lip j x hx y hy nx ny
  rw [e,sub_self,norm_zero,mul_zero] at h1
  exact (dist_le_zero.mp ((collar_dist x y).trans h1)).symm

/-- The cut condition at a mark reads off the chart radius. -/
theorem stackCutLocal.test (h : stackCutLocal a o s ell k ρ f) (j : stackMarks ell n k)
    {x : stackCylinder} (hx : x ∈ stackBase a ell ρ k)
    (nx : centreDistance (stackCentre a j) x ≤ 16*ρ) :
    stackCutTest a o s ρ j (outerSheet (4/5) f x) ↔
      (4*ρ)^2 ≤ (markCoord a o s f j x).1^2 + (markCoord a o s f j x).2^2 :=
  halfCutTest_iff (h.band x hx j nx).1

theorem stackCutLocal.coord (h : stackCutLocal a o s ell k ρ f) (j : stackMarks ell n k)
    {x : stackCylinder} (hx : x ∈ stackBase a ell ρ k)
    (nx : centreDistance (stackCentre a j) x ≤ 16*ρ) :
    0 ≤ (markCoord a o s f j x).1 ∧
      ((markCoord a o s f j x).1 = 0 ↔ (x.1 : ℝ) = Real.artanh (4/5)) := by
  obtain ⟨e1,e2⟩ := h.ext x hx
  have ne := norm_pos_iff.mpr (h.band x hx j nx).1
  have e : (markCoord a o s f j x).1 = (2/‖stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2)
      (s j.1.val.val j.2) (outerSheet (4/5) f x) + sphereChartXAxis‖^2) *
      (‖outerSheet (4/5) f x‖^2-1) := by
    change (sphereChartInverse (stackCutFrame _ _ _ (outerSheet (4/5) f x))).ofLp 0 = _
    rw [sphereChartInverse_axis_coord,stackCutFrame_norm]
  have hp : 0 < 2/‖stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2)
      (s j.1.val.val j.2) (outerSheet (4/5) f x) + sphereChartXAxis‖^2 := by positivity
  rw [e]
  refine ⟨mul_nonneg hp.le (by nlinarith),?_⟩
  rw [mul_eq_zero,or_iff_right hp.ne',← e2]
  constructor
  · intro h0
    have h1 : (‖outerSheet (4/5) f x‖-1)*(‖outerSheet (4/5) f x‖+1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2|h2
    · linarith
    · linarith
  · intro h0
    rw [h0]
    norm_num

/-- Points of the cut sheet at a mark, by chart radius. -/
theorem stackCutLocal.mem (h : stackCutLocal a o s ell k ρ f) (hρ : 0 < ρ)
    (j : stackMarks ell n k) {x : stackCylinder} (hx : x ∈ stackBase a ell ρ k)
    (nx : centreDistance (stackCentre a j) x ≤ 16*ρ)
    (hr : (4*ρ)^2 ≤ (markCoord a o s f j x).1^2 + (markCoord a o s f j x).2^2) :
    x ∈ stackCut a o s ell ρ k f := by
  refine ⟨hx,mem_iInter.mpr fun l => ?_⟩
  by_cases hl : l = j
  · subst l
    exact Or.inr ((h.test j hx nx).mpr hr)
  left
  let P := fun q : stackCylinder => annulusCylinderPosition (4/5) q
  have h5 : 33*ρ ≤ dist (P (stackCentre a l)) (P (stackCentre a j)) := h.sep j l hl
  have h6 := dist_triangle (P (stackCentre a l)) (P x) (P (stackCentre a j))
  rw [dist_comm (P x)] at h6
  change dist (P (stackCentre a j)) (P x) ≤ 16*ρ at nx
  change 16*ρ ≤ dist (P (stackCentre a l)) (P x)
  linarith

theorem stackCutLocal.far (h : stackCutLocal a o s ell k ρ f) (hρ : 0 < ρ) {x : stackCylinder}
    (hx : x ∈ stackCut a o s ell ρ k f) (j : stackMarks ell n k) :
    2*ρ < centreDistance (stackCentre a j) x := by
  by_contra! h2
  rcases mem_iInter.mp hx.2 j with e|e
  · change 16*ρ ≤ centreDistance (stackCentre a j) x at e
    linarith
  · exact (h.band x hx.1 j (by linarith)).2.1 h2 e

theorem centre_continuous (j : stackMarks ell n k) :
    Continuous (fun x => centreDistance (stackCentre a j) x) :=
  centreDistance_continuous (by norm_num : (0:ℝ)<4/5) (by norm_num) (stackCentre a j)

/-- Away from all marks by `2ρ` the base region is a neighbourhood. -/
theorem stackBase_nhds (hρ : 0 < ρ) {x : stackCylinder}
    (hx : ∀ j : stackMarks ell n k, 2*ρ < centreDistance (stackCentre a j) x) :
    stackBase a ell ρ k ∈ 𝓝 x := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ j : stackMarks ell n k, 2*ρ < centreDistance (stackCentre a j) y :=
    eventually_all.mpr fun j => (centre_continuous j).continuousAt.eventually
      (lt_mem_nhds (hx j))
  filter_upwards [h1] with y hy j
  linarith [hy j]

theorem markCoord_continuousAt (h : stackCutLocal a o s ell k ρ f) (j : stackMarks ell n k)
    {x : stackCylinder} (hx : x ∈ stackBase a ell ρ k)
    (nx : centreDistance (stackCentre a j) x ≤ 16*ρ) :
    ContinuousWithinAt (markCoord a o s f j) (stackBase a ell ρ k) x := by
  have ne := (h.band x hx j nx).1
  have h1 : Continuous (stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2)
      (s j.1.val.val j.2)) := by
    unfold stackCutFrame
    fun_prop
  have h2 := h1.continuousAt.comp_continuousWithinAt (h.cont x hx)
  have hi := (sphereChartInverse_contDiffAt_of_not_southPole _ ne).continuousAt
  have h3 := hi.comp_continuousWithinAt
    (f := fun y => stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2)
      (s j.1.val.val j.2) (outerSheet (4/5) f y)) h2
  exact horizontalCoord.continuous.continuousAt.comp_continuousWithinAt
    (f := fun y => sphereChartInverse (stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2)
      (s j.1.val.val j.2) (outerSheet (4/5) f y))) h3

/-- A retained point that is not at radius `4ρ` of any mark is interior in the
half cylinder. -/
theorem stackCutLocal.interior (h : stackCutLocal a o s ell k ρ f) (hρ : 0 < ρ)
    {x : stackCylinder} (hx : x ∈ stackCut a o s ell ρ k f)
    (hn : ∀ j : stackMarks ell n k, centreDistance (stackCentre a j) x ≤ 16*ρ →
      (markCoord a o s f j x).1^2 + (markCoord a o s f j x).2^2 ≠ (4*ρ)^2) :
    x ∈ interior (stackCut a o s ell ρ k f) := by
  have hB := stackBase_nhds hρ (h.far hρ hx)
  rw [mem_interior_iff_mem_nhds]
  have key (j : stackMarks ell n k) : ∀ᶠ y in 𝓝 x, y ∈ stackBase a ell ρ k →
      16*ρ ≤ centreDistance (stackCentre a j) y ∨
        stackCutTest a o s ρ j (outerSheet (4/5) f y) := by
    rcases lt_or_ge (159/10*ρ) (centreDistance (stackCentre a j) x) with hd|hd
    · filter_upwards [(centre_continuous j).continuousAt.eventually (lt_mem_nhds hd)] with y hy hyB
      rcases le_total (16*ρ) (centreDistance (stackCentre a j) y) with e|e
      · exact Or.inl e
      · exact Or.inr ((h.band y hyB j e).2.2 hy.le)
    have hd' : centreDistance (stackCentre a j) x < 16*ρ := by linarith
    have ht : stackCutTest a o s ρ j (outerSheet (4/5) f x) := by
      rcases mem_iInter.mp hx.2 j with e|e
      · change 16*ρ ≤ centreDistance (stackCentre a j) x at e
        linarith
      · exact e
    have hr := lt_of_le_of_ne ((h.test j hx.1 hd'.le).mp ht) (hn j hd'.le).symm
    have hc := (markCoord_continuousAt h j hx.1 hd'.le).continuousAt hB
    have hc2 : ContinuousAt (fun y => (markCoord a o s f j y).1^2 + (markCoord a o s f j y).2^2) x :=
      (hc.fst.pow 2).add (hc.snd.pow 2)
    filter_upwards [(centre_continuous j).continuousAt.eventually (gt_mem_nhds hd'),
      hc2.eventually (lt_mem_nhds hr)] with y h1 h2 hyB
    exact Or.inr ((h.test j hyB h1.le).mpr h2.le)
  filter_upwards [hB,eventually_all.mpr key] with y hy hk
  exact ⟨hy,mem_iInter.mpr fun j => hk j hy⟩

/-- The half band on the outer side of the attaching arc at a mark. -/
theorem stackCutLocal.outside (h : stackCutLocal a o s ell k ρ f) (hρ : 0 < ρ)
    (j : stackMarks ell n k) :
    ∃ g : outsideBand ρ → ↥(stackCut a o s ell ρ k f), IsOpenEmbedding g ∧
      (∀ y, markCoord a o s f j (g y).val = y.val) ∧
      (∀ y, centreDistance (stackCentre a j) (g y).val ≤ 15*ρ) ∧
      ∀ y, (y.val.1 = 0 ↔ ((g y).val.1 : ℝ) = Real.artanh (4/5)) := by
  choose! g hB hd he using h.cover j
  have hw (y : outsideBand ρ) := outsideBand_wide y.property
  have nr (y : outsideBand ρ) : centreDistance (stackCentre a j) (g y.val) ≤ 16*ρ := by
    linarith [hd y.val (hw y)]
  have sq (y : Plane) (hy : 4*ρ ≤ physicalRadiusFlatDisplacement y) :
      (4*ρ)^2 ≤ y.1^2 + y.2^2 := by
    rw [← physicalRadiusFlatDisplacement_sq]
    exact pow_le_pow_left₀ (by positivity) hy 2
  let G : outsideBand ρ → ↥(stackCut a o s ell ρ k f) := fun y =>
    ⟨g y.val,h.mem hρ j (hB _ (hw y)) (nr y) (by
      rw [he _ (hw y)]
      exact sq _ y.property.2.1)⟩
  have hG (y) : markCoord a o s f j (G y).val = y.val := he _ (hw y)
  refine ⟨G,?_,hG,fun y => hd _ (hw y),fun y => ?_⟩
  swap
  · have := (h.coord j (hB _ (hw y)) (nr y)).2
    rwa [he _ (hw y)] at this
  have cG : Continuous G := by
    apply Continuous.subtype_mk
    apply LipschitzWith.continuous (K := 4)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have := h.lip j _ (hB _ (hw y)) _ (hB _ (hw x)) (nr y) (nr x)
    rw [he _ (hw x),he _ (hw y)] at this
    rw [Subtype.dist_eq,dist_eq_norm]
    exact (collar_dist _ _).trans this
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨cG,fun x y e => Subtype.ext (by rw [← hG x,← hG y,e]),?_⟩
  intro S hS
  obtain ⟨T,hT,hST⟩ := isOpen_induced_iff.mp hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  have hc : ContinuousAt (fun x : ↥(stackCut a o s ell ρ k f) => markCoord a o s f j x.val) (G y) :=
    ((markCoord_continuousAt h j (G y).property.1 (nr y)).mono fun x hx => hx.1).comp
      (f := fun x : ↥(stackCut a o s ell ρ k f) => x.val)
      continuous_subtype_val.continuousAt.continuousWithinAt (fun x _ => x.property)
      |>.continuousAt univ_mem
  have hT' : markCoord a o s f j (G y).val ∈ T := by
    rw [hG]
    exact (show y ∈ Subtype.val ⁻¹' T by rwa [hST])
  have hr : physicalRadiusFlatDisplacement (markCoord a o s f j (G y).val) < 9*ρ/2 := by
    rw [hG]
    exact y.property.2.2
  have hd1 : centreDistance (stackCentre a j) (G y).val < 16*ρ := by
    have := hd _ (hw y)
    change centreDistance (stackCentre a j) (g y.val) < _
    linarith
  filter_upwards [((centre_continuous j).comp continuous_subtype_val).continuousAt.eventually
      (gt_mem_nhds hd1),hc (hT.mem_nhds hT'),
    (physicalRadiusFlatDisplacement_continuous.continuousAt.comp hc).eventually (gt_mem_nhds hr)]
    with x hx hxT hxR
  change centreDistance (stackCentre a j) x.val < 16*ρ at hx
  have test : stackCutTest a o s ρ j (outerSheet (4/5) f x.val) := by
    rcases mem_iInter.mp x.property.2 j with e|e
    · change 16*ρ ≤ centreDistance (stackCentre a j) x.val at e
      linarith
    · exact e
  have lo : 4*ρ ≤ physicalRadiusFlatDisplacement (markCoord a o s f j x.val) := by
    apply (sq_le_sq₀ (by positivity) (physicalRadiusFlatDisplacement_nonneg _)).mp
    rw [physicalRadiusFlatDisplacement_sq]
    exact (h.test j x.property.1 hx.le).mp test
  let z : outsideBand ρ := ⟨_,(h.coord j x.property.1 hx.le).1,lo,hxR⟩
  refine ⟨z,by rw [← hST]; exact hxT,Subtype.ext ?_⟩
  exact h.inj j (hB _ (hw z)) x.property.1 (nr z) hx.le (hG z)

end

/-- The physical cut sheets have the local geometry at all their marks. -/
theorem stack_physical_local (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N M), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (M+2), stackCutLocal a o p (M+2) k ρ (u k) ∧
        IsClosedEmbedding (fun x : ↥(stackCut a o p (M+2) ρ k (u k)) =>
          outerSheet (4/5) (u k) x.val) := by
  obtain ⟨δ,κ₁,hδ,hκ₁,band⟩ := stack_cut_band
  obtain ⟨κ₃,r,hκ₃,hr,atlas⟩ := stack_collar_atlas N M hd
  let κ := min κ₁ κ₃
  have hκ : 0 < κ := by unfold κ; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [atlas,stack_shell_regular N M,stackFactor_small N M hκ,
    stack_middle_slope N M hd hκ,stack_physical_embeddings N M,stack_physical_exterior N M,
    self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (by positivity : 0 < d/3),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 12 C + 1)),
    hrt.eventually_lt_const hδ,hrt.eventually_lt_const (by positivity : 0 < d/200),
    hrt.eventually_lt_const (by positivity : 0 < min r (1/2)/400)]
    with τ atl reg small slope emb ext ht ht1 hτd hlog hρδ hρd hρr
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ k hk
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < δ at hρδ
  change ρ < d/200 at hρd
  change ρ < min r (1/2)/400 at hρr
  have hl : max 12 C + 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hl12 : 12 < |Real.log τ| := by linarith [le_max_left 12 C]
  have hzs : ‖z.2.2‖ < |Real.log τ| := by linarith [le_max_right 12 C]
  have κρ {x : ℝ} (hx : κ ≤ x) : κ*ρ ≤ x*ρ := mul_le_mul_of_nonneg_right hx pos.le
  have k1 := κρ (min_le_left κ₁ κ₃)
  have k3 := κρ (min_le_right κ₁ κ₃)
  let B := stackBase a (M+2) ρ k
  have hb (j : stackMarks (M+2) (stackingHeightSourceCount N) k) :
      |o j.1.val.val j.2| ≤ κ*ρ ∧ |p j.1.val.val j.2| ≤ κ*ρ :=
    ⟨(stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data _
      ⟨j.1.property.1,j.1.val.isLt⟩ j.2).1.trans small,
     (slope w q z hq hq1 hzs sep data _ ⟨j.1.property.1,j.1.val.isLt⟩ j.2).2⟩
  have bemb : IsClosedEmbedding (B.domRestrict (outerSheet (4/5) (u k))) := by
    have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
      (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    have keep : B ⊆ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
      intro x hx
      have sub := stackBase_retained a ht ht1 hl12 hx
      exact ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
    exact ((emb w q z hq hq1 hzs data).1 k hk B keep (stackBase_closed a ρ)).1
  have cont : ContinuousOn (outerSheet (4/5) (u k)) B :=
    continuousOn_iff_continuous_domRestrict.mpr bemb.continuous
  have patch (j : stackMarks (M+2) (stackingHeightSourceCount N) k) (x) (hx : x ∈ B)
      (hn : centreDistance (stackCentre a j) x ≤ 16*ρ) :
      x ∈ stackCollarPatch a (M+2) ρ k r (a j.1.val.val j.2) := by
    have h1 := collarLift_le_distance stack_neck (a j.1.val.val j.2) x
    change _ ≤ 24*centreDistance (stackCentre a j) x at h1
    have h2 : ‖collarLift (a j.1.val.val j.2) x‖ < min r (1/2) := by linarith
    refine ⟨⟨hx,?_⟩,(lt_min_iff.mp h2).1,hn⟩
    have h3 := (norm_fst_le (collarLift (a j.1.val.val j.2) x)).trans_lt (lt_min_iff.mp h2).2
    change |(x.1 : ℝ) - Real.artanh (4/5)| < 1/2 at h3
    linarith [(abs_lt.mp h3).2]
  constructor
  swap
  · have hc := stackCut_closed a o p ρ (u k) cont
    have h1 : IsClosedEmbedding (Set.inclusion (show stackCut a o p (M+2) ρ k (u k) ⊆ B from
        fun _ hx => hx.1)) :=
      IsClosedEmbedding.inclusion _ (hc.preimage continuous_subtype_val)
    exact bemb.comp h1
  refine ⟨cont,?_,fun x hx => ext w q z hq hq1 hzs data k hk x hx,?_,?_,?_⟩
  · intro j l hlj
    have := stack_marks_separated sep l j hlj
    change 4/15*d ≤ centreDistance (stackCentre a l) (stackCentre a j) at this
    linarith
  · intro x hx j hn
    exact band pos hρδ.le ((hb j).1.trans k1) ((hb j).2.trans k1) (a j.1.val.val j.2) x _
      (reg w q z hq hq1 hzs data k hk x hx _ hn).1 hn
  · intro j x hx y hy hnx hny
    exact ((atl w q z hq hq1 hzs sep data k hk j _ _ ((hb j).1.trans k3)
      ((hb j).2.trans k3)).1 x (patch j x hx hnx) y (patch j y hy hny)).1
  · intro j y hy
    obtain ⟨x,hx,h1,_,h2,_⟩ := (atl w q z hq hq1 hzs sep data k hk j _ _ ((hb j).1.trans k3)
      ((hb j).2.trans k3)).2 y hy
    exact ⟨x,hx.1.1,h1,h2⟩

end SteklovLean.Realization.Finite.BridgeScale
