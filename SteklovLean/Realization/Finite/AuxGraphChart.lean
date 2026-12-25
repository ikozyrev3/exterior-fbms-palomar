module

public import SteklovLean.Realization.Finite.AnnulusGraphExp
public import SteklovLean.Realization.Finite.ExactGraphChartDisplacement
public import SteklovLean.Realization.Finite.SphereChartGraphCoordinates

@[expose] public section

/-!
# Auxiliary normal graphs in the vertical charts

At a full centre the vertical chart is a rigid motion, at a half centre it is the sphere chart
followed by a rotation. The point of the auxiliary normal exponential graph over a base graph is
read in this chart. Its error against the first variation is quadratic in the scaled norms,
uniformly over all positions of the centre.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AuxGraph
open ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "E" => ExteriorAmbient
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The position of a centre, a linear isometry and its inverse. -/
abbrev Frame := E × (E →L[ℝ] E) × (E →L[ℝ] E)

/-- The frame is orthogonal and the centre lies in the exterior; a half centre is on the sphere,
at the image of the marked point of the sphere chart. -/
structure Centre (half : Bool) (c : Frame) : Prop where
  left : ∀ Y, c.2.2 (c.2.1 Y) = Y
  right : ∀ X, c.2.1 (c.2.2 X) = X
  norm : ∀ Y, ‖c.2.1 Y‖ = ‖Y‖
  outside : 1 ≤ ‖c.1‖
  edge : half = true → c.1 = c.2.1 sphereChartXAxis

/-- The vertical chart at a centre. -/
def chart (half : Bool) (c : Frame) (Y : E) : E :=
  if half then c.2.1 (sphereChart Y) else c.1+c.2.1 Y

/-- The inverse of the chart. -/
def unchart (half : Bool) (c : Frame) (X : E) : E :=
  if half then sphereChartInverse (c.2.2 X) else c.2.2 (X-c.1)

/-- The denominator of the conformal factor. -/
def den (half : Bool) (Y : E) : ℝ := if half then sphereChartDenom Y else 1

/-- The point with given horizontal and vertical coordinates. -/
def emb (x : Plane) (z : ℝ) : E := sphereChartHorizontalInclusion x+z • sphereChartVertical

/-- The Euclidean unit normal of a graph with slope `g` through the chart point `Y`. -/
def normal (half : Bool) (c : Frame) (Y : E) (g : Plane) : E :=
  fderiv ℝ (chart half c) Y
    ((den half Y/Real.sqrt (1+‖g‖^2)) • (-(sphereChartHorizontalInclusion g)+sphereChartVertical))

/-- The Euclidean normal scalar of a vertical scalar `v`. -/
def scalar (half : Bool) (Y : E) (g : Plane) (v : ℝ) : ℝ := v/(den half Y*Real.sqrt (1+‖g‖^2))

/-- The point of the auxiliary normal exponential graph over the graph point `(x,b)`. -/
def auxPoint (half : Bool) (c : Frame) (x : Plane) (b : ℝ) (g : Plane) (v : ℝ) : E :=
  endpoint ((chart half c (emb x b),normal half c (emb x b) g),scalar half (emb x b) g v)

/-- The horizontal and vertical coordinates of that point. -/
def coords (half : Bool) (c : Frame) (x : Plane) (b : ℝ) (g : Plane) (v : ℝ) : Plane × ℝ :=
  sphereChartGraphCoordinates (unchart half c (auxPoint half c x b g v))

theorem coords_emb (x : Plane) (z : ℝ) : sphereChartGraphCoordinates (emb x z) = (x,z) := by
  unfold emb
  rw [map_add,map_smul,sphereChartGraphCoordinates_horizontal,sphereChartGraphCoordinates_vertical]
  simp

theorem emb_coords (Y : E) :
    emb (sphereChartGraphCoordinates Y).1 (sphereChartGraphCoordinates Y).2 = Y := by
  ext i; fin_cases i <;>
    simp [emb,sphereChartGraphCoordinates,sphereChartHorizontalProjection,
      sphereChartVerticalProjection,sphereChartHorizontalInclusion,sphereChartVertical]

theorem emb_contDiff : ContDiff ℝ ∞ fun q : Plane × ℝ => emb q.1 q.2 := by
  unfold emb
  exact (sphereChartHorizontalInclusion.contDiff.comp contDiff_fst).add
    (contDiff_snd.smul contDiff_const)

theorem emb_zero : emb 0 0 = 0 := by simp [emb]

theorem den_contDiff (half : Bool) : ContDiff ℝ ∞ (den half) := by
  cases half
  · exact contDiff_const
  · exact sphereChartDenom_contDiff.of_le (by simp)

theorem den_zero (half : Bool) : den half 0 = 1 := by
  cases half <;> simp [den,sphereChartDenom]

/-- The derivative of the chart. -/
def dchart (half : Bool) (c : Frame) (Y : E) : E →L[ℝ] E :=
  if half then c.2.1 ∘L fderiv ℝ sphereChart Y else c.2.1

theorem sphere_smooth {Y : E} (h : 0 < sphereChartDenom Y) : ContDiffAt ℝ ∞ sphereChart Y :=
  (sphereChart_contDiffAt_of_denom_ne Y h.ne').of_le (by simp)

theorem chart_hasFDerivAt (half : Bool) (c : Frame) {Y : E} (h : 0 < den half Y) :
    HasFDerivAt (chart half c) (dchart half c Y) Y := by
  cases half
  · exact c.2.1.hasFDerivAt.const_add c.1
  · have h₁ := ((sphere_smooth (by simpa [den] using h)).differentiableAt (by simp)).hasFDerivAt
    exact c.2.1.hasFDerivAt.comp Y h₁

theorem unchart_chart {half : Bool} {c : Frame} (hc : Centre half c) {Y : E}
    (h : 0 < den half Y) : unchart half c (chart half c Y) = Y := by
  cases half
  · simp [unchart,chart,hc.left]
  · simp only [unchart,chart,ite_true,hc.left]
    exact sphereChartInverse_leftInverse_of_denom_pos Y (by simpa [den] using h)

/-- The point is not the pole of the inverse chart. -/
def Regular (half : Bool) (c : Frame) (X : E) : Prop :=
  half = true → c.2.2 X+sphereChartXAxis ≠ 0

theorem chart_unchart {half : Bool} {c : Frame} (hc : Centre half c) {X : E}
    (h : Regular half c X) : chart half c (unchart half c X) = X := by
  cases half
  · simp [unchart,chart,hc.right]
  · simp only [unchart,chart,ite_true]
    rw [sphereChart_rightInverse _ (h rfl),hc.right]

theorem regular_chart {half : Bool} {c : Frame} (hc : Centre half c) {Y : E}
    (h : ‖Y‖ < 1) : Regular half c (chart half c Y) := by
  rintro rfl e
  simp only [chart,ite_true,hc.left] at e
  have := sphereChart_addXAxis_norm_sq_eq_four_div Y h
  rw [e,norm_zero] at this
  have := div_pos (by norm_num : (0:ℝ) < 4) (sphereChartDenom_pos_of_norm_lt_one Y h)
  linarith

/-- All variables: horizontal point, height, slope, frame; the last one is the vertical scalar. -/
abbrev Var := ((Plane × ℝ) × Plane × Frame) × ℝ

def phase (half : Bool) (z : Var) : (E × E) × ℝ :=
  ((chart half z.1.2.2 (emb z.1.1.1 z.1.1.2),normal half z.1.2.2 (emb z.1.1.1 z.1.1.2) z.1.2.1),
    scalar half (emb z.1.1.1 z.1.1.2) z.1.2.1 z.2)

def read (half : Bool) (z : Var) : Plane × ℝ :=
  coords half z.1.2.2 z.1.1.1 z.1.1.2 z.1.2.1 z.2

theorem phase_smooth (half : Bool) {z : Var} (h : 0 < den half (emb z.1.1.1 z.1.1.2)) :
    ContDiffAt ℝ ∞ (phase half) z := by
  let Y : Var → E := fun z => emb z.1.1.1 z.1.1.2
  have hY : ContDiff ℝ ∞ Y := emb_contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hA : ContDiff ℝ ∞ fun z : Var => z.1.2.2.2.1 := by fun_prop
  have hp : ContDiff ℝ ∞ fun z : Var => z.1.2.2.1 := by fun_prop
  have hg : ContDiff ℝ ∞ fun z : Var => z.1.2.1 := by fun_prop
  have hW : ContDiff ℝ ∞ fun z : Var => Real.sqrt (1+‖z.1.2.1‖^2) :=
    (contDiff_const.add (hg.norm_sq ℝ)).sqrt fun z => by positivity
  have W0 (z : Var) : Real.sqrt (1+‖z.1.2.1‖^2) ≠ 0 := by positivity
  have hd : ContDiffAt ℝ ∞ (fun z : Var => den half (Y z)) z :=
    ((den_contDiff half).comp hY).contDiffAt
  have pos : ∀ᶠ w in 𝓝 z, 0 < den half (Y w) :=
    hd.continuousAt.eventually (lt_mem_nhds h)
  have hv : ContDiffAt ℝ ∞ (fun z : Var => (den half (Y z)/Real.sqrt (1+‖z.1.2.1‖^2)) •
      (-(sphereChartHorizontalInclusion z.1.2.1)+sphereChartVertical)) z :=
    (hd.div hW.contDiffAt (W0 z)).smul
      (((sphereChartHorizontalInclusion.contDiff.comp hg).neg.add contDiff_const).contDiffAt)
  have hc : ContDiffAt ℝ ∞ (fun z : Var => chart half z.1.2.2 (Y z)) z := by
    cases half
    · simpa [chart] using (hp.add (hA.clm_apply hY)).contDiffAt
    · simpa [chart] using hA.contDiffAt.clm_apply
        ((sphere_smooth (by simpa [den] using h)).comp z hY.contDiffAt)
  have hD : ContDiffAt ℝ ∞ (fun z : Var => dchart half z.1.2.2 (Y z)) z := by
    cases half
    · simpa [dchart] using hA.contDiffAt
    · simpa [dchart] using hA.contDiffAt.clm_comp
        (((sphere_smooth (by simpa [den] using h)).fderiv_right (m := ∞) (by simp)).comp z
          hY.contDiffAt)
  have hn : ContDiffAt ℝ ∞ (fun z : Var => normal half z.1.2.2 (Y z) z.1.2.1) z := by
    refine (hD.clm_apply hv).congr_of_eventuallyEq ?_
    filter_upwards [pos] with w hw
    simp only [normal,(chart_hasFDerivAt half w.1.2.2 hw).fderiv]
  have hs : ContDiffAt ℝ ∞ (fun z : Var => scalar half (Y z) z.1.2.1 z.2) z :=
    contDiffAt_snd.div (hd.mul hW.contDiffAt) (mul_ne_zero h.ne' (W0 z))
  exact (hc.prodMk hn).prodMk hs

/-- A normal vector has unit length. -/
theorem normal_norm {half : Bool} {c : Frame} (hc : Centre half c) {Y : E}
    (h : 0 < den half Y) (g : Plane) : ‖normal half c Y g‖ = 1 := by
  have hW : 0 < Real.sqrt (1+‖g‖^2) := by positivity
  have hv : ‖-(sphereChartHorizontalInclusion g)+sphereChartVertical‖ = Real.sqrt (1+‖g‖^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_add_sq_real,norm_neg,LinearIsometry.norm_map,
      sphereChartVertical_norm,inner_neg_left,sphereChartHorizontalInclusion_orthogonal]
    congr 1; ring
  unfold normal
  rw [(chart_hasFDerivAt half c h).fderiv]
  cases half
  · simp only [dchart,Bool.false_eq_true,ite_false,hc.norm]
    rw [norm_smul,hv,Real.norm_of_nonneg (by simp [den])]
    simp [den,hW.ne']
  · simp only [dchart,ite_true,ContinuousLinearMap.comp_apply,hc.norm]
    exact sphereChartGraphNormal_norm Y sphereChartHorizontalInclusion sphereChartVertical g
      (by simpa [den] using h) sphereChartVertical_norm sphereChartHorizontalInclusion_orthogonal

/-- The first variation of the coordinates. -/
theorem variation {half : Bool} {c : Frame} (hc : Centre half c) {Y : E} (hY : ‖Y‖ < 1)
    (h : 0 < den half Y) (g : Plane) (v : ℝ) :
    ∃ D : E →L[ℝ] E, HasFDerivAt (unchart half c) D (chart half c Y) ∧
      sphereChartGraphCoordinates (scalar half Y g v • D (normal half c Y g)) =
        articleGraphChangeFirstVariation g v := by
  have hW : 0 < Real.sqrt (1+‖g‖^2) := by positivity
  have hW2 : Real.sqrt (1+‖g‖^2)*Real.sqrt (1+‖g‖^2) = 1+‖g‖^2 :=
    Real.mul_self_sqrt (by positivity)
  cases half
  · refine ⟨c.2.2,?_,?_⟩
    · have := c.2.2.hasFDerivAt.comp (chart false c Y) ((hasFDerivAt_id (chart false c Y)).sub_const c.1)
      exact this
    · unfold normal
      rw [(chart_hasFDerivAt false c h).fderiv]
      simp only [dchart,Bool.false_eq_true,ite_false,hc.left]
      rw [smul_smul,map_smul,map_add,map_neg,sphereChartGraphCoordinates_horizontal,
        sphereChartGraphCoordinates_vertical]
      have : scalar false Y g v*(den false Y/Real.sqrt (1+‖g‖^2)) = v/(1+‖g‖^2) := by
        simp only [scalar,den,Bool.false_eq_true,ite_false,one_mul]
        rw [div_mul_div_comm,mul_one,hW2]
      rw [this]
      simp [articleGraphChangeFirstVariation]
  · have hp : 0 < sphereChartDenom Y := by simpa [den] using h
    have reg := regular_chart hc hY rfl
    have hi := ((sphereChartInverse_contDiffAt_of_not_southPole _ reg).differentiableAt
      (by simp)).hasFDerivAt
    refine ⟨fderiv ℝ sphereChartInverse (sphereChart Y) ∘L c.2.2,?_,?_⟩
    · have := hi.comp (chart true c Y) c.2.2.hasFDerivAt
      have e : c.2.2 (chart true c Y) = sphereChart Y := by simp [chart,hc.left]
      rw [e] at this
      exact this
    · unfold normal
      rw [(chart_hasFDerivAt true c h).fderiv]
      simp only [dchart,ite_true,ContinuousLinearMap.comp_apply,hc.left]
      have := sphereChartInverse_graphNormal_firstVariation Y g v hp
      unfold sphereChartGraphNormal at this
      simp only [scalar,den,ite_true]
      rw [this]
      exact sphereChartGraphCoordinates_firstVariation g v

/-- The base point: the centre with zero height, slope and scalar. -/
def base (c : Frame) : (Plane × ℝ) × Plane × Frame := ((0,0),0,c)

/-- Everything needed at one value of the variables. -/
structure Good (half : Bool) (z : Var) : Prop where
  smooth : ContDiffAt ℝ ∞ (read half) z
  den : 0 < den half (emb z.1.1.1 z.1.1.2)
  small : ‖emb z.1.1.1 z.1.1.2‖ < 1
  germ : (∀ y, ExpEndpoint (phase half z).1.1 (phase half z).1.2 (phase half z).2 y ↔
    endpoint (phase half z) = y)
  regular : Regular half z.1.2.2 (endpoint (phase half z))
  start : Centre half z.1.2.2 → HasDerivAt (fun t => endpoint ((phase half z).1,t))
    (phase half z).1.2 0 ∧ endpoint ((phase half z).1,0) = (phase half z).1.1

theorem good_near {half : Bool} {c : Frame} (hc : Centre half c) (h5 : ‖c.1‖ ≤ 5) :
    ∀ᶠ z in 𝓝 ((base c,0) : Var), Good half z := by
  obtain ⟨η,hη,V,hV,hK,β,hβ,h0,hg,he⟩ := compact_flow
  let z₀ : Var := (base c,0)
  have d₀ : den half (emb z₀.1.1.1 z₀.1.1.2) = 1 := by
    change den half (emb 0 0) = 1; rw [emb_zero,den_zero]
  have p₀ : (phase half z₀).1.1 = c.1 := by
    change chart half c (emb 0 0) = c.1
    rw [emb_zero]
    cases half
    · simp [chart]
    · simp [chart,hc.edge rfl]
  have n₀ : ‖(phase half z₀).1.2‖ = 1 := normal_norm hc (by rw [d₀]; norm_num) 0
  have t₀ : (phase half z₀).2 = 0 := by simp [phase,scalar,z₀]
  have mem : phase half z₀ ∈ V ×ˢ ball (0:ℝ) (η/2) := by
    refine ⟨hK ⟨⟨by simpa [p₀] using h5,?_⟩,by simp [n₀]⟩,by
      rw [t₀]; exact mem_ball_self (by positivity)⟩
    simp only [mem_compl_iff,mem_ball,dist_zero_right,p₀,not_lt]
    linarith [hc.outside]
  have cp := (phase_smooth half (z := z₀) (by rw [d₀]; norm_num)).continuousAt
  have ev₁ : ∀ᶠ z in 𝓝 z₀, phase half z ∈ V ×ˢ ball (0:ℝ) (η/2) :=
    cp.eventually ((hV.prod isOpen_ball).mem_nhds mem)
  have cY : Continuous fun z : Var => emb z.1.1.1 z.1.1.2 :=
    emb_contDiff.continuous.comp (continuous_fst.comp continuous_fst)
  have ev₂ : ∀ᶠ z in 𝓝 z₀, 0 < den half (emb z.1.1.1 z.1.1.2) :=
    ((den_contDiff half).continuous.comp cY).continuousAt.eventually
      (lt_mem_nhds (by change 0 < den half (emb z₀.1.1.1 z₀.1.1.2); rw [d₀]; norm_num))
  have ev₃ : ∀ᶠ z in 𝓝 z₀, ‖emb z.1.1.1 z.1.1.2‖ < 1 :=
    cY.norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖emb 0 0‖ < 1; rw [emb_zero,norm_zero]; norm_num))
  have endsm (w) (hw : w ∈ V ×ˢ ball (0:ℝ) (η/2)) : ContDiffAt ℝ ∞ endpoint w := by
    have hh : endpoint =ᶠ[𝓝 w] fun z => (β z).1 := by
      filter_upwards [(hV.prod isOpen_ball).mem_nhds hw] with z hz
      exact (he _ hz.1 z.2 (by simpa [mem_ball] using hz.2)).1
    exact (hβ.contDiffAt ((hV.prod isOpen_ball).mem_nhds
      ⟨hw.1,ball_subset_ball (by linarith) hw.2⟩)).fst.congr_of_eventuallyEq hh
  have st (q) (hq : q ∈ V) : HasDerivAt (fun t => endpoint (q,t)) q.2 0 ∧ endpoint (q,0) = q.1 := by
    have hh : (fun t => endpoint (q,t)) =ᶠ[𝓝 0] fun t => (β (q,t)).1 := by
      filter_upwards [ball_mem_nhds (0:ℝ) (by positivity : 0 < η/2)] with t ht
      exact (he q hq t (by simpa [mem_ball] using ht)).1
    have hd : HasDerivAt (fun t => (β (q,t)).1) q.2 0 := by
      simpa [articleSectionTwoAuxiliaryAmbientGeodesicSpray] using
        (hg _ hq).hasFDerivAt.fst.hasDerivAt
    exact ⟨hd.congr_of_eventuallyEq hh,hh.eq_of_nhds.trans (congrArg Prod.fst (h0 q hq))⟩
  have ev₄ : ∀ᶠ z in 𝓝 z₀, Regular half z.1.2.2 (endpoint (phase half z)) := by
    cases half
    · exact Eventually.of_forall fun z h => by simp at h
    · have c₁ : ContinuousAt (fun z : Var => z.1.2.2.2.2 (endpoint (phase true z))+sphereChartXAxis)
          z₀ := by
        have a₁ : ContinuousAt (fun z : Var => z.1.2.2.2.2) z₀ := by fun_prop
        exact (a₁.clm_apply ((endsm _ mem).continuousAt.comp cp)).add continuousAt_const
      have e₁ : endpoint (phase true z₀) = c.1 := by
        have := (st _ mem.1).2
        rw [← t₀,p₀] at this; exact this
      have : z₀.1.2.2.2.2 (endpoint (phase true z₀))+sphereChartXAxis ≠ 0 := by
        rw [e₁,hc.edge rfl]
        change c.2.2 (c.2.1 sphereChartXAxis)+sphereChartXAxis ≠ 0
        rw [hc.left,← two_smul ℝ]
        exact smul_ne_zero (by norm_num) (by simp [sphereChartXAxis])
      exact (c₁.eventually_ne this).mono fun z hz _ => hz
  filter_upwards [ev₁,ev₂,ev₃,ev₄] with z h₁ h₂ h₃ h₄
  refine ⟨?_,h₂,h₃,(he _ h₁.1 _ (by simpa [mem_ball] using h₁.2)).2,h₄,fun _ => st _ h₁.1⟩
  have s₁ := (endsm _ h₁).comp z (phase_smooth half h₂)
  have hu : ContDiffAt ℝ ∞ (fun z : Var => unchart half z.1.2.2 (endpoint (phase half z))) z := by
    have a₁ : ContDiffAt ℝ ∞ (fun z : Var => z.1.2.2.2.2) z := by fun_prop
    have a₂ : ContDiffAt ℝ ∞ (fun z : Var => z.1.2.2.1) z := by fun_prop
    cases half
    · simpa [unchart] using a₁.clm_apply (s₁.sub a₂)
    · have := ((sphereChartInverse_contDiffAt_of_not_southPole _ (h₄ rfl)).of_le
        (m := ∞) (by simp)).comp z (a₁.clm_apply s₁)
      simpa [unchart,Function.comp_def] using this
  exact sphereChartGraphCoordinates.contDiff.contDiffAt.comp z hu

set_option synthInstance.maxHeartbeats 200000 in
/-- At a good value the coordinates start at the graph point with the first variation. -/
theorem Good.expansion {half : Bool} {q : (Plane × ℝ) × Plane × Frame} (h : Good half (q,0))
    (hc : Centre half q.2.2) (v : ℝ) :
    read half (q,0) = q.1 ∧
      fderiv ℝ (read half) (q,0) (0,v) = articleGraphChangeFirstVariation q.2.1 v := by
  set Y := emb q.1.1 q.1.2 with hY
  have e₀ (g) : scalar half Y g 0 = 0 := by simp [scalar]
  obtain ⟨s₁,s₂⟩ := h.start hc
  change HasDerivAt (fun t => endpoint ((chart half q.2.2 Y,normal half q.2.2 Y q.2.1),t))
    (normal half q.2.2 Y q.2.1) 0 at s₁
  change endpoint ((chart half q.2.2 Y,normal half q.2.2 Y q.2.1),0) = chart half q.2.2 Y at s₂
  constructor
  · change sphereChartGraphCoordinates (unchart half q.2.2 (endpoint
      ((chart half q.2.2 Y,normal half q.2.2 Y q.2.1),scalar half Y q.2.1 0))) = _
    rw [e₀,s₂,unchart_chart hc h.den]
    exact coords_emb _ _
  obtain ⟨D,hD,hv⟩ := variation hc h.small h.den q.2.1 1
  have l₁ : HasDerivAt (fun t => scalar half Y q.2.1 t) (scalar half Y q.2.1 1) 0 := by
    simpa [scalar] using (hasDerivAt_id (0:ℝ)).div_const (AuxGraph.den half Y*Real.sqrt (1+‖q.2.1‖^2))
  have l₂ : HasDerivAt (fun t => endpoint ((chart half q.2.2 Y,normal half q.2.2 Y q.2.1),
      scalar half Y q.2.1 t)) (scalar half Y q.2.1 1 • normal half q.2.2 Y q.2.1) 0 :=
    s₁.scomp_of_eq 0 l₁ (e₀ _).symm
  have l₃ := (hD.comp_hasDerivAt_of_eq 0 l₂ (by dsimp only; rw [e₀,s₂]))
  have l₄ := sphereChartGraphCoordinates.hasFDerivAt.comp_hasDerivAt (0:ℝ) l₃
  rw [map_smul D,hv] at l₄
  have r₁ := (h.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) q).prodMk (hasDerivAt_id (0:ℝ)))
  have eq := r₁.unique l₄
  have : ((0,v) : ((Plane × ℝ) × Plane × Frame) × ℝ) = v • (0,1) :=
    Prod.ext (smul_zero (A := (Plane × ℝ) × Plane × Frame) v).symm (mul_one v).symm
  rw [this,map_smul,eq]
  simp [articleGraphChangeFirstVariation,smul_smul,div_eq_mul_inv]

theorem frames_compact (half : Bool) : IsCompact {c : Frame | Centre half c ∧ ‖c.1‖ ≤ 5} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : {c : Frame | Centre half c ∧ ‖c.1‖ ≤ 5} =
        (⋂ Y, {c : Frame | c.2.2 (c.2.1 Y) = Y}) ∩ (⋂ X, {c : Frame | c.2.1 (c.2.2 X) = X}) ∩
        (⋂ Y, {c : Frame | ‖c.2.1 Y‖ = ‖Y‖}) ∩ {c | 1 ≤ ‖c.1‖} ∩ {c | ‖c.1‖ ≤ 5} ∩
        {c | half = true → c.1 = c.2.1 sphereChartXAxis} := by
      ext c
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
      exact ⟨fun h => ⟨⟨⟨⟨⟨h.1.left,h.1.right⟩,h.1.norm⟩,h.1.outside⟩,h.2⟩,h.1.edge⟩,
        fun h => ⟨⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.2⟩,h.1.2⟩⟩
    rw [e]
    refine ((((IsClosed.inter (isClosed_iInter fun Y => isClosed_eq (by fun_prop) (by fun_prop))
      (isClosed_iInter fun X => isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_iInter fun Y => isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter ?_
    cases half
    · simp
    · simpa using isClosed_eq (f := fun c : Frame => c.1)
        (g := fun c : Frame => c.2.1 sphereChartXAxis) (by fun_prop) (by fun_prop)
  · refine (isBounded_iff_forall_norm_le).mpr ⟨5,fun c hc => ?_⟩
    have h₁ : ‖c.2.1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Y => by
      rw [hc.1.norm,one_mul]
    have h₂ : ‖c.2.2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Y => by
      rw [← hc.1.norm,hc.1.right,one_mul]
    exact max_le hc.2 (max_le (by linarith) (by linarith))

/-- **Second-order expansion of the auxiliary graph in the vertical chart**, uniformly over all
centres at bounded distance. -/
theorem chart_quadratic (half : Bool) (k : ℕ) {a M : ℝ} (ha : 0 < a) (ha1 : a < 1) (hM : 0 ≤ M) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : Frame), Centre half c → ‖c.1‖ ≤ 5 →
      ∀ {S : Set Plane} {r ε : ℝ} (x g : Plane → Plane) (b v : Plane → ℝ),
      Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 → (∀ s ∈ S, ∀ t ∈ S, dist s t ≤ 2*r) →
      MemScaledHolder S (k+1) a r (fun s => ((((x s,b s),g s,c),v s) : Var)) →
      scaledHolderNorm S (k+1) a r (fun s => ((((x s,b s),g s,c),v s) : Var)) ≤ M →
      (∀ s ∈ S, ‖x s‖ < δ ∧ |b s| < δ ∧ ‖g s‖ < δ ∧ |v s| < δ) →
      MemScaledHolder S (k+1) a r v → scaledHolderNorm S (k+1) a r v ≤ ε →
      (∀ s ∈ S, Good half (((x s,b s),g s,c),v s)) ∧
      MemScaledHolder S (k+1) a r (fun s => coords half c (x s) (b s) (g s) (v s)-(x s,b s)-
        articleGraphChangeFirstVariation (g s) (v s)) ∧
      scaledHolderNorm S (k+1) a r (fun s => coords half c (x s) (b s) (g s) (v s)-(x s,b s)-
        articleGraphChangeFirstVariation (g s) (v s)) ≤ C*ε^2 := by
  have loc (c : Frame) (hc : c ∈ {c : Frame | Centre half c ∧ ‖c.1‖ ≤ 5}) :
      ∃ R τ C : ℝ, 0 < R ∧ 0 < τ ∧ 0 ≤ C ∧
        (∀ q ∈ ball (base c) R, ∀ t ∈ ball (0:ℝ) τ, Good half (q,t)) ∧
        ∀ {S : Set Plane} {r ε : ℝ} (p : Plane → Var) (u : Plane → ℝ),
        Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 →
        MemScaledHolder S (k+1) a r p → scaledHolderNorm S (k+1) a r p ≤ M →
        MapsTo p S (ball (base c) R ×ˢ ball 0 τ) → (∀ x ∈ S, (p x).2 = u x) →
        MemScaledHolder S (k+1) a r u → scaledHolderNorm S (k+1) a r u ≤ ε →
        (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
        MemScaledHolder S (k+1) a r (fun x => read half ((p x).1,u x)-read half ((p x).1,0)-
            (fderiv ℝ (read half) ((p x).1,0)) (0,u x)) ∧
        scaledHolderNorm S (k+1) a r (fun x => read half ((p x).1,u x)-read half ((p x).1,0)-
            (fderiv ℝ (read half) ((p x).1,0)) (0,u x)) ≤ C*ε^2 := by
    have ev := good_near hc.1 hc.2
    rw [nhds_prod_eq,((nhds_basis_ball).prod nhds_basis_ball).eventually_iff] at ev
    obtain ⟨⟨ρ,η⟩,⟨hρ,hη⟩,hg⟩ := ev
    have hf : ContDiffOn ℝ ∞ (read half) (ball (base c) ρ ×ˢ ball 0 η) :=
      fun z hz => (hg hz).smooth.contDiffWithinAt
    obtain ⟨R,C,hR,hC,hcl,h⟩ := flow_variableTime_scaled_local isOpen_ball hη hf (base c)
      (mem_ball_self hρ) k ha ha1 hM
    exact ⟨R,η/4,C,hR,by positivity,hC,fun q hq t ht => hg
      ⟨hcl (subset_closure hq),ball_subset_ball (by linarith) ht⟩,h⟩
  choose! R τ C hR hτ hC hG hE using loc
  obtain ⟨t,hcov⟩ := (frames_compact half).elim_nhds_subcover' (fun c hc => ball c (R c/2))
    (fun c hc => ball_mem_nhds c (by linarith [hR c hc]))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1,0,one_pos,le_rfl,fun c hc h5 => ?_⟩
    have := hcov ⟨hc,h5⟩
    simp at this
  let δ := t.inf' hne fun c => min (R c/2) (τ c)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun c _ =>
    lt_min (by linarith [hR c c.2]) (hτ c c.2)
  refine ⟨δ,∑ c ∈ t, C c,hδ,Finset.sum_nonneg fun c _ => hC c c.2,?_⟩
  intro c hc h5 S r ε x g b v hS hSo hr hr1 hd hm hn hs hv hvn
  have hcov' := hcov (show c ∈ {c : Frame | Centre half c ∧ ‖c.1‖ ≤ 5} from ⟨hc,h5⟩)
  simp only [mem_iUnion] at hcov'
  obtain ⟨c₀,hc₀,hcc⟩ := hcov'
  have dl : δ ≤ min (R c₀/2) (τ c₀) := Finset.inf'_le _ hc₀
  have maps (s) (hs' : s ∈ S) : (((x s,b s),g s,c) : (Plane × ℝ) × Plane × Frame) ∈
      ball (base c₀) (R c₀) ∧ ∀ w : ℝ, |w| < δ → w ∈ ball (0:ℝ) (τ c₀) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hs s hs'
    have l := dl.trans (min_le_left _ _)
    have R0 := hR c₀ c₀.2
    refine ⟨?_,fun w hw => by
      simpa [mem_ball] using hw.trans_le (dl.trans (min_le_right _ _))⟩
    have h₄ : dist c c₀ < R c₀/2 := hcc
    rw [mem_ball,base,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
    simp only [dist_zero_right,Real.norm_eq_abs]
    exact max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
  obtain ⟨m,n⟩ := hE c₀ c₀.2 (fun s => (((x s,b s),g s,c),v s)) v hS hSo hr hr1 hm hn
    (fun s hs' => ⟨(maps s hs').1,(maps s hs').2 _ (hs s hs').2.2.2⟩) (fun _ _ => rfl) hv hvn hd
  have good0 (s) (hs' : s ∈ S) := hG c₀ c₀.2 _ (maps s hs').1 0 (mem_ball_self (hτ c₀ c₀.2))
  have e : EqOn (fun s => read half (((x s,b s),g s,c),v s)-read half (((x s,b s),g s,c),0)-
      (fderiv ℝ (read half) (((x s,b s),g s,c),0)) (0,v s))
      (fun s => coords half c (x s) (b s) (g s) (v s)-(x s,b s)-
        articleGraphChangeFirstVariation (g s) (v s)) S := by
    intro s hs'
    obtain ⟨e₁,e₂⟩ := (good0 s hs').expansion hc (v s)
    dsimp only at e₁ e₂ ⊢
    rw [e₁,e₂]; rfl
  refine ⟨fun s hs' => hG c₀ c₀.2 _ (maps s hs').1 _ ((maps s hs').2 _ (hs s hs').2.2.2),
    m.congr e,?_⟩
  have := congrArg ENNReal.toReal (eScaledHolderNorm_congr S (k+1) a r e)
  refine (le_of_eq this.symm).trans (n.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)))
  exact Finset.single_le_sum (f := fun c : {c : Frame | Centre half c ∧ ‖c.1‖ ≤ 5} => C c) (fun c _ => hC c.1 c.2) hc₀

/-- Beyond distance five the auxiliary metric is flat along the graph, and the first variation is
exact. -/
theorem far_exact {c : Frame} (hc : Centre false c) (h5 : 5 ≤ ‖c.1‖) {x g : Plane} {b v : ℝ}
    (hY : ‖emb x b‖ ≤ 1) (hv : |v| ≤ 1/2) :
    (∀ y, ExpEndpoint (chart false c (emb x b)) (normal false c (emb x b) g)
        (scalar false (emb x b) g v) y ↔ auxPoint false c x b g v = y) ∧
      coords false c x b g v-(x,b)-articleGraphChangeFirstVariation g v = 0 := by
  have hd : 0 < den false (emb x b) := by simp [den]
  have hp : 4 ≤ ‖chart false c (emb x b)‖ := by
    have := norm_sub_norm_le c.1 (-(c.2.1 (emb x b)))
    rw [norm_neg,hc.norm,sub_neg_eq_add] at this
    simp only [chart,Bool.false_eq_true,ite_false]
    linarith
  have hs : |scalar false (emb x b) g v| ≤ 1/2 := by
    have : 1 ≤ Real.sqrt (1+‖g‖^2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖g‖])
    simp only [scalar,den,Bool.false_eq_true,ite_false,one_mul]
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg v) this).trans hv
  have he {q : E} := flat_exp (q := q) hp (normal_norm hc hd g) hs
  have hx : ∃ q, ExpEndpoint (chart false c (emb x b)) (normal false c (emb x b) g)
    (scalar false (emb x b) g v) q := ⟨_,he.mpr rfl⟩
  have e₁ : auxPoint false c x b g v = chart false c (emb x b)+
      scalar false (emb x b) g v • normal false c (emb x b) g := by
    rw [auxPoint,endpoint,dite_eq_left hx]
    exact (he.mp hx.choose_spec).symm
  refine ⟨fun y => by rw [he,e₁],?_⟩
  obtain ⟨D,hD,hv⟩ := variation (half := false) (c := ((c.1,c.2) : Frame)) hc (Y := 0)
    (by simp) (by simp [den]) g v
  have e₂ : D = c.2.2 := by
    refine hD.unique ?_
    have := c.2.2.hasFDerivAt.comp (chart false c 0) ((hasFDerivAt_id (chart false c 0)).sub_const c.1)
    exact this
  have e₃ : normal false c (emb x b) g = normal false c 0 g := by
    unfold normal
    rw [(chart_hasFDerivAt false c hd).fderiv,(chart_hasFDerivAt false c (by simp [den])).fderiv]
    simp [dchart,den]
  have e₄ : scalar false (emb x b) g v = scalar false 0 g v := by simp [scalar,den]
  rw [coords,e₁,e₃,e₄]
  have : unchart false c (chart false c (emb x b)+scalar false 0 g v • normal false c 0 g) =
      emb x b+scalar false 0 g v • D (normal false c 0 g) := by
    rw [e₂]
    simp only [unchart,chart,Bool.false_eq_true,ite_false]
    rw [add_assoc,add_sub_cancel_left,map_add,hc.left,map_smul]
  rw [this,map_add,coords_emb]
  erw [hv]
  simp

end SteklovLean.Realization.Finite.AuxGraph
