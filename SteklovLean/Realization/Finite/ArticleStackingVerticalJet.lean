module

public import SteklovLean.Realization.Finite.ArticleDoublingVerticalBridge
public import SteklovLean.Realization.Finite.ArticleHalfRecenteringGraph
public import SteklovLean.Realization.Finite.ArticleStackingSlope

@[expose] public section

/-! Boundary coordinates and first jets of the linear vertical midpoint. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open scoped ContDiff

abbrev stackBaseChart := OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)

def stackBaseHeight (θ : ℝ) (e : stackBaseChart) (y : ℝ × ℝ) :=
  (articleAnnulusVerticalParam (4/5) θ (e.symm y)).2

def stackGraphArea (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  Real.sqrt (1 + (fderiv ℝ B x (1,0))^2 + (fderiv ℝ B x (0,1))^2)

def stackGraphDenom (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  sphereChartDenom (articleVerticalProductCLM (x,B x))

theorem annulus_inverse_edge {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) (e : stackBaseChart)
    (he : (Real.artanh c,θ) ∈ e.source)
    (hs : ContDiffAt ℝ ∞ e.symm 0)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam c θ (e.symm y) =
      (y,(articleAnnulusVerticalParam c θ (e.symm y)).2)) :
    (∀ᶠ y : ℝ in 𝓝 0, (e.symm (0,y)).1 = Real.artanh c) ∧
    HasDerivAt (fun y : ℝ => (e.symm (0,y)).2) c⁻¹ 0 := by
  let q := fun t : ℝ => (Real.artanh c,t)
  let F := articleAnnulusVerticalParam c θ
  let g := fun t : ℝ => (F (q t)).1.2
  have g0 : g θ = 0 := by
    simp [g,F,q,articleAnnulusVerticalParam,articleAnnulusVerticalCoordinates,
      articleActualAnnulusChart_center hc hc1]
  have gd : HasDerivAt g c θ := (articleAnnulusVerticalParam_angle_derivative hc hc1 θ).fst.snd
  have gs : ContDiffAt ℝ ∞ g θ := by
    have h : ContDiffAt ℝ ∞ (F ∘ q) θ :=
      (articleAnnulusVerticalParam_contDiffAt hc hc1 θ).comp θ (by fun_prop)
    exact h.fst.snd
  have gm := (gs.hasStrictDerivAt' gd (by simp)).map_nhds_eq hc.ne'
  rw [g0] at gm
  have eq : ∀ᶠ t in 𝓝 θ, e.symm (0,g t) = q t := by
    have hq : Continuous q := by unfold q; fun_prop
    filter_upwards [hq.continuousAt (e.open_source.mem_nhds he)] with t ht
    have h := hg (e (q t)) (e.map_source ht)
    rw [e.left_inv ht] at h
    have h₁ : (F (q t)).1 = e (q t) := congrArg Prod.fst h
    have h₂ : (F (q t)).1.1 = 0 := articleActualAnnulusChart_boundary_axis hc hc1 θ 0 t
    rw [show ((0,g t) : ℝ × ℝ) = e (q t) from
      Eq.trans (b := (F (q t)).1) (Prod.ext h₂.symm rfl) h₁,e.left_inv ht]
  constructor
  · rw [← gm,eventually_map]
    exact eq.mono fun t ht => congrArg Prod.fst ht
  let f := fun y : ℝ => (e.symm (0,y)).2
  have df : DifferentiableAt ℝ f 0 :=
    ((hs.differentiableAt (by simp)).comp (0:ℝ)
      (show DifferentiableAt ℝ (fun y : ℝ => ((0,y) : ℝ × ℝ)) 0 by fun_prop)).snd
  have dh : HasDerivAt f (deriv f 0) (g θ) := by rw [g0]; exact df.hasDerivAt
  have idd : HasDerivAt (f ∘ g) 1 θ :=
    (hasDerivAt_id' θ).congr_of_eventuallyEq (eq.mono fun t ht => congrArg Prod.snd ht)
  have mul := (dh.comp θ gd).unique idd
  exact df.hasDerivAt.congr_deriv (eq_inv_of_mul_eq_one_left mul)

theorem stack_inverse_edge (θ : ℝ) (e : stackBaseChart)
    (he : (Real.artanh (4/5),θ) ∈ e.source)
    (hs : ContDiffAt ℝ ∞ e.symm 0)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) =
      (y,stackBaseHeight θ e y)) :
    (∀ᶠ y : ℝ in 𝓝 0, (e.symm (0,y)).1 = Real.artanh (4/5)) ∧
    HasDerivAt (fun y : ℝ => (e.symm (0,y)).2) (4/5)⁻¹ 0 := by
  exact annulus_inverse_edge (by norm_num : (0:ℝ)<4/5) (by norm_num) θ e he hs hg

theorem stack_vertical_factors (B : ℝ × ℝ → ℝ) (hs : ContDiffAt ℝ ∞ B 0)
    (hv : B 0 = 0) (hj : fderiv ℝ B 0 = 0) :
    stackGraphDenom B (0,0) * stackGraphArea B (0,0) = 1 ∧
    HasDerivAt (fun y : ℝ => stackGraphDenom B (0,y) * stackGraphArea B (0,y)) 0 0 := by
  let γ := fun y : ℝ => ((0,y) : ℝ × ℝ)
  have hγ : ContDiffAt ℝ ∞ γ 0 := by unfold γ; fun_prop
  have hB : DifferentiableAt ℝ (B ∘ γ) 0 :=
    (hs.differentiableAt (by simp)).comp 0 (hγ.differentiableAt (by simp))
  have hd (v : ℝ × ℝ) : DifferentiableAt ℝ (fun t => fderiv ℝ B (γ t) v) 0 := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ B) 0 := hs.fderiv_right (by simp)
    exact ((h.differentiableAt (by norm_num)).comp (0:ℝ)
      (hγ.differentiableAt (by simp))).clm_apply (differentiableAt_const v)
  have square (g : ℝ → ℝ) (hg : DifferentiableAt ℝ g 0) (hz : g 0 = 0) :
      HasDerivAt (fun y => g y ^ 2) 0 0 := by
    exact (hg.hasDerivAt.pow 2).congr_deriv (by simp [hz])
  have hsq (v) := square _ (hd v) (by change fderiv ℝ B 0 v = 0; rw [hj]; rfl)
  have ha := (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hsq (1,0))).add (hsq (0,1))).sqrt
    (by change (1:ℝ) + (fderiv ℝ B 0 (1,0))^2 + (fderiv ℝ B 0 (0,1))^2 ≠ 0; simp [hj])
  have area : HasDerivAt (fun y : ℝ => stackGraphArea B (0,y)) 0 0 := by
    exact ha.congr_deriv (by simp)
  have denom : HasDerivAt (fun y : ℝ => stackGraphDenom B (0,y)) 0 0 := by
    have hb := square _ hB hv
    have hy := square id differentiableAt_id rfl
    have eq : (fun y : ℝ => stackGraphDenom B (0,y)) =
        fun y => 1 + (y^2 + (B (γ y))^2)/4 := by
      funext y
      simp [stackGraphDenom,sphereChartDenom,sphereChart_norm_sq_coords,articleVerticalProductCLM,γ]
    rw [eq]
    exact ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hy.add hb).div_const 4)).congr_deriv (by norm_num)
  constructor
  · change stackGraphDenom B 0 * stackGraphArea B 0 = 1
    unfold stackGraphDenom stackGraphArea
    rw [hv,hj,show ((0,0) : (ℝ × ℝ) × ℝ) = 0 from rfl,map_zero]
    norm_num [sphereChartDenom]
  exact (denom.mul area).congr_deriv (by simp)

/-- The maximum only extends the domain outside the physical half-cylinder. -/
def stackChartPoint (e : stackBaseChart) (x : ℝ × ℝ) : stackCylinder :=
  (⟨max (Real.artanh (4/5)) (e.symm x).1,mem_Ici.mpr (le_max_left _ _)⟩,((e.symm x).2 : AddCircle (2 * Real.pi)))

def stackVerticalMiddle (θ : ℝ) (e : stackBaseChart) (u : ℕ → stackCylinder → ℝ) (i : ℕ) :=
  articleLinearVerticalMidpointModel (stackGraphDenom (stackBaseHeight θ e))
    (stackGraphArea (stackBaseHeight θ e)) (u i ∘ stackChartPoint e)
    (u (i+1) ∘ stackChartPoint e)

theorem stack_vertical_jet {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (u : ℕ → stackCylinder → ℝ) (i : ℕ) (j : Fin (N i))
    (ht : HasDerivAt (fun t : ℝ => stackMiddleTrace a u i j (t/(4/5))) (stackMiddleSlope a u i j) 0) :
    let θ := (a i j).toReal
    ∃ e : stackBaseChart, (Real.artanh (4/5),θ) ∈ e.source ∧ (0 : ℝ × ℝ) ∈ e.target ∧
      e.symm 0 = (Real.artanh (4/5),θ) ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      (∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) = (y,stackBaseHeight θ e y)) ∧
      (∀ᶠ y : ℝ in 𝓝 0, (e.symm (0,y)).1 = Real.artanh (4/5)) ∧
      ContDiffAt ℝ ∞ (stackBaseHeight θ e) 0 ∧
      stackBaseHeight θ e 0 = 0 ∧ fderiv ℝ (stackBaseHeight θ e) 0 = 0 ∧
      stackVerticalMiddle θ e u i 0 = stackMiddle a u i j ∧
      HasDerivAt (fun y : ℝ => stackVerticalMiddle θ e u i (0,y)) (stackMiddleSlope a u i j) 0 := by
  intro θ
  obtain ⟨e,he,hm,h0,hs,hB,hv,hj,hg⟩ :=
    articleActualAnnulus_verticalGraph_height_zero_jet (θ := θ) (by norm_num : (0:ℝ)<4/5) (by norm_num)
  obtain ⟨edge,de⟩ := stack_inverse_edge θ e he hs hg
  obtain ⟨fac,df⟩ := stack_vertical_factors (stackBaseHeight θ e) hB hv hj
  refine ⟨e,he,hm,h0,hs,hg,edge,hB,hv,hj,?_,?_⟩
  · have pt : stackChartPoint e 0 = boundaryCylinderPoint (4/5) (a i j) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · change max _ (e.symm 0).1 = Real.artanh (4/5)
        rw [h0]; exact max_self _
      · change ((e.symm 0).2 : Real.Angle) = a i j
        rw [h0]; exact Real.Angle.coe_toReal _
    unfold stackVerticalMiddle articleLinearVerticalMidpointModel
    change stackGraphDenom _ (0,0) * stackGraphArea _ (0,0) * _ = _
    rw [fac,one_mul,Function.comp_apply,Function.comp_apply,pt,add_comm]
    rfl
  let g := fun y : ℝ => ((e.symm (0,y)).2 - θ) * (4/5)
  have g0 : g 0 = 0 := by
    change ((e.symm 0).2 - θ) * (4/5) = 0
    rw [h0]; simp
  have dg : HasDerivAt g 1 0 := ((de.sub_const θ).mul_const (4/5)).congr_deriv (by norm_num)
  have ht' : HasDerivAt (fun t : ℝ => stackMiddleTrace a u i j (t/(4/5)))
      (stackMiddleSlope a u i j) (g 0) := g0.symm ▸ ht
  have hd := df.mul (ht'.comp 0 dg)
  apply (hd.congr_deriv (show _ = stackMiddleSlope a u i j by
    rw [fac]
    ring)).congr_of_eventuallyEq
  filter_upwards [edge] with y hy
  have angle : a i j + ((g y / (4/5) : ℝ) : Real.Angle) = ((e.symm (0,y)).2 : Real.Angle) := by
    unfold g θ
    rw [mul_div_cancel_right₀ _ (by norm_num : (4:ℝ)/5 ≠ 0),Real.Angle.coe_sub,Real.Angle.coe_toReal]
    abel
  have pt : stackChartPoint e (0,y) = boundaryCylinderPoint (4/5) (a i j + ((g y / (4/5) : ℝ) : Real.Angle)) :=
    Prod.ext (Subtype.ext (by change max _ (e.symm (0,y)).1 = _; rw [hy,max_self]; rfl)) angle.symm
  simp only [stackVerticalMiddle,articleLinearVerticalMidpointModel,Function.comp_apply,stackMiddleTrace,pt]
  rw [add_comm]
  rfl


end SteklovLean.Realization.Finite.BridgeScale
