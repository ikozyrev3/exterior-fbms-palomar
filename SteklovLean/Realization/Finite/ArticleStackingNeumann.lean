module

public import SteklovLean.Realization.Finite.ArticleAnnulusUniformBridgeInput
public import SteklovLean.Realization.Finite.ArticleHalfRecenteringEdgeNeumann
public import SteklovLean.Realization.Finite.ArticleStackingPhysicalSide

@[expose] public section

/-! Neumann condition along a boundary arc of the stacking midpoint. -/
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

theorem stack_area_neumann {B : ℝ × ℝ → ℝ} {y : ℝ}
    (hB : ContDiffAt ℝ 2 B (0,y))
    (he : ∀ᶠ z in 𝓝 y, fderiv ℝ B (0,z) (1,0) = 0) :
    HasDerivAt (fun x : ℝ => stackGraphArea B (x,y)) 0 0 := by
  let D := fderiv ℝ B
  let A := fderiv ℝ D (0,y)
  have d : HasFDerivAt D A (0,y) :=
    (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have eval (v : ℝ × ℝ) : HasFDerivAt (fun q => D q v) (A.flip v) (0,y) := by
    simpa using d.clm_apply (hasFDerivAt_const v (0,y))
  have line : HasDerivAt (fun z : ℝ => ((0,z) : ℝ × ℝ)) (0,1) y :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have dx (v) : HasDerivAt (fun x : ℝ => D (x,y) v) (A (1,0) v) 0 :=
    (eval v).comp_hasDerivAt (f := fun x : ℝ => (x,y)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have mixed : A (1,0) (0,1) = 0 := by
    have h : HasDerivAt (fun z : ℝ => D (0,z) (1,0)) 0 y :=
      (hasDerivAt_const y 0).congr_of_eventuallyEq he
    exact ((hB.isSymmSndFDerivAt (by norm_num)) (1,0) (0,1)).trans
      (((eval (1,0)).comp_hasDerivAt y line).unique h)
  have sx : HasDerivAt (fun x : ℝ => (D (x,y) (1,0))^2) 0 0 :=
    ((dx (1,0)).pow 2).congr_deriv (by simp [D,he.self_of_nhds])
  have sy : HasDerivAt (fun x : ℝ => (D (x,y) (0,1))^2) 0 0 :=
    ((dx (0,1)).pow 2).congr_deriv (by simp [mixed])
  have ha := (((hasDerivAt_const (0:ℝ) (1:ℝ)).add sx).add sy).sqrt
    (by change (1:ℝ) + (D (0,y) (1,0))^2 + (D (0,y) (0,1))^2 ≠ 0; positivity)
  exact ha.congr_deriv (by simp)

theorem stack_away_arc {ell i : ℕ} {N : ℕ → ℕ}
    {a : (i : ℕ) → Fin (N i) → Real.Angle} {ε : ℝ} (he : 0 < ε) (θ : Real.Angle)
    (ha : stackAway ell N a ε i (boundaryCylinderPoint (4/5) θ)) :
    ∀ᶠ φ : ℝ in 𝓝 θ.toReal, stackAway ell N a (ε/2) i (boundaryCylinderPoint (4/5) φ) := by
  by_cases hi : 0 < i ∧ i < ell
  · have line : Continuous (fun φ : ℝ => boundaryCylinderPoint (4/5) φ) := by
      unfold boundaryCylinderPoint
      fun_prop
    have h (j : Fin (N i)) : ∀ᶠ φ : ℝ in 𝓝 θ.toReal, ε/2 <
        cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a i j)) (boundaryCylinderPoint (4/5) φ) := by
      apply ((cylinderPoleChordSeparation_continuous _).comp line).continuousAt.eventually_const_lt
      rw [Function.comp_apply,show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal θ]
      exact (half_lt_self he).trans_le (ha hi j)
    filter_upwards [eventually_all.mpr h] with φ hφ _ j using (hφ j).le
  exact Eventually.of_forall fun _ h => (hi h).elim

theorem annulus_edge_neumann {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {θ : ℝ} {e : stackBaseChart}
    (he : (Real.artanh c,θ) ∈ e.source) (ht : (0 : ℝ × ℝ) ∈ e.target)
    (h0 : e.symm 0 = (Real.artanh c,θ)) (hs : ContDiffAt ℝ ∞ e.symm 0)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam c θ (e.symm y) =
      (y,(articleAnnulusVerticalParam c θ (e.symm y)).2)) (hB : ContDiffAt ℝ ∞ (fun y => (articleAnnulusVerticalParam c θ (e.symm y)).2) 0) :
    ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt (fun x : ℝ => (articleAnnulusVerticalParam c θ (e.symm (x,y))).2) 0 0 := by
  let B := fun y => (articleAnnulusVerticalParam c θ (e.symm y)).2
  have base := articleActualAnnulusGraph_neumann_germ_of_chart (θ := θ)
    hc hc1 e he ht h0 (hB.of_le (by simp)) hg
  have edge := (annulus_inverse_edge hc hc1 θ e he hs hg).1
  have line : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have lim : Tendsto (fun y : ℝ => (e.symm (0,y)).2) (𝓝 0) (𝓝 θ) := by
    have h := hs.continuousAt.snd.tendsto.comp line
    rw [h0] at h
    exact h
  filter_upwards [lim.eventually base,edge,line.eventually (e.open_target.mem_nhds ht)] with y hy htime hyt
  have h := hy.2
  have eq : (Real.artanh c,(e.symm (0,y)).2) = e.symm (0,y) := Prod.ext htime.symm rfl
  change HasDerivAt (fun x => B
    (x,(articleAnnulusVerticalParam c θ (Real.artanh c,(e.symm (0,y)).2)).1.2)) 0 0 at h
  rw [eq,hg _ hyt] at h
  exact h

theorem stack_edge_base_neumann {θ : ℝ} {e : stackBaseChart}
    (he : (stackTime,θ) ∈ e.source) (ht : (0 : ℝ × ℝ) ∈ e.target)
    (h0 : e.symm 0 = (stackTime,θ)) (hs : ContDiffAt ℝ ∞ e.symm 0)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) =
      (y,stackBaseHeight θ e y)) (hB : ContDiffAt ℝ ∞ (stackBaseHeight θ e) 0) :
    ∀ᶠ y in 𝓝 (0:ℝ), fderiv ℝ (stackBaseHeight θ e) (0,y) (1,0) = 0 := by
  have hn := annulus_edge_neumann (by norm_num : (0:ℝ)<4/5) (by norm_num) he ht h0 hs hg hB
  have line : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hn,
    line.eventually ((hB.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))]
    with y h diff
  have dx : HasDerivAt (fun x : ℝ => (x,y)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact ((diff.differentiableAt_one.hasFDerivAt.comp_hasDerivAt
    (f := fun x : ℝ => (x,y)) 0 dx)).unique h

theorem stack_edge_mid_neumann {θ : ℝ} {e : stackBaseChart}
    (he : (stackTime,θ) ∈ e.source) (ht : (0 : ℝ × ℝ) ∈ e.target)
    (h0 : e.symm 0 = (stackTime,θ)) (hs : ContDiffAt ℝ ∞ e.symm 0)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) =
      (y,stackBaseHeight θ e y)) (hB : ContDiffAt ℝ ∞ (stackBaseHeight θ e) 0)
    (hj : fderiv ℝ (stackBaseHeight θ e) 0 = 0)
    {u : stackCylinder → ℝ} (hr : ∀ᶠ φ : ℝ in 𝓝 θ, stackRobinGerm φ u)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H 0)
    (agree : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), stackTime ≤ (e.symm y).1 →
        H y = stackGraphDenom (stackBaseHeight θ e) y * stackGraphArea (stackBaseHeight θ e) y *
          u (stackChartPoint e y)) :
    ∀ᶠ y in 𝓝 (0:ℝ), fderiv ℝ H (0,y) (1,0) = 0 := by
  let B := stackBaseHeight θ e
  let G := fun x => H x / stackGraphArea B x
  have areaPos (x) : 0 < stackGraphArea B x := by unfold stackGraphArea; positivity
  have hG : ContDiffAt ℝ ∞ G 0 :=
    hH.div (stack_graph_factors_smooth hB hj).2.1 (areaPos _).ne'
  have edge := (stack_inverse_edge θ e he hs hg).1
  have base := stack_edge_base_neumann he ht h0 hs hg hB
  have line : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have lim : Tendsto (fun y : ℝ => (e.symm (0,y)).2) (𝓝 0) (𝓝 θ) := by
    have h := hs.continuousAt.snd.tendsto.comp line
    rw [h0] at h
    exact h
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hc1 : (4:ℝ)/5 < 1 := by norm_num
  let L := (articleAnnulusHalfCenterFrame (4/5) θ 0).symm
  have reg : ∀ᶠ φ in 𝓝 θ, L (annulusPosition (4/5) stackTime φ) + sphereChartXAxis ≠ 0 := by
    have ha : Continuous (fun φ => annulusPosition (4/5) stackTime φ) := by
      suffices ContDiff ℝ ∞ (fun φ => annulusPosition (4/5) stackTime φ) from this.continuous
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i <;> simp [annulusPosition,annulusCoordinates] <;> fun_prop
    apply ((L.continuous.comp ha).add continuous_const).continuousAt.eventually_ne
    change (articleAnnulusHalfCenterFrame (4/5) θ 0).symm
      (annulusPosition (4/5) stackTime θ) + sphereChartXAxis ≠ 0
    rw [articleAnnulusHalfCenterFrame_symm_center hc hc1]
    intro h
    have hh := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hh
  let P := articleHorizontalProjection (articleAnnulusVerticalParam (4/5) θ)
  have matchG : ∀ᶠ q in 𝓝 (stackTime,θ), ∀ h : stackTime ≤ q.1,
      G (P q) = sphereChartDenom (articleActualAnnulusChart (4/5) θ 0 q.1 q.2) *
        u (stackNativePoint q h) := by
    filter_upwards [e.open_source.mem_nhds he,(e.continuousAt he).tendsto.eventually
      (show ∀ᶠ y in 𝓝 (e (stackTime,θ)), _ from by rw [← h0,e.right_inv ht]; exact agree)]
      with q hq ha h
    have h' := hg (e q) (e.map_source hq)
    rw [e.left_inv hq] at h'
    have eh : P q = e q := congrArg Prod.fst h'
    have pt : stackChartPoint e (e q) = stackNativePoint q h := by
      apply Prod.ext
      · apply Subtype.ext
        change max stackTime (e.symm (e q)).1 = q.1
        rw [e.left_inv hq,max_eq_right h]
      change ((e.symm (e q)).2 : AddCircle (2*Real.pi)) = (q.2 : AddCircle (2*Real.pi))
      rw [e.left_inv hq]
    have de : stackGraphDenom B (e q) = sphereChartDenom (articleActualAnnulusChart (4/5) θ 0 q.1 q.2) := by
      unfold stackGraphDenom B
      rw [← h']
      congr 1
      ext i
      fin_cases i <;> rfl
    unfold G
    rw [eh,ha (by rw [e.left_inv hq]; exact h),pt,← de]
    change stackGraphDenom B _ * stackGraphArea B _ * _ / stackGraphArea B _ = _
    field_simp [(areaPos (e q)).ne']
  filter_upwards [edge,line.eventually (e.open_target.mem_nhds ht),lim.eventually hr,lim.eventually reg,
    lim.eventually ((show ContinuousAt (fun φ : ℝ => (stackTime,φ)) θ by fun_prop).tendsto.eventually
      (eventually_eventually_nhds.mpr matchG)),eventually_eventually_nhds.mpr base,
    line.eventually ((hB.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)),
    line.eventually ((hG.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)),
    line.eventually ((hH.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))]
    with y hy hyt robin regular near base' bd gd hd
  let φ := (e.symm (0,y)).2
  have ep : P (stackTime,φ) = (0,y) := by
    rw [show (stackTime,φ) = e.symm (0,y) from Prod.ext hy.symm rfl]
    exact congrArg Prod.fst (hg _ hyt)
  obtain ⟨F,_,ef,df⟩ := robin
  have dG : HasDerivAt (fun x : ℝ => G (x,y)) 0 0 := by
    have dif : DifferentiableAt ℝ G (P (stackTime,φ)) := ep.symm ▸ gd.differentiableAt_one
    have link : ∀ᶠ q in 𝓝 (stackTime,φ), 0 ≤ q.1-stackTime →
        G (P q) = sphereChartDenom (articleActualAnnulusChart (4/5) θ 0 q.1 q.2) * F q := by
      filter_upwards [near,ef] with q hq hf h
      rw [hf (sub_nonneg.mp h)]
      exact hq (sub_nonneg.mp h)
    have d := articleActualField_neumann_of_robin_at_boundary hc hc1 regular F
      df.hasDerivWithinAt G link dif
    change HasDerivAt (fun x => G (x,(P (stackTime,φ)).2)) 0 0 at d
    rw [ep] at d
    exact d
  have dH : HasDerivAt (fun x : ℝ => H (x,y)) 0 0 := by
    apply ((dG.mul (stack_area_neumann bd base')).congr_deriv (by simp)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => (div_mul_cancel₀ (H (x,y)) (areaPos (x,y)).ne').symm
  have dx : HasDerivAt (fun x : ℝ => (x,y)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt
    (f := fun x : ℝ => (x,y)) 0 dx).unique dH

theorem stack_moved_neumann {B H : ℝ × ℝ → ℝ} {b p : ℝ} {r : stackBaseChart}
    (hc : ContinuousAt (fun x => B x + H x) 0)
    (hv : B 0 + H 0 = b)
    (hne : ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y) + H (x,y)) 0 0)
    (ht : (0 : ℝ × ℝ) ∈ r.target) (hi : r.symm 0 = 0)
    (he : ∀ y ∈ r.target, stackMoved b p B H (r.symm y) = (y,(stackMoved b p B H (r.symm y)).2))
    (hd : ContDiffAt ℝ ∞ (fun y => (stackMoved b p B H (r.symm y)).2) 0) :
    ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => (stackMoved b p B H (r.symm (x,y))).2) 0 0 := by
  let S := stackMoved b p B H
  let L := articleVerticalGraphLift (fun x => B x + H x)
  let P := b • EuclideanSpace.single (2 : Fin 3) (1:ℝ)
  let T := articleHalfRecenteringMap b p
  have l0 : L 0 = P := articleVerticalGraphLift_center_value _ _ hv
  have cl : ContinuousAt L 0 :=
    articleVerticalProductCLM.continuous.continuousAt.comp (continuousAt_id.prodMk_nhds hc)
  have line : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have lim : Tendsto (fun y : ℝ => r.symm (0,y)) (𝓝 0) (𝓝 0) := by
    have h := (r.symm.continuousAt ht).tendsto.comp line
    rw [hi] at h
    exact h
  have lp : Tendsto (fun y : ℝ => L (r.symm (0,y))) (𝓝 0) (𝓝 P) := by
    rw [← l0]
    exact cl.tendsto.comp lim
  have side : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), (S x).1.1 = 0 ↔ x.1 = 0 := by
    have den : 0 < sphereChartDenom P := by simp [P,sphereChartDenom]; positivity
    have h : Tendsto L (𝓝 0) (𝓝 P) := by rw [← l0]; exact cl.tendsto
    filter_upwards [h.eventually (articleHalfRecenteringMap_regular_near_markedPoint b p),
      (sphereChartDenom_contDiff.continuous.continuousAt.tendsto.comp h).eventually_const_lt den]
      with x hx hden
    exact (articleHalfRecenteringMap_preserves_edge_side_on_regular_chart b p (L x) hden hx).2
  have dT : ContDiffAt ℝ 1 T P :=
    (articleHalfRecenteringMap_contDiffAt_markedPoint b p).of_le le_top
  filter_upwards [line.eventually (r.open_target.mem_nhds ht),lim.eventually side,
    lim.snd_nhds.eventually hne,lp.eventually (dT.eventually (by norm_num)),
    lp.eventually (articleHalfRecenteringMap_fderiv_preserves_edge_normal_near_markedPoint b p),
    line.eventually ((hd.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))]
    with y hy hside dy dt normal dg
  let q := r.symm (0,y)
  let γ := fun x : ℝ => (x,q.2)
  have hq : (S q).1 = (0,y) := congrArg Prod.fst (he _ hy)
  have hx : q.1 = 0 := hside.mp (congrArg Prod.fst hq)
  have g0 : γ 0 = q := Prod.ext hx.symm rfl
  obtain ⟨c,hn,dc⟩ := normal (show (L q).ofLp 0 = 0 from hx)
  have dl : HasDerivAt (L ∘ γ) (EuclideanSpace.single 0 1) 0 := by
    have dγ : HasDerivAt γ (1,0) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    apply (articleVerticalProductCLM.hasFDerivAt.comp_hasDerivAt 0 (dγ.prodMk dy)).congr_deriv
    ext i
    fin_cases i <;> simp [articleVerticalProductCLM,EuclideanSpace.single]
  have d : DifferentiableAt ℝ T ((L ∘ γ) 0) := by
    rw [Function.comp_apply,g0]
    exact dt.differentiableAt_one
  have ds : HasDerivAt (S ∘ γ) ((c,0),0) 0 := by
    apply (articleHalfRecenteringProductCoordinatesCLM.hasFDerivAt.comp_hasDerivAt 0
      (d.hasFDerivAt.comp_hasDerivAt 0 dl)).congr_deriv
    rw [Function.comp_apply,g0,dc]
    simp [articleHalfRecenteringProductCoordinatesCLM,EuclideanSpace.single]
  have dh : DifferentiableAt ℝ (fun z => (S (r.symm z)).2) (S q).1 := by
    rw [hq]
    exact dg.differentiableAt_one
  have result := article_graph_normal_derivative_zero S r he q (r.map_target hy)
    γ 0 g0 (by unfold γ; fun_prop) c hn ds dh
  rw [hq] at result
  exact result

theorem stack_robin_lift (φ : ℝ) {u : stackCylinder → ℝ}
    (h : stackRobinGerm (φ : Real.Angle).toReal u) : stackRobinGerm φ u := by
  obtain ⟨F,hF,eq,d⟩ := h
  let θ := (φ : Real.Angle).toReal
  let T := fun x : ℝ × ℝ => (x.1,x.2-φ+θ)
  have ht : T (stackTime,φ) = (stackTime,θ) := by simp [T]
  have hs : ContDiff ℝ ∞ T := by unfold T; fun_prop
  change ContDiffAt ℝ ∞ F (stackTime,θ) at hF
  have lim : Tendsto T (𝓝 (stackTime,φ)) (𝓝 (stackTime,θ)) := by
    rw [← ht]
    exact hs.continuous.continuousAt.tendsto
  refine ⟨F ∘ T,(show ContDiffAt ℝ ∞ F (T (stackTime,φ)) by rw [ht]; exact hF).comp _ hs.contDiffAt,?_,?_⟩
  · filter_upwards [lim.eventually eq] with x hx h
    rw [Function.comp_apply,hx h]
    apply congrArg u
    refine Prod.ext rfl ?_
    change ((x.2-φ+θ : ℝ) : Real.Angle) = (x.2 : Real.Angle)
    rw [Real.Angle.coe_add,Real.Angle.coe_sub,show (θ : Real.Angle) = φ from Real.Angle.coe_toReal _]
    abel
  simpa [Function.comp_def,T,θ] using d

theorem stack_neumann_graph (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ i, 0 < i ∧ i < m+2 → ∀ j,
        let θ := (a i j).toReal
        let b := stackMiddle a u i j
        let p := stackMiddleSlope a u i j
        ∃ (e r : stackBaseChart) (G : ℝ × ℝ → ℝ),
          (stackTime,θ) ∈ e.source ∧ (0 : ℝ × ℝ) ∈ e.target ∧ e.symm 0 = (stackTime,θ) ∧
          (∀ x ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm x) =
            (x,stackBaseHeight θ e x)) ∧
          (0 : ℝ × ℝ) ∈ r.source ∧ (0 : ℝ × ℝ) ∈ r.target ∧ r.symm 0 = 0 ∧
          ContDiffAt ℝ ∞ G 0 ∧ G 0 = 0 ∧ fderiv ℝ G 0 = 0 ∧
          (∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => G (x,y)) 0 0) ∧
          (∃ H : ℝ × ℝ → ℝ,
            ContDiffAt ℝ ∞ e.symm 0 ∧
            (∀ᶠ x in 𝓝 (0 : ℝ × ℝ), stackTime ≤ (e.symm x).1 →
              H x = stackVerticalMiddle θ e u i x) ∧
            ContDiffAt ℝ ∞ (stackBaseHeight θ e) 0 ∧ stackBaseHeight θ e 0 = 0 ∧
            fderiv ℝ (stackBaseHeight θ e) 0 = 0 ∧ ContDiffAt ℝ ∞ H 0 ∧ H 0 = b ∧
            fderiv ℝ H 0 (1,0) = 0 ∧ fderiv ℝ H 0 (0,1) = p ∧
            ∀ y ∈ r.target, stackMoved b p (stackBaseHeight θ e) H (r.symm y) = (y,G y)) ∧
          ∀ᶠ y in 𝓝 (0 : ℝ × ℝ),
            let x := r.symm y
            y ∈ r.target ∧ x ∈ e.target ∧
            (0 ≤ y.1 ↔ stackTime ≤ (e.symm x).1) ∧ (y.1 = 0 ↔ x.1 = 0) ∧
            (0 ≤ y.1 → stackMoved b p (stackBaseHeight θ e) (stackVerticalMiddle θ e u i) x =
              (y,G y)) := by
  filter_upwards [stack_middle_slope n m hd zero_lt_one] with τ slope
  intro v q z hq hq1 hs sep data α a u i hi j θ b p
  let w := stackingPhysicalWaist n m v q τ z
  obtain ⟨hm,hp⟩ := stack_mark_away sep (by linarith : 3*(d/3) ≤ d) i hi j
  have hr : ∀ᶠ φ : ℝ in 𝓝 θ, stackRobinGerm φ (fun x => (u i x + u (i+1) x)/2) := by
    filter_upwards [stack_away_arc (by positivity) (a i j) hm,stack_away_arc (by positivity) (a i j) hp]
      with φ h₁ h₂
    exact stack_robin_lift φ (stack_middle_robin w α (by positivity) (φ : Real.Angle) h₁ h₂)
  obtain ⟨e,H,he,ht,h0,hs',hg,agree,hBs,hv,hj,hH,hb,hx',hy'⟩ :=
    stack_vertical_extension a u i j (slope v q z hq hq1 hs sep data i hi j).1 hr.self_of_nhds
  obtain ⟨r,src,tgt,inv,cd,gv,gj,ge⟩ := stack_recenter_graph hBs hv hj hH hb hx' hy'
  let B := stackBaseHeight θ e
  let G := fun y => (stackMoved b p B H (r.symm y)).2
  have hB : ContinuousAt B 0 := hBs.continuousAt
  have baseN := stack_edge_base_neumann he ht h0 hs' hg hBs
  have midN := stack_edge_mid_neumann he ht h0 hs' hg hBs hj hr hH (by
    filter_upwards [agree] with x hx h
    rw [hx h]
    simp only [stackVerticalMiddle,articleLinearVerticalMidpointModel,Function.comp_apply,add_comm])
  have hn : ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y) + H (x,y)) 0 0 := by
    have line : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [baseN,midN,line.eventually
      ((hBs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)),line.eventually
      ((hH.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))] with y by' hy bd hd
    have dx : HasDerivAt (fun x : ℝ => (x,y)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have db := bd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,y)) 0 dx
    have dh := hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,y)) 0 dx
    exact (db.add dh).congr_deriv (by rw [by',hy,zero_add])
  have gn := stack_moved_neumann (B := B) (H := H) (b := b) (p := p) (r := r)
    (hB.add hH.continuousAt) (by unfold B; rw [hv,hb,zero_add]) hn tgt inv ge cd
  have move := stack_moved_side b p B H hB hH.continuousAt hv hb
  have base := stack_base_side ht h0 hg
  have lim : Tendsto r.symm (𝓝 0) (𝓝 0) := by
    have h := (r.symm.continuousAt tgt).tendsto
    rw [inv] at h
    exact h
  refine ⟨e,r,G,he,ht,h0,hg,src,tgt,inv,cd,gv,gj,gn,
    ⟨H,hs',agree,hBs,hv,hj,hH,hb,hx',hy',ge⟩,?_⟩
  filter_upwards [r.open_target.mem_nhds tgt,lim.eventually (e.open_target.mem_nhds ht),
    lim.eventually move,lim.eventually base,lim.eventually agree] with y hy hx hm hf ha
  have eq : stackMoved b p B H (r.symm y) = (y,G y) := ge y hy
  rw [eq] at hm
  have side : 0 ≤ y.1 ↔ stackTime ≤ (e.symm (r.symm y)).1 := hm.1.trans hf.symm
  refine ⟨hy,hx,side,hm.2,fun h => ?_⟩
  have val : H (r.symm y) = stackVerticalMiddle θ e u i (r.symm y) := ha (side.mp h)
  unfold stackMoved articleHalfRecenteringProductSurface articleVerticalGraphLift at eq ⊢
  dsimp only at eq
  rw [val] at eq
  exact eq

end SteklovLean.Realization.Finite.BridgeScale
