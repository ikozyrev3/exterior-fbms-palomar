module

public import SteklovLean.Realization.Finite.ArticleStackingEdgeMonotone
public import SteklovLean.Realization.Finite.ArticleStackingMiddleField
public import SteklovLean.Realization.Finite.ArticleUniformGraphFamily
public import SteklovLean.Realization.Finite.StackingChartRotation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The recentred middle graph of adjacent stacking sheets, as a family over the
finitely many parameters of the midpoint field. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ

/-- Frame offset and slope, and the parameters of the midpoint field. -/
abbrev MiddleFrame (J : Type) := (ℝ × ℝ) × MiddleParam J

/-- Inverse of the horizontal chart of the `4/5` annulus, for all marks at once. -/
structure marksInverse (W : Plane → Plane) (δ : ℝ) : Prop where
  pos : 0 < δ
  smooth : ContDiffAt ℝ ∞ W 0
  zero : W 0 = 0
  inverse : ∀ θ : ℝ, ∀ x ∈ closedBall (0 : Plane) δ,
    nativeBoundaryHorizontal (4/5) θ (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
      (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1)


/-- Vertical height of the annulus over the horizontal chart at a mark. -/
def markBase (W : Plane → Plane) (x : Plane) : ℝ := nativeBoundaryChartHeight (4/5) 0 (W x)

/-- Vertical height of the midpoint field over the annulus, to first order. -/
def middleHeight {J : Type} [Fintype J] (W : Plane → Plane) (z : MiddleParam J × Plane) : ℝ :=
  stackGraphDenom (markBase W) z.2 * stackGraphArea (markBase W) z.2 * middleField (z.1,W z.2)

/-- The middle surface in the frame moved by the offset and slope. -/
def middleSurface {J : Type} [Fintype J] (W : Plane → Plane) (z : MiddleFrame J × Plane) :
    Plane × ℝ :=
  stackMoved z.1.1.1 z.1.1.2 (markBase W) (fun y => middleHeight W (z.1.2,y)) z.2

variable {W : Plane → Plane} {δ : ℝ} {J : Type} [Fintype J]

theorem markBase_jet (h : marksInverse W δ) : ContDiffAt ℝ ∞ (markBase W) 0 ∧ markBase W 0 = 0 ∧
    fderiv ℝ (markBase W) 0 = 0 := by
  have hp := articleAnnulusVerticalParam_contDiffAt (by norm_num : (0:ℝ) < 4/5) (by norm_num) 0
  have hn : ContDiffAt ℝ ∞ (nativeBoundaryChartHeight (4/5) 0) (W 0) := by
    rw [h.zero]
    have hm : ContDiffAt ℝ ∞ (fun w : Plane => (Real.artanh (4/5)+w.1,(0:ℝ)+w.2)) 0 := by fun_prop
    exact (ContDiffAt.comp (g := articleAnnulusVerticalParam (4/5) 0)
      (f := fun w : Plane => (Real.artanh (4/5)+w.1,(0:ℝ)+w.2)) 0 (by simpa using hp) hm).snd
  obtain ⟨_,z0,dz⟩ := nativeBoundaryChartHeight_zero_first_jet
    (by norm_num : (0:ℝ) < 4/5) (by norm_num) 0
  refine ⟨ContDiffAt.comp (g := nativeBoundaryChartHeight (4/5) 0) (f := W) 0 hn h.smooth,?_,?_⟩
  · unfold markBase
    rw [h.zero]
    exact z0
  have hd := (hn.differentiableAt (by simp)).hasFDerivAt.comp (0:Plane)
    (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have dz' : fderiv ℝ (nativeBoundaryChartHeight (4/5) 0) (W 0) = 0 := by
    rw [h.zero]
    exact dz
  rw [dz',ContinuousLinearMap.zero_comp] at hd
  exact hd.fderiv

theorem graph_factors_smooth {B : Plane → ℝ} (hB : ContDiffAt ℝ ∞ B 0) :
    ContDiffAt ℝ ∞ (fun x => stackGraphDenom B x * stackGraphArea B x) 0 := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ B) 0 := hB.fderiv_right (by simp)
  have e (v : Plane) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ B x v) 0 := hd.clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (stackGraphArea B) 0 :=
    ((contDiffAt_const.add ((e _).pow 2)).add ((e _).pow 2)).sqrt (by positivity)
  have hg : ContDiffAt ℝ ∞ (stackGraphDenom B) 0 := by
    have hc : ContDiff ℝ ∞ sphereChartDenom := sphereChartDenom_contDiff.of_le le_top
    exact hc.contDiffAt.comp (0:Plane)
      (articleVerticalProductCLM.contDiff.contDiffAt.comp (0:Plane) (contDiffAt_id.prodMk hB))
  exact hg.mul hs

theorem middleHeight_smooth (h : marksInverse W δ) (β : ℝ) (w ψ : J → ℝ)
    (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ContDiffAt ℝ ∞ (middleHeight (J := J) W) ((β,(w,ψ)),0) := by
  let x : MiddleParam J × Plane := ((β,(w,ψ)),0)
  have h1 := ContDiffAt.comp (f := fun z : MiddleParam J × Plane => z.2) x
    (graph_factors_smooth (markBase_jet h).1) contDiffAt_snd
  have hW : ContDiffAt ℝ ∞ (fun z : MiddleParam J × Plane => W z.2) x :=
    ContDiffAt.comp (g := W) (f := fun z : MiddleParam J × Plane => z.2) x h.smooth contDiffAt_snd
  have hf : ContDiffAt ℝ ∞ (middleField (J := J))
      ((fun z : MiddleParam J × Plane => (z.1,W z.2)) x) := by
    change ContDiffAt ℝ ∞ _ ((β,(w,ψ)),W 0)
    rw [h.zero]
    exact middleField_smooth β w ψ hψ
  exact h1.mul (ContDiffAt.comp (g := middleField (J := J))
    (f := fun z : MiddleParam J × Plane => (z.1,W z.2)) x hf (contDiffAt_fst.prodMk hW))

theorem middleHeight_trivial (ψ : J → ℝ) (x : Plane) :
    middleHeight (J := J) W ((0,(0,ψ)),x) = 0 := by
  simp [middleHeight,middleField]

/-- At zero offset, slope, radial coefficient and weights the surface is the
annulus itself, and it varies smoothly with all parameters. -/
theorem middleSurface_smooth (h : marksInverse W δ) (ψ : J → ℝ)
    (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ContDiffAt ℝ ∞ (middleSurface (J := J) W) (((0,0),(0,(0,ψ))),0) := by
  obtain ⟨hB,hv,_⟩ := markBase_jet h
  let x : MiddleFrame J × Plane := (((0,0),(0,(0,ψ))),0)
  have hx : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => z.2) x := contDiffAt_snd
  have h1 : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => markBase W z.2) x :=
    ContDiffAt.comp (g := markBase W) x hB hx
  have hm : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => (z.1.2,z.2)) x := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => middleHeight W (z.1.2,z.2)) x :=
    ContDiffAt.comp (g := middleHeight (J := J) W)
      (f := fun z : MiddleFrame J × Plane => (z.1.2,z.2)) x (middleHeight_smooth h 0 0 ψ hψ) hm
  let L := fun z : MiddleFrame J × Plane =>
    articleVerticalProductCLM (z.2,markBase W z.2 + middleHeight W (z.1.2,z.2))
  have hL : ContDiffAt ℝ ∞ L x := articleVerticalProductCLM.contDiff.contDiffAt.comp x
    (hx.prodMk (h1.add h2))
  have L0 : L x = 0 := by
    change articleVerticalProductCLM ((0:Plane),markBase W 0 + middleHeight W ((0,(0,ψ)),0)) = 0
    rw [hv,middleHeight_trivial,add_zero]
    exact map_zero _
  have hc : ContDiffAt ℝ ∞ (fun z => sphereChart (L z)) x := by
    have : ContDiffAt ℝ ∞ sphereChart (L x) := by
      rw [L0]
      exact (sphereChart_contDiffAt_of_denom_ne 0 (by simp [sphereChartDenom])).of_le le_top
    exact ContDiffAt.comp (g := sphereChart) x this hL
  have hq := recentering_contDiffAt (g := fun z : MiddleFrame J × Plane => z.1.1)
    (x := x) contDiffAt_fst.fst hc
  have hi : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane =>
      articleHalfRecenteringMap z.1.1.1 z.1.1.2 (L z)) x := by
    have h0 : articleHalfRecenteringQTranspose x.1.1.1 x.1.1.2 (sphereChart (L x)) =
        sphereChartXAxis := by
      rw [L0,sphereChart_zero]
      exact articleHalfRecenteringQTranspose_zero_parameters _
    have : ContDiffAt ℝ ∞ sphereChartInverse
        (articleHalfRecenteringQTranspose x.1.1.1 x.1.1.2 (sphereChart (L x))) := by
      rw [h0]
      refine (sphereChartInverse_contDiffAt_of_not_southPole _ ?_).of_le le_top
      intro e
      have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
      norm_num [sphereChartXAxis] at h
    exact ContDiffAt.comp (g := sphereChartInverse) x this hq
  have pr (k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hi
  exact ((pr 0).prodMk (pr 1)).prodMk (pr 2)

theorem middleSurface_trivial (h : marksInverse W δ) (ψ : J → ℝ) :
    ∀ᶠ x in 𝓝 (0 : Plane), middleSurface (J := J) W (((0,0),(0,(0,ψ))),x) = (x,markBase W x) := by
  obtain ⟨hB,hv,_⟩ := markBase_jet h
  have hc : ContinuousAt (fun x : Plane => articleVerticalProductCLM (x,markBase W x)) 0 :=
    articleVerticalProductCLM.continuous.continuousAt.comp (continuousAt_id.prodMk hB.continuousAt)
  have h0 : articleVerticalProductCLM ((0:Plane),markBase W 0) = 0 := by
    rw [hv]
    exact map_zero _
  have hn : ‖articleVerticalProductCLM ((0:Plane),markBase W 0)‖ < 1 := by
    rw [h0,norm_zero]
    exact one_pos
  filter_upwards [hc.norm.eventually_lt_const hn] with x hx
  let Y := articleVerticalProductCLM (x,markBase W x)
  have e : articleHalfRecenteringMap 0 0 Y = Y := by
    unfold articleHalfRecenteringMap
    rw [articleHalfRecenteringQTranspose_zero_parameters]
    exact sphereChartInverse_leftInverse Y hx
  have eL : articleVerticalGraphLift (fun y => markBase W y + middleHeight (J := J) W ((0,(0,ψ)),y)) x =
      Y := by
    unfold articleVerticalGraphLift
    dsimp only
    rw [middleHeight_trivial,add_zero]
  change (((articleHalfRecenteringMap 0 0 (articleVerticalGraphLift (fun y => markBase W y +
    middleHeight (J := J) W ((0,(0,ψ)),y)) x)).ofLp 0,_),_) = _
  dsimp only
  rw [eL,e]
  rfl

/-- One radius and one jet bound for the middle graphs, for all angles in a
compact cube and all small offsets, slopes, radial coefficients and weights. -/
theorem middleGraph_uniform (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi)
    (n : ℕ) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ), |b| < ε → |p| < ε → |β| < ε →
      (∀ j, |w j| < ε) → (∀ j, ψ j ∈ Icc l u) →
      ∃ X G, graphData (middleSurface (J := J) W) n δ' ε C ((b,p),(β,(w,ψ))) X G := by
  let K : Set (MiddleFrame J) := (fun ψ : J → ℝ => ((0,0),(0,(0,ψ)))) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  have cube {ψ : J → ℝ} (hψ : ψ ∈ Set.pi univ fun _ => Icc l u) (j : J) :
      ψ j ∈ Ioo (0:ℝ) (2*Real.pi) :=
    ⟨hl.trans_le (hψ j (mem_univ j)).1,(hψ j (mem_univ j)).2.trans_lt hu⟩
  obtain ⟨ε,C,hε,hC,H⟩ := uniform_graph_family (S := middleSurface (J := J) W) hK
    (by rintro _ ⟨ψ,hψ,rfl⟩; exact middleSurface_smooth h ψ (cube hψ))
    (by
      rintro _ ⟨ψ,_,rfl⟩
      exact congrArg Prod.fst (middleSurface_trivial (J := J) h ψ).self_of_nhds)
    (by
      rintro _ ⟨ψ,_,rfl⟩
      apply (hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).congr_of_eventuallyEq
      filter_upwards [middleSurface_trivial (J := J) h ψ] with x hx
      exact congrArg Prod.fst hx) n hδ'
  refine ⟨ε,C,hε,hC,fun b p β w ψ hb hp hβ hw hψ => H _ ?_⟩
  refine mem_thickening_iff.mpr ⟨((0,0),(0,(0,ψ))),⟨ψ,fun j _ => hψ j,rfl⟩,?_⟩
  have hw' : ‖w‖ < ε := (pi_norm_lt_iff hε).mpr hw
  simp only [Prod.dist_eq,dist_zero_right,dist_self,Real.norm_eq_abs]
  exact max_lt (max_lt hb hp) (max_lt hβ (max_lt hw' hε))

/-- A smooth function vanishing on a half disk has zero differential. -/
theorem fderiv_zero_of_half {f : Plane → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hz : ∀ᶠ x in 𝓝 (0:Plane), 0 ≤ x.1 → f x = 0) : fderiv ℝ f 0 = 0 := by
  have key (v : Plane) (hv : 0 ≤ v.1) : fderiv ℝ f 0 v = 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const v
    have h1 : HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 :=
      hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have lim : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using hl.continuousAt.tendsto
    have h2 : HasDerivWithinAt (fun t : ℝ => f (t • v)) 0 (Ici 0) 0 := by
      apply (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℝ)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
      filter_upwards [(lim.eventually hz).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with t ht h0
      exact ht (mul_nonneg h0 hv)
    exact (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ h1.hasDerivWithinAt h2
  ext
  · simpa using key (1,0) (by norm_num)
  · simpa using key (0,1) le_rfl

/-- If the first jet of the height matches the offset and slope of the frame,
the middle graph has zero first jet. -/
theorem middleGraph_jet (h : marksInverse W δ) {n : ℕ} {δ' ε C b p : ℝ} {z : MiddleParam J}
    {X : Plane → Plane} {G : Plane → ℝ} (hε : 0 < ε)
    (g : graphData (middleSurface (J := J) W) n δ' ε C ((b,p),z) X G)
    (hH : ContDiffAt ℝ ∞ (fun y => middleHeight W (z,y)) 0) (h0 : middleHeight W (z,0) = b)
    (hx : fderiv ℝ (fun y => middleHeight W (z,y)) 0 (1,0) = 0)
    (hy : fderiv ℝ (fun y => middleHeight W (z,y)) 0 (0,1) = p) :
    G 0 = 0 ∧ fderiv ℝ G 0 = 0 := by
  obtain ⟨hB,hv,hj⟩ := markBase_jet h
  obtain ⟨r,src,tgt,inv,cd,gz,gd,eq⟩ := stack_recenter_graph hB hv hj hH h0 hx hy
  let S := stackMoved b p (markBase W) fun y => middleHeight W (z,y)
  let R := fun y => (S (r.symm y)).2
  have mem : (0:Plane) ∈ ball (0:Plane) ε := mem_ball_self hε
  have S0 : S 0 = 0 := by
    have := eq 0 tgt
    rw [inv] at this
    exact this.trans (Prod.ext rfl gz)
  have X0 : X 0 = 0 := by
    have := g.inverse 0 mem
    change X (S 0).1 = 0 at this
    rwa [S0] at this
  have G0 : G 0 = 0 := by
    have := congrArg Prod.snd (g.graph 0 mem)
    change (S (X 0)).2 = G 0 at this
    rw [X0,S0] at this
    exact this.symm
  refine ⟨G0,?_⟩
  have near : ∀ᶠ y in 𝓝 (0:Plane), G y = R y := by
    have cX : ContinuousAt X 0 := (g.smooth_base 0 mem).continuousAt
    have hs : ∀ᶠ y in 𝓝 (0:Plane), X y ∈ r.source :=
      cX.eventually (by rw [X0]; exact r.open_source.mem_nhds src)
    filter_upwards [hs,ball_mem_nhds (0:Plane) hε] with y hy hb
    have e1 := eq (r (X y)) (r.map_source hy)
    rw [r.left_inv hy] at e1
    have e2 : S (X y) = (y,G y) := g.graph y hb
    have e3 : r (X y) = y := (congrArg Prod.fst e1).symm.trans (congrArg Prod.fst e2)
    have e4 := (congrArg Prod.snd e2).symm.trans (congrArg Prod.snd e1)
    rw [e3] at e4
    exact e4
  rw [(show G =ᶠ[𝓝 0] R from near).fderiv_eq]
  exact gd

theorem nativeBoundaryChartHeight_rotate (c θ : ℝ) :
    nativeBoundaryChartHeight c θ = nativeBoundaryChartHeight c 0 := by
  funext w
  simp only [nativeBoundaryChartHeight,articleAnnulusVerticalParam,
    articleActualAnnulusChart_rotate,zero_add]

/-- Any vertical chart at the mark agrees with the common inverse near `0`. -/
theorem marksInverse_chart (h : marksInverse W δ) {θ : ℝ} {e : stackBaseChart}
    (he : (stackTime,θ) ∈ e.source)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) =
      (y,stackBaseHeight θ e y)) :
    ∀ᶠ y in 𝓝 (0:Plane), e.symm y = (stackTime + (W y).1,θ + (W y).2) ∧
      stackBaseHeight θ e y = markBase W y := by
  have hc : ContinuousAt (fun y => (stackTime + (W y).1,θ + (W y).2)) 0 :=
    (continuousAt_const.add h.smooth.continuousAt.fst).prodMk
      (continuousAt_const.add h.smooth.continuousAt.snd)
  have h0 : (stackTime + (W 0).1,θ + (W 0).2) = (stackTime,θ) := by rw [h.zero]; simp
  have hs : ∀ᶠ y in 𝓝 (0:Plane), (stackTime + (W y).1,θ + (W y).2) ∈ e.source :=
    hc.eventually (by
      change e.source ∈ 𝓝 (stackTime + (W 0).1,θ + (W 0).2)
      rw [h0]
      exact e.open_source.mem_nhds he)
  filter_upwards [hs,closedBall_mem_nhds (0:Plane) h.pos] with y hy hb
  let z := (stackTime + (W y).1,θ + (W y).2)
  have e1 := hg (e z) (e.map_source hy)
  rw [e.left_inv hy] at e1
  have e2 : (articleAnnulusVerticalParam (4/5) θ z).1 = y := (h.inverse θ y hb).1
  have e3 : e z = y := (congrArg Prod.fst e1).symm.trans e2
  have e4 : e.symm y = z := by rw [← e3,e.left_inv hy]
  refine ⟨e4,?_⟩
  unfold stackBaseHeight markBase
  rw [e4,← nativeBoundaryChartHeight_rotate (4/5) θ]
  rfl

/-- At the physical parameters the height of the midpoint field has value
`stackMiddle`, zero transverse derivative and tangential derivative
`stackMiddleSlope`. -/
theorem middleHeight_jet (h : marksInverse W δ) {ell : ℕ} {n : ℕ → ℕ}
    (a : (i : ℕ) → Fin (n i) → Real.Angle) (w : (i : ℕ) → Fin (n i) → ℝ) (α : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) {ψ : middlePoles n i → ℝ}
    (hψ : middleLifts a i ell (show AddCircle (2*Real.pi) from a i j) ψ)
    (hI : ∀ l, ψ l ∈ Ioo (0:ℝ) (2*Real.pi)) :
    let u := stackingSheetField ell n a w α
    HasDerivAt (fun t : ℝ => stackMiddleTrace a u i j (t/(4/5))) (stackMiddleSlope a u i j) 0 →
    stackRobinGerm (a i j).toReal (fun x => (u i x + u (i+1) x)/2) →
    let H := fun y => middleHeight W (((α i + α (i+1))/2,(middleWeight w i ell,ψ)),y)
    ContDiffAt ℝ ∞ H 0 ∧ H 0 = stackMiddle a u i j ∧ fderiv ℝ H 0 (1,0) = 0 ∧
      fderiv ℝ H 0 (0,1) = stackMiddleSlope a u i j := by
  intro u ht hr H
  obtain ⟨e,K,he,_,_,_,hg,agree,_,_,_,hK,k0,kx,ky⟩ := stack_vertical_extension a u i j ht hr
  let θ := (a i j).toReal
  have hH : ContDiffAt ℝ ∞ H 0 :=
    ContDiffAt.comp (g := middleHeight W)
      (f := fun y : Plane => (((α i + α (i+1))/2,(middleWeight w i ell,ψ)),y)) 0
      (middleHeight_smooth h _ _ _ hI) (by fun_prop)
  have chart := marksInverse_chart h he hg
  have hW : Tendsto (fun y => (W y).2) (𝓝 0) (𝓝 0) := by
    have := h.smooth.continuousAt.snd.tendsto
    rwa [h.zero] at this
  have hang : ∀ᶠ y in 𝓝 (0:Plane), ∀ l, ψ l + (W y).2 ∈ Ioo (0:ℝ) (2*Real.pi) := by
    refine eventually_all.mpr fun l => ?_
    have := (tendsto_const_nhds (x := ψ l)).add hW
    rw [add_zero] at this
    exact this.eventually (isOpen_Ioo.mem_nhds (hI l))
  have eqH : ∀ᶠ y in 𝓝 (0:Plane), 0 ≤ y.1 → K y = H y := by
    filter_upwards [agree,chart,eventually_eventually_nhds.mpr chart,hang,
      closedBall_mem_nhds (0:Plane) h.pos] with y hy hc hc' ha hb h1
    have hw : 0 ≤ (W y).1 := (h.inverse 0 y hb).2.2.1.mpr h1
    have hB : stackBaseHeight θ e =ᶠ[𝓝 y] markBase W := hc'.mono fun _ hz => hz.2
    have side : stackTime ≤ (e.symm y).1 := by
      rw [hc.1]
      exact le_add_of_nonneg_right hw
    rw [hy side]
    have eA : stackGraphArea (stackBaseHeight θ e) y = stackGraphArea (markBase W) y := by
      unfold stackGraphArea
      rw [hB.fderiv_eq]
    have eD : stackGraphDenom (stackBaseHeight θ e) y = stackGraphDenom (markBase W) y := by
      unfold stackGraphDenom
      rw [hB.self_of_nhds]
    have eP : stackChartPoint e y = (⟨stackTime + (W y).1,le_add_of_nonneg_right hw⟩,
        (show AddCircle (2*Real.pi) from a i j) + ((W y).2 : AddCircle (2*Real.pi))) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · change max stackTime (e.symm y).1 = stackTime + (W y).1
        rw [hc.1]
        exact max_eq_right (le_add_of_nonneg_right hw)
      change ((e.symm y).2 : AddCircle (2*Real.pi)) = _
      rw [hc.1,AddCircle.coe_add]
      congr 1
      exact Real.Angle.coe_toReal _
    have eM := middleField_eq a w α i hψ (W y) hw ha
    change stackGraphDenom (stackBaseHeight θ e) y * stackGraphArea (stackBaseHeight θ e) y *
      ((u (i+1) (stackChartPoint e y) + u i (stackChartPoint e y))/2) =
      stackGraphDenom (markBase W) y * stackGraphArea (markBase W) y *
        middleField (((α i + α (i+1))/2,(middleWeight w i ell,ψ)),W y)
    rw [eA,eD,eP,eM]
    ring
  have hd := (hK.differentiableAt (by simp)).sub (hH.differentiableAt (by simp))
  have z := fderiv_zero_of_half hd (eqH.mono fun y hy h1 => sub_eq_zero.mpr (hy h1))
  rw [fderiv_sub (hK.differentiableAt (by simp)) (hH.differentiableAt (by simp)),sub_eq_zero] at z
  refine ⟨hH,?_,?_,?_⟩
  · rw [← k0]
    exact (eqH.self_of_nhds le_rfl).symm
  · rw [← z]
    exact kx
  · rw [← z]
    exact ky

end SteklovLean.Realization.Finite.BridgeScale
