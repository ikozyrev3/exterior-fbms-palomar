module

public import SteklovLean.Realization.Finite.ArticleStackingVerticalJet
public import SteklovLean.Realization.Finite.ReflectedHalfGapJets

@[expose] public section

/-! Physical smooth germs and the transverse Robin jet of the stacking midpoint. -/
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

abbrev stackTime := Real.artanh (4/5 : ℝ)

def stackNativePoint (q : ℝ × ℝ) (h : stackTime ≤ q.1) : stackCylinder :=
  (⟨q.1,h⟩,(q.2 : AddCircle (2*Real.pi)))

def stackRobinGerm (θ : ℝ) (u : stackCylinder → ℝ) :=
  ∃ F : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ F (stackTime,θ) ∧
    (∀ᶠ q in 𝓝 (stackTime,θ), ∀ h : stackTime ≤ q.1, F q = u (stackNativePoint q h)) ∧
    HasDerivAt (fun t => F (t,θ)) (4/5 * F (stackTime,θ)) stackTime

theorem stack_native_robin {J : Type} [Fintype J] (v : J → AddCircle (2*Real.pi))
    (w : J → ℝ) (b θ : ℝ) (sep : ∀ j, (θ : AddCircle (2*Real.pi)) ≠ v j) :
    stackRobinGerm θ (fun x => b * upsilon (4/5) x.1 +
      ∑ j, w j * boundaryCylinderPoleFieldExtension (4/5) (v j) x) := by
  let p : Empty → InteriorCylinderPole (4/5) := Empty.elim
  let z : Empty → ℝ := Empty.elim
  obtain ⟨F,hF,eq⟩ := articleNativeFieldLift_smooth_boundary_germ
    (by norm_num : (0:ℝ)<4/5) (by norm_num) (by norm_num [criticality]) p v z w b
    (fun i => i.elim) sep
  have robin := articleNativeFiniteField_robin (by norm_num : (1:ℝ)/2 ≤ 4/5)
    (by norm_num) (by norm_num [criticality]) p v z w b sep
  have agree : ∀ᶠ q in 𝓝 (stackTime,θ), ∀ h : stackTime ≤ q.1,
      F q = articleNativeFiniteField p v z w b (stackNativePoint q h) := by
    filter_upwards [eq] with q hq h
    rw [hq h,articleNativeFieldLift,dite_eq_left h]
    rfl
  refine ⟨F,hF,?_,?_⟩
  · filter_upwards [agree] with q hq h
    rw [hq h,articleNativeFiniteField]
    simp
  have h0 : F (stackTime,θ) = articleNativeFiniteField p v z w b
      (boundaryCylinderPoint (4/5) (θ : AddCircle (2*Real.pi))) := agree.self_of_nhds le_rfl
  have line : ContinuousAt (fun t : ℝ => (t,θ)) stackTime := by fun_prop
  have r : HasDerivWithinAt (fun t => F (t,θ)) (4/5 * F (stackTime,θ)) (Ici stackTime) stackTime := by
    rw [h0]
    apply robin.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [(line.tendsto.eventually agree).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht h
    rw [dite_eq_left (show stackTime ≤ t from h)]
    exact ht h
  have diff : DifferentiableAt ℝ (fun t => F (t,θ)) stackTime :=
    (hF.differentiableAt (by simp)).comp stackTime (by fun_prop)
  exact diff.hasDerivAt.congr_deriv
    ((diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (r.derivWithin (uniqueDiffWithinAt_Ici _)))

theorem stack_interface_robin {ell i : ℕ} {N : ℕ → ℕ}
    {a : (i : ℕ) → Fin (N i) → Real.Angle} (w : (i : ℕ) → Fin (N i) → ℝ)
    (b : ℝ) {ε : ℝ} (he : 0 < ε) (θ : Real.Angle)
    (ha : stackAway ell N a ε i (boundaryCylinderPoint (4/5) θ)) :
    stackRobinGerm θ.toReal (fun x => b * upsilon (4/5) x.1 +
      stackingInterfaceField ell N a w i x) := by
  by_cases hi : 0 < i ∧ i < ell
  · simp only [stackingInterfaceField,ite_eq_left hi]
    apply stack_native_robin
    intro j e
    have eq : θ = a i j := (Real.Angle.coe_toReal θ).symm.trans e
    have h := ha hi j
    rw [eq,(cylinderPoleChordSeparation_eq_zero_iff _ _).mpr rfl] at h
    exact he.not_ge h
  simpa [stackingInterfaceField,hi] using
    stack_native_robin (fun j : Empty => j.elim) (fun j => j.elim) b θ.toReal (fun j => j.elim)

theorem stack_middle_robin {ell i : ℕ} {N : ℕ → ℕ}
    {a : (i : ℕ) → Fin (N i) → Real.Angle} (w : (i : ℕ) → Fin (N i) → ℝ)
    (α : ℕ → ℝ) {ε : ℝ} (he : 0 < ε) (θ : Real.Angle)
    (hm : stackAway ell N a ε (i-1) (boundaryCylinderPoint (4/5) θ))
    (hp : stackAway ell N a ε (i+1) (boundaryCylinderPoint (4/5) θ)) :
    let u := stackingSheetField ell N a w α
    stackRobinGerm θ.toReal (fun x => (u i x + u (i+1) x)/2) := by
  intro u
  obtain ⟨F,hF,ef,df⟩ := stack_interface_robin w (α i) he θ hm
  obtain ⟨G,hG,eg,dg⟩ := stack_interface_robin w (-(α (i+1))) he θ hp
  refine ⟨fun q => (F q - G q)/2,(hF.sub hG).div_const _,?_,?_⟩
  · filter_upwards [ef,eg] with q hf hg h
    rw [hf h,hg h]
    unfold u stackingSheetField
    rw [Nat.add_sub_cancel]
    ring
  exact ((df.sub dg).div_const 2).congr_deriv (by ring)

theorem stack_graph_factors_smooth {B : ℝ × ℝ → ℝ} (hB : ContDiffAt ℝ ∞ B 0)
    (hj : fderiv ℝ B 0 = 0) :
    ContDiffAt ℝ ∞ (stackGraphDenom B) 0 ∧ ContDiffAt ℝ ∞ (stackGraphArea B) 0 ∧
      HasDerivAt (fun x : ℝ => stackGraphArea B (x,0)) 0 0 := by
  have hd (v : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ B x v) 0 :=
    (hB.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiffAt_const
  constructor
  · exact (sphereChartDenom_contDiff.of_le le_top).contDiffAt.comp 0
      (articleVerticalProductCLM.contDiff.contDiffAt.comp 0 (contDiffAt_id.prodMk hB))
  constructor
  · exact ((contDiffAt_const.add ((hd (1,0)).pow 2)).add ((hd (0,1)).pow 2)).sqrt
      (by simp [hj])
  have line : DifferentiableAt ℝ (fun x : ℝ => ((x,0) : ℝ × ℝ)) 0 := by fun_prop
  have sq (v : ℝ × ℝ) : HasDerivAt (fun x : ℝ => (fderiv ℝ B (x,0) v)^2) 0 0 := by
    have h := ((hd v).differentiableAt (by simp)).comp (f := fun x : ℝ => ((x,0) : ℝ × ℝ)) (0:ℝ) line
    apply (h.hasDerivAt.pow 2).congr_deriv
    simp [Function.comp_def,show ((0,0) : ℝ × ℝ) = 0 from rfl,hj]
  have ha := (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (sq (1,0))).add (sq (0,1))).sqrt
    (by change (1:ℝ) + (fderiv ℝ B 0 (1,0))^2 + (fderiv ℝ B 0 (0,1))^2 ≠ 0; simp [hj])
  exact ha.congr_deriv (by simp)

theorem stack_vertical_robin {θ : ℝ} {e : stackBaseChart}
    (he : (stackTime,θ) ∈ e.source) (h0 : e.symm 0 = (stackTime,θ))
    (hs : ContDiffAt ℝ ∞ e.symm 0)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) =
      (y,stackBaseHeight θ e y))
    (hB : ContDiffAt ℝ ∞ (stackBaseHeight θ e) 0)
    (hj : fderiv ℝ (stackBaseHeight θ e) 0 = 0)
    {u : stackCylinder → ℝ} (hr : stackRobinGerm θ u) :
    ∃ H : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ H 0 ∧ HasDerivAt (fun t => H (t,0)) 0 0 ∧
      ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), stackTime ≤ (e.symm y).1 →
        H y = stackGraphDenom (stackBaseHeight θ e) y * stackGraphArea (stackBaseHeight θ e) y *
          u (stackChartPoint e y) := by
  obtain ⟨F,hF,eq,df⟩ := hr
  let B := stackBaseHeight θ e
  let G := fun y => stackGraphDenom B y * F (e.symm y)
  obtain ⟨den,area,da⟩ := stack_graph_factors_smooth hB hj
  have hG : ContDiffAt ℝ ∞ G 0 := den.mul ((show ContDiffAt ℝ ∞ F (e.symm 0) by rw [h0]; exact hF).comp 0 hs)
  have dg : HasDerivAt (fun t => G (t,0)) 0 0 := by
    apply articleActualAnnulusField_robin_to_neumann (by norm_num : (0:ℝ)<4/5)
      (by norm_num) θ F G _ _ df
    · filter_upwards [e.open_source.mem_nhds he] with q hq
      have h := hg (e q) (e.map_source hq)
      rw [e.left_inv hq] at h
      have eh : articleHorizontalProjection (articleAnnulusVerticalParam (4/5) θ) q = e q :=
        congrArg Prod.fst h
      unfold G stackGraphDenom B
      rw [eh,e.left_inv hq,← h]
      congr 2
      ext i
      fin_cases i <;> rfl
    · simp [articleHorizontalProjection,articleAnnulusVerticalParam,articleAnnulusVerticalCoordinates,
        articleActualAnnulusChart_center (by norm_num : (0:ℝ)<4/5) (by norm_num)]
      exact hG.differentiableAt (by simp)
  refine ⟨fun y => G y * stackGraphArea B y,hG.mul area,(dg.mul da).congr_deriv (by simp),?_⟩
  have lim : Tendsto e.symm (𝓝 0) (𝓝 (stackTime,θ)) := h0 ▸ hs.continuousAt.tendsto
  filter_upwards [lim.eventually eq] with y hy h
  have pt : stackChartPoint e y = stackNativePoint (e.symm y) h :=
    Prod.ext (Subtype.ext (max_eq_right h)) rfl
  unfold G B
  rw [hy h,pt]
  ring

theorem stack_vertical_extension {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (u : ℕ → stackCylinder → ℝ) (i : ℕ) (j : Fin (N i))
    (ht : HasDerivAt (fun t : ℝ => stackMiddleTrace a u i j (t/(4/5))) (stackMiddleSlope a u i j) 0)
    (hr : stackRobinGerm (a i j).toReal (fun x => (u i x + u (i+1) x)/2)) :
    let θ := (a i j).toReal
    ∃ (e : stackBaseChart) (H : ℝ × ℝ → ℝ), (stackTime,θ) ∈ e.source ∧
      (0 : ℝ × ℝ) ∈ e.target ∧ e.symm 0 = (stackTime,θ) ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      (∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) = (y,stackBaseHeight θ e y)) ∧
      (∀ᶠ y in 𝓝 (0 : ℝ × ℝ), stackTime ≤ (e.symm y).1 → H y = stackVerticalMiddle θ e u i y) ∧
      ContDiffAt ℝ ∞ (stackBaseHeight θ e) 0 ∧ stackBaseHeight θ e 0 = 0 ∧
      fderiv ℝ (stackBaseHeight θ e) 0 = 0 ∧ ContDiffAt ℝ ∞ H 0 ∧ H 0 = stackMiddle a u i j ∧
      fderiv ℝ H 0 (1,0) = 0 ∧ fderiv ℝ H 0 (0,1) = stackMiddleSlope a u i j := by
  intro θ
  obtain ⟨e,he,hm,h0,hs,hg,edge,hB,hv,hj,hb,hp⟩ := stack_vertical_jet a u i j ht
  obtain ⟨H,hH,dx,eq⟩ := stack_vertical_robin he h0 hs hg hB hj hr
  have agree : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), stackTime ≤ (e.symm y).1 →
      H y = stackVerticalMiddle θ e u i y := by
    filter_upwards [eq] with y hy h
    rw [hy h]
    simp only [θ,stackVerticalMiddle,articleLinearVerticalMidpointModel,Function.comp_apply,add_comm]
  have line : Tendsto (fun t : ℝ => ((0,t) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have dy : HasDerivAt (fun t : ℝ => H (0,t)) (stackMiddleSlope a u i j) 0 := by
    apply hp.congr_of_eventuallyEq
    filter_upwards [line.eventually agree,edge] with y hy ht
    exact hy ht.ge
  have du := (hH.differentiableAt (by simp)).hasFDerivAt
  have lx : HasDerivAt (fun x : ℝ => ((x,0) : ℝ × ℝ)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have ly : HasDerivAt (fun y : ℝ => ((0,y) : ℝ × ℝ)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ⟨e,H,he,hm,h0,hs,hg,agree,hB,hv,hj,hH,
    (agree.self_of_nhds (by rw [h0])).trans hb,
    (du.comp_hasDerivAt (f := fun x : ℝ => ((x,0) : ℝ × ℝ)) 0 lx).unique dx,(du.comp_hasDerivAt 0 ly).unique dy⟩

def stackMoved (b p : ℝ) (B H : ℝ × ℝ → ℝ) :=
  articleHalfRecenteringProductSurface b p (articleVerticalGraphLift (fun x => B x + H x))

theorem stack_recenter_graph {B H : ℝ × ℝ → ℝ} {b p : ℝ}
    (hB : ContDiffAt ℝ ∞ B 0) (hv : B 0 = 0) (hj : fderiv ℝ B 0 = 0)
    (hH : ContDiffAt ℝ ∞ H 0) (hb : H 0 = b)
    (hx : fderiv ℝ H 0 (1,0) = 0) (hy : fderiv ℝ H 0 (0,1) = p) :
    let S := stackMoved b p B H
    ∃ r : stackBaseChart, (0 : ℝ × ℝ) ∈ r.source ∧ (0 : ℝ × ℝ) ∈ r.target ∧
      r.symm 0 = 0 ∧
      let G := fun y => (S (r.symm y)).2
      ContDiffAt ℝ ∞ G 0 ∧ G 0 = 0 ∧ fderiv ℝ G 0 = 0 ∧
      ∀ y ∈ r.target, S (r.symm y) = (y,G y) := by
  intro S
  obtain ⟨r,src,tgt,cd,eq,jet⟩ :=
    articleHalfRecentering_baseDisplacement_exists_local_vertical_graph_with_horizontal_tangent
      b p B H hB hH (by simp) hv (by change fderiv ℝ B 0 _ = _; rw [hj]; rfl)
      (by change fderiv ℝ B 0 _ = _; rw [hj]; rfl) hb hx hy
  have h0 : S (0,0) = 0 := by
    have f0 : (fun x => B x + H x) (0,0) = b := by
      change B 0 + H 0 = b
      rw [hv,hb,zero_add]
    unfold S stackMoved articleHalfRecenteringProductSurface
    rw [articleVerticalGraphLift_center_value _ _ f0,articleHalfRecenteringMap_markedPoint]
    rfl
  have hproj : articleHorizontalProjection S (0,0) = 0 := congrArg Prod.fst h0
  unfold S stackMoved at hproj
  rw [hproj] at tgt cd jet
  have center := eq (r (0,0)) (r.map_source src)
  rw [r.left_inv src] at center
  have r0 : r (0,0) = 0 := (congrArg Prod.fst center).symm.trans (congrArg Prod.fst h0)
  have inv : r.symm 0 = 0 := (congrArg r.symm r0.symm).trans (r.left_inv src)
  refine ⟨r,src,tgt,inv,cd,?_,jet,eq⟩
  change (S (r.symm 0)).2 = _
  rw [inv]
  exact congrArg Prod.snd h0


end SteklovLean.Realization.Finite.BridgeScale
