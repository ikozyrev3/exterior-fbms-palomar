module

public import SteklovLean.Realization.Assembly.EvenReflection
public import SteklovLean.Realization.Assembly.GraphEquation

@[expose] public section

/-!
# Elliptic regularity at the free boundary

A surface of class `C²` up to its boundary on the unit sphere, with zero mean curvature off the sphere and orthogonal to the sphere, has smooth
charts: `elliptic_regularity`. No theorem of the literature is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-! ### Conformal charts -/

theorem confChart_id : confChart (fun Y => Y) (fun _ => 1) (fun _ => 0) 1 := by
  refine ⟨one_pos,contDiffOn_id,fun _ _ => one_pos,fun Y _ u v => by simp,fun Y _ a b n _ _ => ?_,contDiff_const⟩
  have : fderiv ℝ (fun Y : E3 => Y) = fun _ => ContinuousLinearMap.id ℝ E3 := funext fun Y => fderiv_fun_id
  rw [this]
  simp

/-- A chart followed by a motion of the space. -/
theorem confChart.motion {Θ : E3 → E3} {μ : E3 → ℝ} {γ : E3 → E3} {ρ : ℝ} (c : confChart Θ μ γ ρ) (X : E3) (L : E3 ≃ₗᵢ[ℝ] E3) :
    confChart (fun Y => X+L (Θ Y)) μ γ ρ ∧ ∀ Y ∈ ball (0:E3) ρ, ∀ v, fderiv ℝ (fun Y => X+L (Θ Y)) Y v = L (fderiv ℝ Θ Y v) := by
  let T : E3 →L[ℝ] E3 := (L.toContinuousLinearEquiv : E3 →L[ℝ] E3)
  have d {Y : E3} (hY : Y ∈ ball (0:E3) ρ) : HasFDerivAt (fun Y => X+L (Θ Y)) (T.comp (fderiv ℝ Θ Y)) Y :=
    (T.hasFDerivAt.comp Y ((c.smooth.contDiffAt (isOpen_ball.mem_nhds hY)).differentiableAt (by simp)).hasFDerivAt).const_add X
  have d' {Y : E3} (hY : Y ∈ ball (0:E3) ρ) (v : E3) : fderiv ℝ (fun Y => X+L (Θ Y)) Y v = L (fderiv ℝ Θ Y v) := by rw [(d hY).fderiv]; rfl
  refine ⟨⟨c.pos,contDiffOn_const.add (T.contDiff.comp_contDiffOn c.smooth),c.factor,fun Y hY u v => ?_,fun Y hY a b n h₁ h₂ => ?_,c.field⟩,
    fun Y hY => d' hY⟩
  · rw [d' hY,d' hY,L.inner_map_map]; exact c.conf Y hY u v
  · have s : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) Y) Y :=
      (((c.smooth.contDiffAt (isOpen_ball.mem_nhds hY)).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have e : fderiv ℝ (fun Y => X+L (Θ Y)) =ᶠ[𝓝 Y] fun Y => T.comp (fderiv ℝ Θ Y) := by
      filter_upwards [isOpen_ball.mem_nhds hY] with Z hZ using (d hZ).fderiv
    have s' : fderiv ℝ (fderiv ℝ fun Y => X+L (Θ Y)) Y a b = L (fderiv ℝ (fderiv ℝ Θ) Y a b) := by
      have k := ((hasFDerivAt_const T Y).clm_comp s).congr_of_eventuallyEq e
      rw [k.fderiv]
      simp [T]
    rw [s',d' hY,L.inner_map_map]
    exact c.second Y hY a b n h₁ h₂

/-- The gradient field of the sphere chart, cut off. -/
def sphereCut : ContDiffBump (0:E3) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def sphereField (Y : E3) : E3 := sphereCut Y • (-(sphereChartDenom Y)⁻¹ • (-sphereChartXAxis+(1/2:ℝ) • Y))

theorem confChart_sphere : confChart sphereChart sphereChartEuclideanScale sphereField (1/4) := by
  have n1 {Y : E3} (hY : Y ∈ ball (0:E3) (1/4)) : ‖Y‖ < 1 := by rw [mem_ball_zero_iff] at hY; linarith
  have den {Y : E3} (hY : ‖Y‖ < 1) : sphereChartDenom Y ≠ 0 := (sphereChartDenom_pos_of_norm_lt_one Y hY).ne'
  refine ⟨by norm_num,fun Y hY => ((sphereChart_contDiffAt_of_denom_ne Y (den (n1 hY))).of_le le_top).contDiffWithinAt,fun Y hY => ?_,
    fun Y hY u v => ?_,fun Y hY a b n h₁ h₂ => ?_,contDiff_iff_contDiffAt.mpr fun Y => ?_⟩
  · have := den (n1 hY); unfold sphereChartEuclideanScale; positivity
  · rw [sphereChart_fderiv_inner Y u v (den (n1 hY))]; unfold sphereChartEuclideanScale; ring
  · have one : sphereCut Y = 1 := sphereCut.one_of_mem_closedBall (ball_subset_closedBall hY)
    rw [sphereField,one,one_smul]
    exact sphereChart_secondJet_normal Y a b n (n1 hY) h₁ h₂
  · by_cases h : ‖Y‖ < 1
    · exact sphereCut.contDiffAt.smul ((((sphereChartDenom_contDiff.contDiffAt.of_le le_top).inv (den h)).neg).smul
        (contDiffAt_const.add (contDiffAt_id.const_smul _)))
    · have z : sphereField =ᶠ[𝓝 Y] fun _ => 0 := by
        have : Y ∉ tsupport sphereCut := fun k => h (by
          rw [sphereCut.tsupport_eq,mem_closedBall_zero_iff] at k
          exact k.trans_lt (by norm_num [sphereCut]))
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds this] with Z hZ
        rw [sphereField,image_eq_zero_of_notMem_tsupport hZ,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq z

/-- The radial derivative at the points of the sphere. -/
theorem sphere_radial {Y : E3} (hY : ‖Y‖ < 1) (h : Y 0 = 0) : ∃ k : ℝ, k ≠ 0 ∧ ∀ n, ⟪sphereChart Y,fderiv ℝ sphereChart Y n⟫ = k*n 0 := by
  have den := (sphereChartDenom_pos_of_norm_lt_one Y hY).ne'
  have ds := ((sphereChart_contDiffAt_of_denom_ne Y den).differentiableAt (by simp)).hasFDerivAt
  have ev : (fun Z => ‖sphereChart Z‖^2-1) =ᶠ[𝓝 Y] fun Z => Z 0*(2*(sphereChartDenom Z)⁻¹) := by
    filter_upwards [sphereChartDenom_contDiff.continuous.continuousAt.eventually_ne den] with Z hZ
    rw [sphereChart_norm_sq_sub_one Z hZ]; ring
  have dd : DifferentiableAt ℝ (fun Z => 2*(sphereChartDenom Z)⁻¹) Y :=
    ((sphereChartDenom_contDiff.differentiable (by simp) Y).inv den).const_mul 2
  have l := (ds.norm_sq.sub_const 1).unique (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt.mul dd.hasFDerivAt).congr_of_eventuallyEq ev)
  refine ⟨(sphereChartDenom Y)⁻¹,inv_ne_zero den,fun n => ?_⟩
  have := congrArg (fun T : E3 →L[ℝ] ℝ => T n) l
  simp [h] at this
  linarith

/-! ### Frames -/

theorem exists_frame3 {a n : E3} (ha : ‖a‖ = 1) (hn : ‖n‖ = 1) (o : ⟪a,n⟫ = 0) :
    ∃ L : E3 ≃ₗᵢ[ℝ] E3, L (EuclideanSpace.single 0 1) = a ∧ L (EuclideanSpace.single 2 1) = n := by
  let v : Fin 3 → E3 := ![a,0,n]
  have hv : Orthonormal ℝ (({0,2} : Set (Fin 3)).domRestrict v) := by
    constructor
    · rintro ⟨i,rfl | rfl⟩
      exacts [ha,hn]
    · rintro ⟨i,rfl | rfl⟩ ⟨j,rfl | rfl⟩ hij
      · exact absurd rfl hij
      · exact o
      · change ⟪n,a⟫ = 0; rw [real_inner_comm]; exact o
      · exact absurd rfl hij
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm,?_,?_⟩
  · rw [b.repr_symm_single]; exact hb 0 (by simp)
  · rw [b.repr_symm_single]; exact hb 2 (by simp)

theorem exists_unit_normal (T : Plane →L[ℝ] E3) : ∃ n : E3, ‖n‖ = 1 ∧ ∀ v, ⟪n,T v⟫ = 0 := by
  let K := LinearMap.range T.toLinearMap
  have r : Module.finrank ℝ K ≤ 2 := by
    have := LinearMap.finrank_range_le T.toLinearMap
    simpa using this
  have s := K.finrank_add_finrank_orthogonal
  have : Module.finrank ℝ E3 = 3 := by simp
  have ne : Kᗮ ≠ ⊥ := fun h => by rw [h,finrank_bot] at s; omega
  obtain ⟨m,hm,m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨‖m‖⁻¹ • m,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr m0)],fun v => ?_⟩
  rw [inner_smul_left,real_inner_comm,hm (T v) ⟨v,rfl⟩,mul_zero]

/-- A vector orthogonal to the tangent plane of a chart is a normal of the surface. -/
theorem boundaryChart.normal {M : Set E3} {Φ : Plane → E3} {D : Set Plane} {y : Plane} (h : boundaryChart M Φ D y) {N : E3}
    (hN : ∀ v, ⟪N,fderivWithin ℝ Φ D y v⟫ = 0) : normalAt M (Φ y) N := by
  have d := (h.smooth.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have emb := LinearMap.isClosedEmbedding_of_injective (f := (fderivWithin ℝ Φ D y).toLinearMap) (LinearMap.ker_eq_bot.mpr h.inj)
  have rev : (fun z => z-y) =O[𝓝[D] y] fun z => Φ z-Φ y := (d.isTheta_sub emb.isInducing).isBigO_symm
  have o : (fun z => ⟪Φ z-Φ y,N⟫) =o[𝓝[D] y] fun z => z-y := by
    have h₁ := (innerSL ℝ N).isBigO_comp (fun z => Φ z-Φ y-fderivWithin ℝ Φ D y (z-y)) (𝓝[D] y)
    refine (h₁.trans_isLittleO d.isLittleO).congr_left fun z => ?_
    change ⟪N,Φ z-Φ y-fderivWithin ℝ Φ D y (z-y)⟫ = _
    rw [inner_sub_right,hN,sub_zero,real_inner_comm]
  unfold normalAt
  rw [← h.nhds,Asymptotics.isLittleO_map]
  exact o.trans_isBigO rev

/-! ### The smooth chart -/

theorem lift3_zero : lift3 (0:Plane) 0 = 0 := by ext i; fin_cases i <;> simp

/-- The graph of a smooth function is a smooth chart. -/
theorem smooth_graph_chart {M : Set E3} {Θ : E3 → E3} {μ : E3 → ℝ} {γ : E3 → E3} {ρ : ℝ} (c : confChart Θ μ γ ρ) {H : Set Plane}
    (hH : graphDomain Θ H) {g : Plane → ℝ} {r : ℝ} (hr : 0 < r) (hg : ContDiffOn ℝ ∞ g (ball 0 r)) (g₀ : g 0 = 0)
    (nh : map (fun w => Θ (lift3 w (g w))) (𝓝[H] 0) = 𝓝[M] (Θ 0)) : smoothChart M (fun w => Θ (lift3 w (g w))) H 0 := by
  obtain ⟨Y,-,tc⟩ := graph_topChart c hH.convex hH.fat hH.zero hr g₀ (hg.continuousOn.mono inter_subset_left) nh
  have m₀ : lift3 (0:Plane) (g 0) ∈ ball (0:E3) ρ := by rw [g₀,lift3_zero]; exact mem_ball_self c.pos
  have l : ContDiffOn ℝ ∞ (fun w => lift3 w (g w)) (ball 0 r) := fun w hw => lift3_smooth contDiffWithinAt_id (hg w hw)
  refine ⟨graph_surfaceChart c tc ((hg.contDiffAt (ball_mem_nhds _ hr)).of_le (by simp)) m₀,
    ball 0 r ∩ (fun w => lift3 w (g w)) ⁻¹' ball 0 ρ,l.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball,⟨mem_ball_self hr,m₀⟩,?_⟩
  exact c.smooth.comp (l.mono inter_subset_left) fun w hw => hw.2

/-- **The regularity at a point**, with a conformal chart. -/
theorem regular_point {S : Set E3} (h : minimalC2 S) {Φ : Plane → E3} {D : Set Plane} {y : Plane} (b : boundaryChart S Φ D y) {Θ : E3 → E3}
    {μ : E3 → ℝ} {γ : E3 → E3} {ρ : ℝ} (c : confChart Θ μ γ ρ) (h₀ : Θ 0 = Φ y)
    (nor : ∀ v, ⟪fderiv ℝ Θ 0 (EuclideanSpace.single 2 1),fderivWithin ℝ Φ D y v⟫ = 0) {H : Set Plane} (hH : graphDomain Θ H)
    (rad : ∀ Y ∈ ball (0:E3) ρ, ‖Θ Y‖ = 1 → Y 0 = 0 → ∃ k : ℝ, k ≠ 0 ∧ ∀ n, ⟪Θ Y,fderiv ℝ Θ Y n⟫ = k*n 0) :
    ∃ g : Plane → ℝ, g 0 = 0 ∧ smoothChart S (fun w => Θ (lift3 w (g w))) H 0 := by
  obtain ⟨B,rim⟩ := h.rim
  obtain ⟨u,ε,hε,u₀,hu,nh⟩ := graph_over rim h.closed h.exterior b c h₀ nor hH
  obtain ⟨Y,dY,tc⟩ := graph_topChart c hH.convex hH.fat hH.zero hε u₀ hu.continuousOn nh
  have tJ : Tendsto (fun w => lift3 w (u w)) (𝓝[H] 0) (𝓝 0) := by
    have := (hu.continuousOn 0 ⟨mem_ball_self hε,hH.zero⟩)
    rw [inter_comm] at this
    have k := (continuousWithinAt_inter (ball_mem_nhds _ hε)).mp this
    have l : ContinuousWithinAt (fun w => lift3 w (u w)) H 0 :=
      ((continuousWithinAt_fst.smul continuousWithinAt_const).add (continuousWithinAt_snd.smul continuousWithinAt_const)).add
        (k.smul continuousWithinAt_const)
    have := l.tendsto
    rwa [u₀,lift3_zero] at this
  have tF : Tendsto (fun w => Θ (lift3 w (u w))) (𝓝[H] 0) (𝓝 (Θ 0)) := nh.le.trans nhdsWithin_le_nhds
  obtain ⟨δ,hδ,good⟩ := Metric.mem_nhdsWithin_iff.mp (Eventually.and (nhdsWithin_le_nhds (ball_mem_nhds (0:Plane) hε))
    (tc.near.and ((tJ.eventually (ball_mem_nhds _ c.pos)).and (tF.eventually dY))))
  have uδ : ContDiffOn ℝ 2 u (ball 0 δ ∩ H) := hu.mono fun w hw => ⟨(good hw).1,hw.2⟩
  have eq : ∀ w ∈ ball (0:Plane) δ, H ∈ 𝓝 w → ‖Θ (lift3 w (u w))‖ ≠ 1 →
      form (graphCoef (fderiv ℝ u w)) (fderiv ℝ (fderiv ℝ u) w) = graphRight γ (w,u w,fderiv ℝ u w) := by
    intro w hw hw' off
    have g := good ⟨hw,mem_of_mem_nhds hw'⟩
    exact graph_equation c g.2.1 (uδ.contDiffAt (inter_mem (isOpen_ball.mem_nhds hw) hw')) g.2.2.1 fun N => h.minimal _ g.2.1.point off N
  have fin {g : Plane → ℝ} {r : ℝ} (hr : 0 < r) (hg : ContDiffOn ℝ ∞ g (ball 0 r)) (e : EqOn g u (ball 0 r ∩ H)) :
      ∃ g : Plane → ℝ, g 0 = 0 ∧ smoothChart S (fun w => Θ (lift3 w (g w))) H 0 := by
    have g₀ : g 0 = 0 := (e ⟨mem_ball_self hr,hH.zero⟩).trans u₀
    refine ⟨g,g₀,smooth_graph_chart c hH hr hg g₀ ?_⟩
    rw [← nh]
    refine Filter.map_congr ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:Plane) hr),self_mem_nhdsWithin] with w h₁ h₂
    rw [e ⟨h₁,h₂⟩]
  have hH' := hH
  rcases hH' with ⟨rfl,off⟩ | ⟨rfl,on'⟩
  · -- a point off the sphere
    have t : ∀ᶠ w in 𝓝 (0:Plane), ‖Θ (lift3 w (u w))‖ ≠ 1 := by
      rw [nhdsWithin_univ] at tF
      exact tF.norm.eventually_ne off
    obtain ⟨r,hr,k⟩ := Metric.eventually_nhds_iff_ball.mp (t.and (show ∀ᶠ w in 𝓝 (0:Plane), w ∈ ball (0:Plane) δ from ball_mem_nhds _ hδ))
    have ur : ContDiffOn ℝ 2 u (ball 0 r) := uδ.mono fun w hw => ⟨(k w hw).2,mem_univ _⟩
    exact fin hr (graph_smooth (graphRight_smooth c.field) ur fun w hw => eq w (k w hw).2 univ_mem (k w hw).1) fun _ _ => rfl
  · -- a point of the sphere
    obtain ⟨r,hr,k⟩ := Metric.mem_nhdsWithin_iff.mp ((tJ.eventually on').and (nhdsWithin_le_nhds (ball_mem_nhds (0:Plane) hδ)))
    have ur : ContDiffOn ℝ 2 u (halfDisc 0 r) := uδ.mono fun w hw => ⟨(k hw).2,hw.2⟩
    have neu : ∀ w ∈ ball (0:Plane) r, w.1 = 0 → partialIn (halfDisc 0 r) (1,0) u w = 0 := by
      intro w hw w₀
      have m : w ∈ halfDisc 0 r := ⟨hw,w₀.ge⟩
      have q := good ⟨(k m).2,m.2⟩
      have o : ‖Θ (lift3 w (u w))‖ = 1 := (k m).1.1.mpr (by rw [lift3_0]; exact w₀)
      have d : HasFDerivWithinAt u (fderivWithin ℝ u (halfDisc 0 r) w) {w : Plane | 0 ≤ w.1} w := by
        have := (ur.differentiableOn (by norm_num) w m).hasFDerivWithinAt
        refine this.mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw),self_mem_nhdsWithin] with z h₁ h₂ using ⟨h₁,h₂⟩
      exact graph_neumann c q.2.1 q.2.2.2 d q.2.2.1 (h.free _ q.2.1.point o) (rad _ q.2.2.1 o (by rw [lift3_0]; exact w₀))
    have eq' : ∀ w ∈ ball (0:Plane) r, 0 < w.1 →
        form (graphCoef (fderiv ℝ u w)) (fderiv ℝ (fderiv ℝ u) w) = graphRight γ (w,u w,fderiv ℝ u w) := by
      intro w hw p
      have m : w ∈ halfDisc 0 r := ⟨hw,p.le⟩
      refine eq w (k m).2 (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds p) fun z hz => le_of_lt (show 0 < z.1 from hz)) fun o => ?_
      have := (k m).1.1.mp o
      rw [lift3_0] at this
      exact p.ne' this
    obtain ⟨g,hg,e⟩ := neumann_smooth hr (graphRight_smooth c.field) ur neu eq'
    exact fin (by positivity) hg e

/-- **The conformal chart at a point of the surface.** `T` is the derivative of a chart. -/
theorem exists_conf_chart {X : E3} {T : Plane →L[ℝ] E3} (inj : Injective T) (tan : ‖X‖ = 1 → ∀ n, (∀ v, ⟪n,T v⟫ = 0) → ⟪X,n⟫ = 0) :
    ∃ (Θ : E3 → E3) (μ : E3 → ℝ) (γ : E3 → E3) (ρ : ℝ) (H : Set Plane), confChart Θ μ γ ρ ∧ Θ 0 = X ∧
      (∀ v, ⟪fderiv ℝ Θ 0 (EuclideanSpace.single 2 1),T v⟫ = 0) ∧ graphDomain Θ H ∧
      ∀ Y ∈ ball (0:E3) ρ, ‖Θ Y‖ = 1 → Y 0 = 0 → ∃ k : ℝ, k ≠ 0 ∧ ∀ n, ⟪Θ Y,fderiv ℝ Θ Y n⟫ = k*n 0 := by
  obtain ⟨n,n1,hn⟩ := exists_unit_normal T
  by_cases on' : ‖X‖ = 1
  · obtain ⟨L,L₀,L₂⟩ := exists_frame3 on' n1 (tan on' n hn)
    obtain ⟨c,dc⟩ := confChart_sphere.motion 0 L
    have h₀ : (0:E3)+L (sphereChart 0) = X := by rw [zero_add,sphereChart_zero]; exact L₀
    have nm (Y : E3) : ‖(0:E3)+L (sphereChart Y)‖ = ‖sphereChart Y‖ := by rw [zero_add,L.norm_map]
    have small : ∀ᶠ Y in 𝓝 (0:E3), ‖Y‖ < 1/2 := by
      filter_upwards [ball_mem_nhds (0:E3) (by norm_num : (0:ℝ) < 1/2)] with Y hY using mem_ball_zero_iff.mp hY
    refine ⟨_,_,_,_,{w : Plane | 0 ≤ w.1},c,h₀,fun v => ?_,Or.inr ⟨rfl,?_⟩,fun Y hY _ y₀ => ?_⟩
    · rw [dc 0 (mem_ball_self (by norm_num)),sphereChart_fderiv_zero]
      change ⟪L (EuclideanSpace.single 2 1),_⟫ = _
      rw [L₂]; exact hn v
    · filter_upwards [small] with Y hY
      rw [nm]
      have co : Y 0 < 1/2 := ((le_abs_self _).trans (by simpa using PiLp.norm_apply_le Y (0:Fin 3))).trans_lt hY
      have den := sphereChartDenom_pos_of_norm_lt_one Y (by linarith)
      have e := sphereChart_norm_sq_sub_one Y den.ne'
      refine ⟨⟨StackOuter.sphereChart_axis_of co,StackOuter.sphereChart_axis⟩,fun k => ?_,fun k => ?_⟩
      · by_contra neg
        have : 2*Y 0/sphereChartDenom Y < 0 := div_neg_of_neg_of_pos (by linarith [not_le.mp neg]) den
        nlinarith
      · have : 0 ≤ 2*Y 0/sphereChartDenom Y := by positivity
        nlinarith [norm_nonneg (sphereChart Y)]
    · obtain ⟨k,k0,hk⟩ := sphere_radial (by rw [mem_ball_zero_iff] at hY; linarith) y₀
      refine ⟨k,k0,fun m => ?_⟩
      rw [dc Y hY,zero_add,L.inner_map_map]
      exact hk m
  · obtain ⟨a,a1,ha⟩ : ∃ a : E3, ‖a‖ = 1 ∧ ⟪a,n⟫ = 0 := by
      have t0 : T (1,0) ≠ 0 := fun k => by
        have := inj (k.trans (map_zero T).symm)
        exact one_ne_zero (congrArg Prod.fst this)
      refine ⟨‖T (1,0)‖⁻¹ • T (1,0),by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr t0)],?_⟩
      rw [inner_smul_left,real_inner_comm,hn,mul_zero]
    obtain ⟨L,-,L₂⟩ := exists_frame3 a1 n1 ha
    obtain ⟨c,dc⟩ := confChart_id.motion X L
    have h₀ : X+L 0 = X := by rw [map_zero,add_zero]
    have od : ∀ᶠ Y in 𝓝 (0:E3), ‖X+L Y‖ ≠ 1 := by
      have k : Continuous fun Y => ‖X+L Y‖ := by fun_prop
      exact k.continuousAt.eventually_ne (by rw [h₀]; exact on')
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp od
    have c' : confChart (fun Y => X+L Y) (fun _ => 1) (fun _ => 0) (min 1 r) :=
      have s : ball (0:E3) (min 1 r) ⊆ ball 0 1 := ball_subset_ball (min_le_left _ _)
      ⟨lt_min one_pos hr,c.smooth.mono s,fun Y hY => c.factor Y (s hY),fun Y hY => c.conf Y (s hY),fun Y hY => c.second Y (s hY),c.field⟩
    refine ⟨_,_,_,_,univ,c',h₀,fun v => ?_,Or.inl ⟨rfl,fun k => on' (by rw [← h₀]; exact k)⟩,fun Y hY o _ =>
      absurd o (hb Y (ball_subset_ball (min_le_right _ _) hY))⟩
    rw [dc 0 (mem_ball_self one_pos)]
    simp only [fderiv_fun_id,ContinuousLinearMap.id_apply]
    rw [L₂]; exact hn v

/-- **Elliptic regularity at the free boundary** (reg:smoothness). -/
theorem elliptic_regularity : ellipticRegularity := by
  intro S h X hX
  obtain ⟨Φ,D,y,b,rfl⟩ := h.charts X hX
  obtain ⟨Θ,μ,γ,ρ,H,c,h₀,nor,dom,rad⟩ := exists_conf_chart b.inj fun o n hn => h.free _ hX o n (b.normal hn)
  obtain ⟨g,g₀,hg⟩ := regular_point h b c h₀ nor dom rad
  exact ⟨_,_,0,hg,by rw [g₀,lift3_zero]; exact h₀⟩


end SteklovLean.Realization.Assembly
