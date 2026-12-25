module

public import SteklovLean.Realization.Embedding.ParamNormal
public import SteklovLean.Realization.Embedding.SurfaceTube
public import SteklovLean.Realization.Finite.DoublingAuxiliaryGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Auxiliary normal graphs over a surface with a quantitative tube

`surface_graph`: let `M` be a closed set in the exterior of the ball with a continuous unit normal, with charts of constant
`C` at a scale `R ≥ τ/4`, with `|⟨X,N⟩| ≤ (K/τ)(|X|-1)` for its normals and with the tube condition for `K/τ`. Then the
auxiliary normal graph of every `u` with `|u| ≤ cτ`, `|du| ≤ c` is a closed embedding of `M`, it is an immersion of the
same regularity as `u` in the charts of `M`, it lies in the exterior, and it meets the sphere exactly over the points of `M`
on the sphere. The number `c` depends only on `C` and `K`. -/
noncomputable section
open Set Filter Topology Metric Function Asymptotics
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- A surface outside the ball with the tube condition for the constant `K/τ`: the normal map of the
auxiliary metric is injective on the heights `|v| ≤ cτ`. -/
theorem tube_family {K : ℝ} (hK : 0 < K) : ∃ c : ℝ, 0 < c ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ K →
    ∀ {M : Set E} {ν : E → E}, M ⊆ {X | 1 ≤ ‖X‖} → unitNormalOn M ν → surfaceTube (K/τ) M ν →
    InjOn (fun z : E × ℝ => endpoint ((z.1,ν z.1),z.2)) {z | z.1 ∈ M ∧ |z.2| ≤ c*τ} := by
  obtain ⟨c,hc,H⟩ := surface_tube_injective
  refine ⟨c/K,by positivity,fun {τ} ht hK' M ν hM hν tube => ?_⟩
  have h := H (K/τ) ((one_le_div ht).mpr hK') (fun P hP => ⟨hM hP,(hν.2 P hP).1⟩) tube
  have e : c/(K/τ) = c/K*τ := by field_simp
  rwa [e] at h

/-- Near every exterior point there is a smooth flow of the auxiliary geodesic spray which contains the phases of the unit
normals, for times below a universal bound. -/
theorem exterior_flow : ∃ η : ℝ, 0 < η ∧ ∀ X N : E, 1 ≤ ‖X‖ → ‖N‖ = 1 → ∃ (V : Set Phase) (β : Phase × ℝ → Phase),
    auxiliaryFlow η V β ∧ ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) ∧ (X,(Ω X)⁻¹ • N) ∈ V := by
  obtain ⟨η,V,β,hη,hV,sub,smooth,zero,flow⟩ := articleSectionTwoAuxiliaryAmbientGeodesicSpray_gluedCompactPhaseFlow
  have b₁ : ball (0:ℝ) (min η (1/32)) ⊆ ball 0 η := ball_subset_ball (min_le_left _ _)
  have b₂ : ball (0:ℝ) (min η (1/32)) ⊆ ball 0 (1/32) := ball_subset_ball (min_le_right _ _)
  refine ⟨min η (1/32),by positivity,fun X N hX hN => ?_⟩
  have v : ‖(Ω X)⁻¹ • N‖ ≤ 3 := by
    rw [norm_smul,hN,mul_one,Real.norm_of_nonneg (inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos _)).le]
    exact inverse_multiplier_le hX
  rcases le_total ‖X‖ 4 with h | h
  · refine ⟨V,β,⟨by positivity,hV,zero,fun z hz t ht => flow z hz t (b₁ ht)⟩,smooth.mono (prod_mono_right b₁),sub ?_⟩
    simp only [articleSectionTwoAuxiliaryCompactPhaseSet,mem_prod,mem_inter_iff,mem_compl_iff,
      mem_closedBall,mem_ball,dist_zero_right,not_lt]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  · refine ⟨articleSectionTwoAuxiliaryOuterPhaseDomain,articleSectionTwoAuxiliaryAmbientStraightPhaseFlow,
      ⟨by positivity,articleSectionTwoAuxiliaryOuterPhaseDomain_isOpen,fun z _ => ?_,fun z hz t ht =>
        articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_exact_on_outerDomain z hz t (b₂ ht)⟩,
      articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_contDiff.contDiffOn,?_⟩
    · simp [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow]
    · exact ⟨show (13/4:ℝ) < ‖X‖ by linarith,show ‖(Ω X)⁻¹ • N‖ < 3/2*‖X‖ by linarith⟩

/-- The normal map is the flow of the auxiliary unit normal, in the auxiliary height. -/
theorem flow_normal_point {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) {X N : E}
    (hp : (X,(Ω X)⁻¹ • N) ∈ V) {h : ℝ} (hh : |h| < η/2) :
    endpoint ((X,N),(Ω X)⁻¹*h) = (β ((X,(Ω X)⁻¹ • N),h)).1 := by
  have e : endpoint ((X,N),(Ω X)⁻¹*h) = endpoint ((X,(Ω X)⁻¹ • N),h) := by
    have he : ExpEndpoint X N ((Ω X)⁻¹*h) = ExpEndpoint X ((Ω X)⁻¹ • N) h := by
      funext y
      unfold ExpEndpoint
      rw [velocity_eq,velocity_eq,smul_smul,mul_comm]
    let chooseEnd := fun (P : E → Prop) => @dite E (∃ y, P y) (Classical.propDecidable _)
      (fun h => h.choose) (fun _ => X)
    exact congrArg chooseEnd he
  rw [e]
  refine (flow_endpoint (z := ((X,(Ω X)⁻¹ • N),h)) (g := fun s => β ((X,(Ω X)⁻¹ • N),s)) (fl.2.2.1 _ hp) fun t ht => ?_).1
  apply fl.2.2.2 _ hp
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_mul]
  change |h| * |t| < η
  linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg h)]

/-- The auxiliary normal graph of the height `u` over a surface with unit normal `ν`: the endpoint of the geodesic of the
auxiliary metric which starts at `X` in the direction of the auxiliary unit normal `Ω⁻¹ ν` and has the signed length `u X`. -/
def auxNormalGraph (ν : E → E) (u : E → ℝ) (X : E) : E := endpoint ((X,ν X),(Ω X)⁻¹*u X)

/-- In a chart a continuous unit normal is the normalized cross product with a fixed sign. -/
theorem chart_sign {M : Set E} {ν : E → E} (hν : unitNormalOn M ν) {Φ : Plane → E} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) : ∃ s : ℝ, |s| = 1 ∧ ∀ᶠ z in 𝓝[D] y, Φ z ∈ M ∧ ν (Φ z) = s • unitCross (fderiv ℝ Φ z) := by
  have mem : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := by
    have : ∀ᶠ X in map Φ (𝓝[D] y), X ∈ M := by rw [h.nhds]; exact self_mem_nhdsWithin
    exact this
  have sgn : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M ∧ ‖unitCross (fderiv ℝ Φ z)‖ = 1 ∧
      (ν (Φ z) = unitCross (fderiv ℝ Φ z) ∨ ν (Φ z) = -unitCross (fderiv ℝ Φ z)) := by
    filter_upwards [h.nearby,mem] with z c m
    refine ⟨m,unitCross_norm c.inj,unit_normal_sign c.inj (hν.2 _ m).1 fun w => ?_⟩
    rw [real_inner_comm]
    exact c.orthogonal (hν.2 _ m).2 w
  have cn := (chart_normal h.smooth h.inj).1.continuousAt.continuousWithinAt (s := D)
  have cν : ContinuousWithinAt (fun z => ν (Φ z)) D y := by
    have t : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
    exact (hν.1 _ (mem.self_of_nhdsWithin h.mem)).tendsto.comp t
  have ci := (cν.inner (𝕜 := ℝ) cn).tendsto
  obtain ⟨_,n₀,s₀⟩ := sgn.self_of_nhdsWithin h.mem
  have one {z : Plane} (n : ‖unitCross (fderiv ℝ Φ z)‖ = 1) :
      ⟪unitCross (fderiv ℝ Φ z),unitCross (fderiv ℝ Φ z)⟫ = 1 := by rw [real_inner_self_eq_norm_sq,n,one_pow]
  rcases s₀ with s₀ | s₀
  · refine ⟨1,by simp,?_⟩
    rw [s₀,one n₀] at ci
    filter_upwards [sgn,ci.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with z ⟨m,n,a⟩ pos
    refine ⟨m,?_⟩
    rcases a with a | a
    · rw [a,one_smul]
    · rw [a,inner_neg_left,one n] at pos; linarith
  · refine ⟨-1,by simp,?_⟩
    rw [s₀,inner_neg_left,one n₀] at ci
    filter_upwards [sgn,ci.eventually (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with z ⟨m,n,a⟩ pos
    refine ⟨m,?_⟩
    rcases a with a | a
    · rw [a,one n] at pos; linarith
    · rw [a,neg_smul,one_smul]

/-- A map of the set which is differentiable in a chart is differentiable within the set. -/
theorem surfaceChart_descend {M : Set E} {Φ : Plane → E} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y) {G : E → E}
    {G' : Plane →L[ℝ] E} (d : HasFDerivWithinAt (fun z => G (Φ z)) G' D y) :
    ∃ L : E →L[ℝ] E, HasFDerivWithinAt G L M (Φ y) ∧ ∀ v, L (fderiv ℝ Φ y v) = G' v := by
  have dΦ := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨P,hP⟩ := (fderiv ℝ Φ y).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.inj)
  let Q : E →L[ℝ] Plane := LinearMap.toContinuousLinearMap P
  have hQ (v : Plane) : Q (fderiv ℝ Φ y v) = v := LinearMap.congr_fun hP v
  refine ⟨G'.comp Q,?_,fun v => by change G' (Q _) = _; rw [hQ]⟩
  have emb := LinearMap.isClosedEmbedding_of_injective (f := (fderiv ℝ Φ y).toLinearMap) (LinearMap.ker_eq_bot.mpr h.inj)
  have rev : (fun z => z-y) =O[𝓝 y] fun z => Φ z-Φ y := (dΦ.isTheta_sub emb.isInducing).isBigO_symm
  have o : (fun z => G (Φ z)-G (Φ y)-(G'.comp Q) (Φ z-Φ y)) =o[𝓝[D] y] fun z => z-y := by
    have h₁ := ((G'.comp Q).isBigO_comp (fun z => Φ z-Φ y-fderiv ℝ Φ y (z-y)) (𝓝 y)).trans_isLittleO dΦ.isLittleO
    refine (d.isLittleO.sub (h₁.mono nhdsWithin_le_nhds)).congr_left fun z => ?_
    have e : (G'.comp Q) (fderiv ℝ Φ y (z-y)) = G' (z-y) := by change G' (Q _) = _; rw [hQ]
    rw [map_sub (G'.comp Q) (Φ z-Φ y),e]
    abel
  refine HasFDerivWithinAt.of_isLittleO ?_
  rw [← h.nhds,isLittleO_map]
  exact o.trans_isBigO (rev.mono nhdsWithin_le_nhds)

/-- In a chart the auxiliary normal graph is the graph of the chart. -/
theorem auxNormalGraph_chart {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β)
    {M : Set E} {ν : E → E} (hν : unitNormalOn M ν) {Φ : Plane → E} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y)
    (hp : (Φ y,(Ω (Φ y))⁻¹ • ν (Φ y)) ∈ V) {u : E → ℝ} (hu : ∀ X ∈ M, |u X| < η/2) :
    ∃ s : ℝ, |s| = 1 ∧ ν (Φ y) = s • unitCross (fderiv ℝ Φ y) ∧ (fun z => auxNormalGraph ν u (Φ z)) =ᶠ[𝓝[D] y]
      auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) (fun z => u (Φ z)) := by
  obtain ⟨s,hs,sgn⟩ := chart_sign hν h
  refine ⟨s,hs,(sgn.self_of_nhdsWithin h.mem).2,?_⟩
  have cn := (chart_normal h.smooth h.inj).1.continuousAt
  have cΦ := h.smooth.continuousAt
  have cp : ContinuousAt (fun z => ((Φ z,(Ω (Φ z))⁻¹ • s • unitCross (fderiv ℝ Φ z)) : Phase)) y :=
    cΦ.prodMk ((inverse_multiplier_smooth.continuous.continuousAt.comp cΦ).smul (cn.const_smul s))
  rw [(sgn.self_of_nhdsWithin h.mem).2] at hp
  filter_upwards [sgn,(cp.eventually (fl.2.1.mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with z ⟨m,e⟩ v
  unfold auxNormalGraph auxiliaryChartGraph
  rw [e]
  exact flow_normal_point fl v (hu _ m)

/-- A continuous injective map of a closed set which moves the points by at most one is a closed embedding. -/
theorem closedEmbedding_of_near {M : Set E} (hM : IsClosed M) {G : E → E} (cont : ContinuousOn G M) (inj : InjOn G M)
    (near : ∀ X ∈ M, ‖G X-X‖ ≤ 1) : IsClosedEmbedding (fun X : M => G X) := by
  have c : Continuous (fun X : M => G X) := continuousOn_iff_continuous_domRestrict.mp cont
  have t : Tendsto (fun X : M => G X) (cocompact M) (cocompact E) := by
    rw [← cobounded_eq_cocompact (α := E),← tendsto_norm_atTop_iff_cobounded]
    have h₁ : Tendsto (fun X : M => ‖(X:E)‖) (cocompact M) atTop :=
      (tendsto_norm_cocompact_atTop (E := E)).comp hM.isClosedEmbedding_subtypeVal.tendsto_cocompact
    refine tendsto_atTop_mono (fun X => ?_) (tendsto_atTop_add_const_right _ (-1) h₁)
    have h₂ := norm_sub_norm_le (X:E) (G X)
    rw [norm_sub_rev] at h₂
    linarith [near X X.2]
  have pr : IsProperMap (fun X : M => G X) := isProperMap_iff_tendsto_cocompact.mpr ⟨c,t⟩
  exact .of_continuous_injective_isClosedMap c (fun X Y e => Subtype.ext (inj X.2 Y.2 e)) pr.isClosedMap

/-- **Auxiliary normal graphs over a surface with a quantitative tube.** -/
theorem surface_graph {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : ∃ c : ℝ, 0 < c ∧
    ∀ {M : Set E} {R : E → ℝ} {ν : E → E} {τ : ℝ}, 0 < τ → τ ≤ 1 → τ ≤ K → IsClosed M → M ⊆ {X | 1 ≤ ‖X‖} →
      scaledCharts M R C → (∀ X ∈ M, τ/4 ≤ R X) → (∀ X ∈ M, slopeAt M X (K/τ)) → unitNormalOn M ν →
      surfaceTube (K/τ) M ν → ∀ u : E → ℝ,
        (∀ X ∈ M, |u X| ≤ c*τ ∧ ∃ L : E →L[ℝ] ℝ, HasFDerivWithinAt u L M X ∧ ‖L‖ ≤ c) →
        let Γ := auxNormalGraph ν u
        IsClosedEmbedding (fun X : M => Γ X) ∧ (∀ X ∈ M, 1 ≤ ‖Γ X‖ ∧ (‖Γ X‖ = 1 ↔ ‖X‖ = 1)) ∧
        (∀ X ∈ M, ∃ G' : E →L[ℝ] E, HasFDerivWithinAt Γ G' M X ∧
          ∀ v, (∀ N, normalAt M X N → ⟪N,v⟫ = 0) → ‖G' v-v‖ ≤ 1/2*‖v‖) ∧
        ∀ (k : ℕ) (Φ : Plane → E) (D : Set Plane) (y : Plane), surfaceChart M Φ D y → ContDiffAt ℝ (k+1) Φ y →
          ContDiffWithinAt ℝ k (fun z => u (Φ z)) D y → ContDiffWithinAt ℝ k (fun z => Γ (Φ z)) D y := by
  obtain ⟨c₁,hc₁,graph⟩ := scaled_auxiliary_graph hC hK
  obtain ⟨c₂,hc₂,inj⟩ := tube_family hK
  obtain ⟨η,hη,flow⟩ := exterior_flow
  obtain ⟨δ,C₃,hδ,hC₃,disp⟩ := endpoint_displacement
  let c := min (min c₁ (c₂/3)) (min (η/4) (min (δ/3) (1/(3*C₃))))
  have hc : 0 < c := by unfold c; positivity
  have l₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : c ≤ c₂/3 := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : c ≤ η/4 := (min_le_right _ _).trans (min_le_left _ _)
  have l₄ : c ≤ δ/3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l₅ : c ≤ 1/(3*C₃) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c,hc,?_⟩
  intro M R ν τ ht ht1 htK closed ext charts low sl hν tube u hu Γ
  have cτ : c*τ ≤ c := mul_le_of_le_one_right hc.le ht1
  have small (X : E) (hX : X ∈ M) : |u X| ≤ c := (hu X hX).1.trans cτ
  have height (X : E) (hX : X ∈ M) : |(Ω X)⁻¹*u X| ≤ 3*|u X| := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos _))]
    exact mul_le_mul_of_nonneg_right (inverse_multiplier_le (ext hX)) (abs_nonneg _)
  -- the graph in a chart
  have local_ (Φ : Plane → E) (D : Set Plane) (y : Plane) (h : surfaceChart M Φ D y) : ∃ (V : Set Phase)
      (β : Phase × ℝ → Phase) (s : ℝ), auxiliaryFlow η V β ∧ ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) ∧ |s| = 1 ∧
      (Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V ∧ (fun z => Γ (Φ z)) =ᶠ[𝓝[D] y]
        auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) (fun z => u (Φ z)) := by
    have m : Φ y ∈ M := by
      obtain ⟨_,_,sgn⟩ := chart_sign hν h
      exact (sgn.self_of_nhdsWithin h.mem).1
    obtain ⟨V,β,fl,smooth,hp⟩ := flow (Φ y) (ν (Φ y)) (ext m) (hν.2 _ m).1
    obtain ⟨s,hs,e,eq⟩ := auxNormalGraph_chart fl hν h hp (u := u) fun X hX => (small X hX).trans_lt (by linarith)
    exact ⟨V,β,s,fl,smooth,hs,e ▸ hp,eq⟩
  -- the differential and the side of the sphere
  have main (X : E) (hX : X ∈ M) : (∃ G' : E →L[ℝ] E, HasFDerivWithinAt Γ G' M X ∧
      ∀ v, (∀ N, normalAt M X N → ⟪N,v⟫ = 0) → ‖G' v-v‖ ≤ 1/2*‖v‖) ∧ (‖X‖ = 1 → ‖Γ X‖ = 1) ∧ (1 < ‖X‖ → 1 < ‖Γ X‖) := by
    obtain ⟨V,β,fl,smooth,hp⟩ := flow X (ν X) (ext hX) (hν.2 _ hX).1
    obtain ⟨Φ,D,y,ch,e,res⟩ := graph fl smooth ht ht1 (fun X hX => ext hX) charts low sl X hX
    subst e
    obtain ⟨s,hs,e,eq⟩ := auxNormalGraph_chart fl hν ch hp (u := u) fun X hX => (small X hX).trans_lt (by linarith)
    obtain ⟨L,dL,nL⟩ := (hu _ hX).2
    have dΦ := (ch.smooth.differentiableAt (by simp)).hasFDerivAt
    have du : HasFDerivWithinAt (fun z => u (Φ z)) (L.comp (fderiv ℝ Φ y)) D y := by
      have tt : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := ch.nhds.le
      have h₁ := HasFDerivWithinAt.comp y dL (dΦ.hasFDerivWithinAt (s := D ∩ Φ ⁻¹' M)) fun _ h => h.2
      exact h₁.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (tt.eventually self_mem_nhdsWithin))
    obtain ⟨⟨G',dG,_,near⟩,s₁,s₂⟩ := res hs du (e ▸ hp) (fun v => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (nL.trans l₁) (norm_nonneg _))) ((small _ hX).trans_lt (by linarith))
      ((hu _ hX).1.trans (mul_le_mul_of_nonneg_right l₁ ht.le))
    have eqy : Γ (Φ y) = auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) (fun z => u (Φ z)) y :=
      eq.self_of_nhdsWithin ch.mem
    refine ⟨?_,fun h => by rw [eqy]; exact s₁ h,fun h => by rw [eqy]; exact s₂ h⟩
    obtain ⟨Q,dQ,hQ⟩ := surfaceChart_descend ch (dG.congr_of_eventuallyEq eq eqy)
    refine ⟨Q,dQ,fun v hv => ?_⟩
    obtain ⟨w,rfl⟩ := tangent_of_orthogonal ch.inj (unitCross_norm ch.inj) (fun v => by
      rw [real_inner_comm]; exact unitCross_orthogonal _ v)
      (hv _ (ch.normal fun v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v))
    rw [hQ]
    exact near w
  refine ⟨closedEmbedding_of_near closed (fun X hX => (main X hX).1.choose_spec.1.continuousWithinAt) ?_ ?_,
    fun X hX => ?_,fun X hX => (main X hX).1,?_⟩
  · intro X hX Y hY e
    have h {Z : E} (hZ : Z ∈ M) : ((Z,(Ω Z)⁻¹*u Z) : E × ℝ) ∈ {z : E × ℝ | z.1 ∈ M ∧ |z.2| ≤ c₂*τ} := by
      refine ⟨hZ,(height Z hZ).trans ?_⟩
      have h₁ := (hu Z hZ).1
      have h₂ := mul_le_mul_of_nonneg_right l₂ ht.le
      change 3*|u Z| ≤ c₂*τ
      linarith
    exact congrArg Prod.fst (inj ht htK ext hν tube (h hX) (h hY) e)
  · intro X hX
    have h₁ := height X hX
    have h₂ := small X hX
    refine (disp X (ν X) _ (ext hX) (hν.2 _ hX).1 (by linarith)).trans ?_
    calc C₃*|(Ω X)⁻¹*u X| ≤ C₃*(3*(1/(3*C₃))) := mul_le_mul_of_nonneg_left (by linarith) hC₃.le
      _ = 1 := by field_simp
  · obtain ⟨_,s₁,s₂⟩ := main X hX
    rcases (show 1 ≤ ‖X‖ from ext hX).eq_or_lt with h | h
    · exact ⟨(s₁ h.symm).ge,fun _ => h.symm,s₁⟩
    · exact ⟨(s₂ h).le,fun e => absurd e (s₂ h).ne',fun e => absurd e h.ne'⟩
  · intro k Φ D y ch hΦ hk
    obtain ⟨V,β,s,fl,smooth,hs,hp,eq⟩ := local_ Φ D y ch
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ eq (eq.self_of_nhdsWithin ch.mem)
    have m : Φ y ∈ M := by
      obtain ⟨_,_,sgn⟩ := chart_sign hν ch
      exact (sgn.self_of_nhdsWithin ch.mem).1
    have d₁ : ContDiffAt ℝ k (fderiv ℝ Φ) y := hΦ.fderiv_right le_rfl
    have cr : ContDiffAt ℝ k (fun z => crossOf (fderiv ℝ Φ z)) y :=
      (articleAmbientCross_contDiff.of_le (by exact_mod_cast le_top)).contDiffAt.comp y
        ((d₁.clm_apply contDiffAt_const).prodMk (d₁.clm_apply contDiffAt_const))
    have nz := crossOf_ne_zero ch.inj
    have n₁ : ContDiffAt ℝ k (fun z => unitCross (fderiv ℝ Φ z)) y :=
      ((cr.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul cr
    have Φk : ContDiffAt ℝ k Φ y := hΦ.of_le (by exact_mod_cast Nat.le_succ k)
    have om : ContDiffAt ℝ k (fun z => (Ω (Φ z))⁻¹) y :=
      (inverse_multiplier_smooth.of_le (by exact_mod_cast le_top)).contDiffAt.comp y Φk
    have tm : u (Φ y) ∈ ball (0 : ℝ) η := by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact (small _ m).trans_lt (by linarith)
    have hβ : ContDiffAt ℝ k β ((Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)),u (Φ y)) :=
      (smooth.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨hp,tm⟩)).of_le (by exact_mod_cast le_top)
    have ph : ContDiffAt ℝ k (fun z => ((Φ z,(Ω (Φ z))⁻¹ • s • unitCross (fderiv ℝ Φ z)) : Phase)) y :=
      Φk.prodMk (om.smul (n₁.const_smul s))
    exact contDiffAt_fst.comp_contDiffWithinAt y (hβ.comp_contDiffWithinAt y (ph.contDiffWithinAt.prodMk hk))

end SteklovLean.Realization.Embedding
