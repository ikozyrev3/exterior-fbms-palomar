module

public import SteklovLean.Realization.Finite.ArticleCompactUnitPhaseSprayFlow

@[expose] public section

/-!
# The auxiliary geodesic flow is uniformly close to the identity for small times

There are constants `c, C > 0` such that every smooth local flow of the geodesic spray of the auxiliary metric satisfies
`‖D_zβ(z,t)-1‖ ≤ C|t|` and `‖β(z,t)-z‖ ≤ C|t|` for `|t| ≤ c`, at all phases `z = (x,v)` with `|x| ≥ 1` and `|v| ≤ 3`
(`uniform_flow`). The constants depend neither on the flow nor on a surface.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- A `C¹` map of `(z,t)` is Lipschitz in `t`, uniformly for `z` in a compact set. -/
theorem time_lipschitz {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V K : Set E} {η : ℝ} (hη : 0 < η) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) {H : E × ℝ → W}
    (hH : ContDiffOn ℝ 1 H (V ×ˢ ball (0 : ℝ) η)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ t : ℝ, |t| ≤ η/2 → ‖H (z,t)-H (z,0)‖ ≤ C*|t| := by
  have op : IsOpen (V ×ˢ ball (0 : ℝ) η) := hV.prod isOpen_ball
  have sub : K ×ˢ closedBall (0 : ℝ) (η/2) ⊆ V ×ˢ ball (0 : ℝ) η :=
    prod_mono hKV (closedBall_subset_ball (by linarith))
  have ct : ContinuousOn (fun x => fderiv ℝ H x (0,1)) (K ×ˢ closedBall (0 : ℝ) (η/2)) :=
    ((hH.continuousOn_fderiv_of_isOpen op le_rfl).clm_apply continuousOn_const).mono sub
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0 : ℝ) (η/2))).exists_bound_of_continuousOn ct
  refine ⟨max C 1,by positivity,fun z hz t ht => ?_⟩
  have d (s : ℝ) (hs : s ∈ closedBall (0 : ℝ) (η/2)) :
      HasDerivWithinAt (fun s => H (z,s)) (fderiv ℝ H (z,s) (0,1)) (closedBall (0 : ℝ) (η/2)) s := by
    have h₁ : HasFDerivAt H (fderiv ℝ H (z,s)) (z,s) :=
      ((hH.contDiffAt (op.mem_nhds (sub ⟨hz,hs⟩))).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasDerivAt (fun s : ℝ => (z,s)) ((0 : E),(1 : ℝ)) s := (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
    exact (h₁.comp_hasDerivAt s h₂).hasDerivWithinAt
  have := (convex_closedBall (0 : ℝ) (η/2)).norm_image_sub_le_of_norm_hasDerivWithin_le d
    (fun s hs => (hC (z,s) ⟨hz,hs⟩).trans (le_max_left C 1)) (mem_closedBall_self (by linarith))
    (show t ∈ closedBall (0 : ℝ) (η/2) by rwa [mem_closedBall,Real.dist_eq,sub_zero])
  simpa only [sub_zero,Real.norm_eq_abs] using this

/-- A smooth family of maps which is the identity at time zero is close to it in `C¹`, uniformly on compact sets. -/
theorem near_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V K : Set E} {η : ℝ} (hη : 0 < η)
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) {β : E × ℝ → E} (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (h0 : ∀ z ∈ V, β (z,0) = z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ t : ℝ, |t| ≤ η/2 →
      ‖fderiv ℝ (fun q => β (q,t)) z-ContinuousLinearMap.id ℝ E‖ ≤ C*|t| ∧ ‖β (z,t)-z‖ ≤ C*|t| := by
  have op : IsOpen (V ×ˢ ball (0 : ℝ) η) := hV.prod isOpen_ball
  let G : E × ℝ → E →L[ℝ] E := fun x => (fderiv ℝ β x).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hG : ContDiffOn ℝ 1 G (V ×ˢ ball (0 : ℝ) η) :=
    (hβ.fderiv_of_isOpen op (by norm_num)).clm_comp contDiffOn_const
  have eG {z : E} (hz : z ∈ V) {t : ℝ} (ht : |t| < η) : fderiv ℝ (fun q => β (q,t)) z = G (z,t) := by
    have m : (z,t) ∈ V ×ˢ ball (0 : ℝ) η := ⟨hz,by rwa [mem_ball,Real.dist_eq,sub_zero]⟩
    have h₁ : HasFDerivAt β (fderiv ℝ β (z,t)) (z,t) :=
      ((hβ.contDiffAt (op.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
    exact (h₁.comp z (hasFDerivAt_prodMk_left z t)).fderiv
  obtain ⟨C₁,hC₁,b₁⟩ := time_lipschitz hη hV hK hKV hG
  obtain ⟨C₂,hC₂,b₂⟩ := time_lipschitz hη hV hK hKV (hβ.of_le (by simp))
  refine ⟨max C₁ C₂,by positivity,fun z hz t ht => ⟨?_,?_⟩⟩
  · have e : G (z,0) = ContinuousLinearMap.id ℝ E := by
      rw [← eG (hKV hz) (by simpa using hη)]
      have : (fun q => β (q,0)) =ᶠ[𝓝 z] id := by
        filter_upwards [hV.mem_nhds (hKV hz)] with q hq using h0 q hq
      rw [this.fderiv_eq]
      exact fderiv_id
    rw [eG (hKV hz) (by linarith),← e]
    exact (b₁ z hz t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t))
  · have := b₂ z hz t ht
    rw [h0 z (hKV hz)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg t))

/-- `β` is a local flow of the geodesic spray of the auxiliary metric on `V`, for times `|t| < η`. -/
def auxiliaryFlow (η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase) : Prop :=
  0 < η ∧ IsOpen V ∧ (∀ z ∈ V, β (z,0) = z) ∧ ∀ z ∈ V, ∀ t ∈ ball (0 : ℝ) η,
    (β (z,t)).1 ≠ 0 ∧ HasDerivAt (fun s => β (z,s)) (articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z,t))) t

/-- Two local flows agree near a common phase. -/
theorem auxiliaryFlow.agree {η η' : ℝ} {V V' : Set Phase} {β β' : Phase × ℝ → Phase} (h : auxiliaryFlow η V β)
    (h' : auxiliaryFlow η' V' β') {z : Phase} (hz : z ∈ V) (hz' : z ∈ V') {t : ℝ} (ht : |t| < η) (ht' : |t| < η') :
    (fun q => β (q,t)) =ᶠ[𝓝 z] fun q => β' (q,t) := by
  filter_upwards [h.2.1.mem_nhds hz,h'.2.1.mem_nhds hz'] with q hq hq'
  have sub {s : ℝ} (hs : s ∈ ball (0 : ℝ) (min η η')) : s ∈ ball (0 : ℝ) η ∧ s ∈ ball (0 : ℝ) η' :=
    ⟨ball_subset_ball (min_le_left _ _) hs,ball_subset_ball (min_le_right _ _) hs⟩
  exact articleSectionTwoAuxiliaryAmbientGeodesicSpray_solution_eq_on_interval (min η η') (lt_min h.1 h'.1) q
    (fun s hs => (h.2.2.2 q hq s (sub hs).1).1) (fun s hs => (h.2.2.2 q hq s (sub hs).1).2)
    (fun s hs => (h'.2.2.2 q hq' s (sub hs).2).2) (h.2.2.1 q hq) (h'.2.2.1 q hq') t
    (by rw [mem_ball,Real.dist_eq,sub_zero]; exact lt_min ht ht')

/-- **The auxiliary geodesic flow is uniformly close to the identity**, with constants independent of the flow. -/
theorem uniform_flow : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ∀ z ∈ V, 1 ≤ ‖z.1‖ → ‖z.2‖ ≤ 3 → ∀ t : ℝ, |t| < η → |t| ≤ c →
      ‖fderiv ℝ (fun q => β (q,t)) z-ContinuousLinearMap.id ℝ Phase‖ ≤ C*|t| ∧ ‖β (z,t)-z‖ ≤ C*|t| := by
  obtain ⟨η₀,V₀,β₀,hη₀,hV₀,sub,smooth,zero,flow⟩ := articleSectionTwoAuxiliaryAmbientGeodesicSpray_gluedCompactPhaseFlow
  have cpt : IsCompact articleSectionTwoAuxiliaryCompactPhaseSet :=
    ((isCompact_closedBall (0 : ExteriorAmbient) 5).inter_right isOpen_ball.isClosed_compl).prod
      (isCompact_closedBall (0 : ExteriorAmbient) 5)
  obtain ⟨C₀,hC₀,near⟩ := near_identity hη₀ hV₀ cpt sub smooth zero
  have F₀ : auxiliaryFlow η₀ V₀ β₀ := ⟨hη₀,hV₀,zero,flow⟩
  have F₁ : auxiliaryFlow (1/32) articleSectionTwoAuxiliaryOuterPhaseDomain
      articleSectionTwoAuxiliaryAmbientStraightPhaseFlow :=
    ⟨by norm_num,articleSectionTwoAuxiliaryOuterPhaseDomain_isOpen,
      fun z _ => by simp [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow],
      articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_exact_on_outerDomain⟩
  refine ⟨min (η₀/2) (1/64),max C₀ 3,by positivity,by positivity,?_⟩
  intro η V β F z hz h₁ h₂ t ht htc
  obtain ⟨t₁,t₂⟩ := le_min_iff.mp htc
  rcases le_total ‖z.1‖ 5 with le | ge
  · have mem : z ∈ articleSectionTwoAuxiliaryCompactPhaseSet := by
      refine ⟨⟨by simpa using le,?_⟩,by simpa using h₂.trans (by norm_num)⟩
      simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
      linarith
    have e := F.agree F₀ hz (sub mem) ht (by linarith)
    obtain ⟨n₁,n₂⟩ := near z mem t t₁
    have m := mul_le_mul_of_nonneg_right (le_max_left C₀ 3) (abs_nonneg t)
    have e₀ : β (z,t) = β₀ (z,t) := e.self_of_nhds
    rw [e.fderiv_eq,e₀]
    exact ⟨n₁.trans m,n₂.trans m⟩
  · have mem : z ∈ articleSectionTwoAuxiliaryOuterPhaseDomain :=
      ⟨show (13/4 : ℝ) < ‖z.1‖ by linarith,show ‖z.2‖ < 3/2*‖z.1‖ by linarith⟩
    have e := F.agree F₁ hz mem ht (by linarith)
    have m := mul_le_mul_of_nonneg_right (le_max_right C₀ 3) (abs_nonneg t)
    let T : Phase →L[ℝ] Phase := (ContinuousLinearMap.inl ℝ ExteriorAmbient ExteriorAmbient).comp
      (ContinuousLinearMap.snd ℝ ExteriorAmbient ExteriorAmbient)
    have eT : (fun q => articleSectionTwoAuxiliaryAmbientStraightPhaseFlow (q,t)) =
        ⇑(ContinuousLinearMap.id ℝ Phase+t • T) := by
      ext q : 1
      simp [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow,T,Prod.ext_iff]
    have hT (q : Phase) : ‖T q‖ = ‖q.2‖ := by simp [T,Prod.norm_def]
    have e₀ : β (z,t) = articleSectionTwoAuxiliaryAmbientStraightPhaseFlow (z,t) := e.self_of_nhds
    rw [e.fderiv_eq,e₀]
    refine ⟨?_,?_⟩
    · rw [eT,ContinuousLinearMap.fderiv,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      have : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun q => by rw [hT,one_mul]; exact norm_snd_le q
      refine le_trans ?_ m
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (this.trans (by norm_num)) (abs_nonneg t)
    · have := congrFun eT z
      change ‖articleSectionTwoAuxiliaryAmbientStraightPhaseFlow (z,t)-z‖ ≤ _
      rw [this]
      change ‖z+t • T z-z‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hT,mul_comm]
      exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg t)).trans m

end SteklovLean.Realization.Finite.FreeBoundary
