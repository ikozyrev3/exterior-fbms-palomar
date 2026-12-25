module

public import SteklovLean.Realization.Finite.AnnulusParameterVariation
public import SteklovLean.Realization.Finite.BoundaryCriticalUniformJets
public import SteklovLean.Realization.Finite.DoublingCoordinateAsymptotics

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The middle graph over the physical horizontal chart is smooth of infinite order on one
ball for the whole critical branch. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
private abbrev Plane := ℝ × ℝ

/-- The marked chart is smooth away from the antipode of the mark. -/
theorem verticalParam_smooth {c θ t φ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (h : annulusPosition c t φ + annulusPosition c (Real.artanh c) θ ≠ 0) :
    ContDiffAt ℝ ∞ (articleAnnulusVerticalParam c θ) (t,φ) := by
  have hm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => annulusPosition c q.1 q.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop
  have hf : ContDiff ℝ ∞ (fun X : ExteriorAmbient => (articleAnnulusHalfCenterFrame c θ 0).symm X) :=
    (articleAnnulusHalfCenterFrame c θ 0).symm.toAffineIsometry.toContinuousAffineMap.contDiff
  have he : (articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c t φ) +
      sphereChartXAxis ≠ 0 := by
    rw [← articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0]
    intro hh
    apply h
    have h1 : (articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c t φ) =
        -(articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c (Real.artanh c) θ) :=
      eq_neg_of_add_eq_zero_left hh
    have h2 : (articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c t φ) =
        (articleAnnulusHalfCenterFrame c θ 0).symm (-annulusPosition c (Real.artanh c) θ) := by
      let e := (articleAnnulusHalfCenterFrame c θ 0).symm
      have e0 : e 0 = 0 := by
        have h0 := articleAnnulusHalfCenterFrame_norm c θ 0 (e 0)
        rw [show articleAnnulusHalfCenterFrame c θ 0 (e 0) = 0 from
          (articleAnnulusHalfCenterFrame c θ 0).apply_symm_apply 0,norm_zero] at h0
        exact norm_eq_zero.mp h0.symm
      have el (X : ExteriorAmbient) : e X = e.linearIsometryEquiv X := by
        have h := e.map_vadd 0 X
        rw [e0] at h
        simpa using h
      rw [h1]
      change -e _ = e _
      rw [el,el,map_neg]
    rw [(articleAnnulusHalfCenterFrame c θ 0).symm.injective h2,neg_add_cancel]
  exact articleAnnulusVerticalCoordinates_contDiff.contDiffAt.comp _
    (((sphereChartInverse_contDiffAt_of_not_southPole _ he).of_le (by simp)).comp
      (t,φ) (hf.contDiffAt.comp _ hm.contDiffAt))

theorem position_continuousAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t φ : ℝ) :
    ContinuousAt (fun z : ℝ × Plane => annulusPosition z.1 z.2.1 z.2.2) (c,(t,φ)) := by
  have hart : ContinuousAt (fun z : ℝ × Plane => Real.artanh z.1) (c,(t,φ)) :=
    ContinuousAt.comp (g := Real.artanh) (f := fun z : ℝ × Plane => z.1)
      (article_artanh_hasDerivAt hc hc1).continuousAt continuousAt_fst
  have h : ContinuousAt (fun z : ℝ × Plane => (annulusPosition z.1 z.2.1 z.2.2).ofLp) (c,(t,φ)) := by
    apply continuousAt_pi.2
    intro i
    fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight,neckScale] <;>
      fun_prop
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp h

/-- One ball of smoothness of the native chart for all marks and all parameters. -/
theorem nativeChart_smooth_uniform : ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 1/2 ≤ c → c ≤ 4/5 → ∀ φ : Real.Angle,
    ∀ w ∈ ball (0 : Plane) ε, ContDiffAt ℝ ∞ (nativeBoundaryHorizontal c φ.toReal) w ∧
      ContDiffAt ℝ ∞ (nativeBoundaryChartHeight c φ.toReal) w := by
  let Q : (ℝ × ℝ) × Plane → ExteriorAmbient := fun z =>
    annulusPosition z.1.1 (Real.artanh z.1.1+z.2.1) (z.1.2+z.2.2) +
      annulusPosition z.1.1 (Real.artanh z.1.1) z.1.2
  let K : Set ((ℝ × ℝ) × Plane) := (Icc (1/2) (4/5) ×ˢ Icc (-Real.pi) Real.pi) ×ˢ {(0 : Plane)}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
  have sub : K ⊆ interior {z | Q z ≠ 0} := by
    rintro ⟨⟨c,θ⟩,w⟩ ⟨⟨h1,_⟩,h3⟩
    obtain rfl : w = 0 := h3
    have hc : 0 < c := by linarith [h1.1]
    have hc1 : c < 1 := by linarith [h1.2]
    have P (t φ : ℝ) := position_continuousAt hc hc1 t φ
    have ha : ContinuousAt (fun z : (ℝ × ℝ) × Plane => Real.artanh z.1.1) ((c,θ),0) :=
      ContinuousAt.comp (g := Real.artanh) (f := fun z : (ℝ × ℝ) × Plane => z.1.1)
        (article_artanh_hasDerivAt (by linarith) hc1).continuousAt (by fun_prop)
    have q1 : ContinuousAt (fun z : (ℝ × ℝ) × Plane =>
        annulusPosition z.1.1 (Real.artanh z.1.1+z.2.1) (z.1.2+z.2.2)) ((c,θ),0) :=
      ContinuousAt.comp (g := fun z : ℝ × Plane => annulusPosition z.1 z.2.1 z.2.2)
        (f := fun z : (ℝ × ℝ) × Plane => (z.1.1,(Real.artanh z.1.1+z.2.1,z.1.2+z.2.2)))
        (P _ _) (by fun_prop)
    have q2 : ContinuousAt (fun z : (ℝ × ℝ) × Plane =>
        annulusPosition z.1.1 (Real.artanh z.1.1) z.1.2) ((c,θ),0) :=
      ContinuousAt.comp (g := fun z : ℝ × Plane => annulusPosition z.1 z.2.1 z.2.2)
        (f := fun z : (ℝ × ℝ) × Plane => (z.1.1,(Real.artanh z.1.1,z.1.2)))
        (P _ _) (by fun_prop)
    have h0 : Q ((c,θ),0) ≠ 0 := by
      have h := annulusPosition_norm_ge_one_of_boundary hc hc1 le_rfl (θ := θ)
      change annulusPosition c (Real.artanh c+0) (θ+0) + annulusPosition c (Real.artanh c) θ ≠ 0
      rw [add_zero,add_zero,← two_smul ℝ]
      refine smul_ne_zero two_ne_zero fun e => ?_
      rw [e,norm_zero] at h
      linarith
    exact mem_interior_iff_mem_nhds.mpr ((q1.add q2).eventually_ne h0)
  obtain ⟨ε,hε,H⟩ := hK.exists_thickening_subset_open isOpen_interior sub
  refine ⟨ε,hε,fun c h1 h2 φ w hw => ?_⟩
  have hφ := abs_le.mp (Real.Angle.abs_toReal_le_pi φ)
  have h : Q ((c,φ.toReal),w) ≠ 0 := by
    refine interior_subset (H (mem_thickening_iff.mpr ⟨((c,φ.toReal),0),⟨⟨⟨h1,h2⟩,hφ⟩,rfl⟩,?_⟩))
    simpa [Prod.dist_eq,hε] using hw
  have hs := verticalParam_smooth (by linarith) (by linarith) h
  have hm : ContDiffAt ℝ ∞ (fun w : Plane => (Real.artanh c+w.1,φ.toReal+w.2)) w := by fun_prop
  have h3 := ContDiffAt.comp (g := articleAnnulusVerticalParam c φ.toReal)
    (f := fun w : Plane => (Real.artanh c+w.1,φ.toReal+w.2)) w hs hm
  exact ⟨h3.fst,h3.snd⟩

/-- A graph over a perturbation of the identity inherits its smoothness. -/
theorem graph_smooth_of_lipschitz {c ε : ℝ} (hc : 0 < c) {L : Plane → Plane} {h B : Plane → ℝ}
    (hL : ∀ w ∈ ball (0 : Plane) ε, ContDiffAt ℝ ∞ L w)
    (hh : ∀ w ∈ ball (0 : Plane) ε, ContDiffAt ℝ ∞ h w)
    (hD : LipschitzOnWith (1/2 : ℝ≥0) (fun w => c⁻¹ • L w-w) (ball 0 ε)) {x : Plane}
    (hx : 4*‖x‖ < ε)
    (hB : ∀ᶠ y in 𝓝 x, ∃ w : Plane, ‖w‖ ≤ 4*‖y‖ ∧ L w = y ∧ h w = B y) : ContDiffAt ℝ ∞ B x := by
  let D : Plane → Plane := fun w => c⁻¹ • L w-w
  have inj : InjOn L (ball 0 ε) := by
    intro u hu v hv e
    have h1 := hD.dist_le_mul u hu v hv
    have h2 : D u-D v = -(u-v) := by
      change (c⁻¹ • L u-u)-(c⁻¹ • L v-v) = _
      rw [e]
      abel
    rw [dist_eq_norm] at h1
    change ‖D u-D v‖ ≤ _ at h1
    rw [h2,norm_neg,dist_eq_norm] at h1
    have h3 : ‖u-v‖ ≤ (1/2:ℝ)*‖u-v‖ := by simpa using h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))
  obtain ⟨w,hw,e,_⟩ := hB.self_of_nhds
  have hwε : w ∈ ball (0 : Plane) ε := by rw [mem_ball,dist_zero_right]; linarith
  have nb : ball (0 : Plane) ε ∈ 𝓝 w := isOpen_ball.mem_nhds hwε
  have dL := ((hL w hwε).differentiableAt (by simp)).hasFDerivAt
  have dD : HasFDerivAt D (c⁻¹ • fderiv ℝ L w-ContinuousLinearMap.id ℝ Plane) w :=
    (dL.const_smul c⁻¹).sub (hasFDerivAt_id w)
  have bD := dD.le_of_lipschitzOn nb hD
  have hi : Function.Injective (fderiv ℝ L w) := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have h1 := (c⁻¹ • fderiv ℝ L w-ContinuousLinearMap.id ℝ Plane).le_of_opNorm_le bD v
    have h2 : (c⁻¹ • fderiv ℝ L w-ContinuousLinearMap.id ℝ Plane) v = -v := by simp [hv]
    rw [h2,norm_neg] at h1
    have h3 : ‖v‖ ≤ (1/2:ℝ)*‖v‖ := by simpa using h1
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  let T : Plane ≃L[ℝ] Plane := (LinearEquiv.ofInjectiveEndo (fderiv ℝ L w).toLinearMap hi).toContinuousLinearEquiv
  have dT : HasFDerivAt L (T : Plane →L[ℝ] Plane) w := by
    convert dL using 1
    ext <;> rfl
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := (hL w hwε).localInverse dT hn
  have hg : ContDiffAt ℝ ∞ g x := by rw [← e]; exact (hL w hwε).to_localInverse dT hn
  have g0 : g x = w := by
    rw [← e]
    exact (hL w hwε).localInverse_apply_image dT hn
  have gr : ∀ᶠ y in 𝓝 x, L (g y) = y := by
    rw [← e]
    exact ((hL w hwε).hasStrictFDerivAt' dT hn).eventually_right_inverse
  have hgε : ∀ᶠ y in 𝓝 x, g y ∈ ball (0 : Plane) ε :=
    hg.continuousAt.eventually (by rw [g0]; exact nb)
  have hy : ∀ᶠ y : Plane in 𝓝 x, 4*‖y‖ < ε :=
    (continuous_const.mul continuous_norm).continuousAt.eventually_lt_const hx
  have key : ContDiffAt ℝ ∞ (h ∘ g) x := ContDiffAt.comp x (by rw [g0]; exact hh w hwε) hg
  apply key.congr_of_eventuallyEq
  filter_upwards [hB,gr,hgε,hy] with y ⟨v,h1,h2,h3⟩ h4 h5 h6
  have : v = g y := inj (by rw [mem_ball,dist_zero_right]; linarith) h5 (h2.trans h4.symm)
  rw [← h3,this]
  rfl

/-- Any middle graph over the marked horizontal chart is smooth on one common ball. -/
theorem criticalBranch_middle_smooth : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
    let c := realizationCriticalParameter d
    ∀ (B : Plane → ℝ) (x : Plane), ‖x‖ < δ →
      (∀ᶠ y in 𝓝 x, ∃ w : Plane, ‖w‖ ≤ 4*‖y‖ ∧ nativeBoundaryHorizontal c φ.toReal w = y ∧
        nativeBoundaryChartHeight c φ.toReal w = B y) → ContDiffAt ℝ ∞ B x := by
  obtain ⟨ε₁,h₁,H⟩ := nativeChart_smooth_uniform
  obtain ⟨ε₂,h₂,D⟩ := criticalBranch_native_normalized_displacement 0
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min h₁ h₂
  refine ⟨ε/4,by positivity,?_⟩
  intro d hd hd1 φ c B x hx hB
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  have hc1 : c ≤ 4/5 := by
    have h : c^2 = (1-d)/2 := by
      unfold c realizationCriticalParameter
      rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
    nlinarith
  have s₁ : ball (0 : Plane) ε ⊆ ball 0 ε₁ := ball_subset_ball (min_le_left _ _)
  have s₂ : ball (0 : Plane) ε ⊆ ball 0 ε₂ := ball_subset_ball (min_le_right _ _)
  exact graph_smooth_of_lipschitz (by linarith)
    (fun w hw => (H c hc hc1 φ w (s₁ hw)).1) (fun w hw => (H c hc hc1 φ w (s₁ hw)).2)
    ((D d hd hd1 φ).2.1.mono s₂) (by linarith) hB

end SteklovLean.Realization.Finite.BridgeScale
