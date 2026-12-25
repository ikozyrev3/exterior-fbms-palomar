module

public import SteklovLean.Realization.Flux.CapFlux

@[expose] public section

/-!
# Perturbation of the cap fluxes (lem:flux, last statement)

If the traces of the two graphs on the cut `{r = R}` change by at most `ε` in the scaled `C¹` norm, that is by `ε` in the values
and by `ε/R` in the gradients, then the cap flux changes by at most `C |log τ|² (R ε + a ε/R + ε²/R)`.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
  SteklovLean.Realization.Finite.ScaledHolder
open Steklov.Realization.Analytic (fullCentreVectorGraphFlux)
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "cross" => articleAmbientCross

/-- `g` has continuous first derivatives along the cut and differs there from `f` by at most `ε` in the scaled `C¹` norm. -/
def nearTrace (D : Set Plane) (I : Set ℝ) (R ε : ℝ) (f g : Plane → ℝ) : Prop :=
  ContinuousOn (fun θ => heightJet g D (R • cutNormal θ)) I ∧ ∀ θ ∈ I, DifferentiableWithinAt ℝ g D (R • cutNormal θ) ∧
    |g (R • cutNormal θ)-f (R • cutNormal θ)| ≤ ε ∧
    ‖(heightJet g D (R • cutNormal θ)).2-(heightJet f D (R • cutNormal θ)).2‖ ≤ ε/R

/-- Stability of the flux through the cuts of a half bridge under changes of the two heights. -/
def halfStable (K : E3 → E3) (L : E3 ≃ₗᵢ[ℝ] E3) (T : StackHalfBridge) (ρ R c : ℝ) : Prop :=
  ∀ (g : ℝ → Plane → ℝ) (ε : ℝ), 0 ≤ ε → ε/R ≤ 1/8 → (∀ d, d = 1 ∨ d = -1 → nearTrace halfPlane halfAngles R ε (T.collar ρ d) (g d)) →
    |cutFlux K (fun y => L (chartGraph (g 1) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
      cutFlux K (fun y => L (chartGraph (g (-1)) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)-halfCapFlux K L T ρ R| ≤
      c*(R*ε+T.a*ε/R+ε^2/R)

/-- Stability of the flux through the cuts of a full bridge under changes of the two heights. -/
def fullStable (K : E3 → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (T : FullBridge) (R c : ℝ) : Prop :=
  ∀ (g : ℝ → Plane → ℝ) (ε : ℝ), 0 ≤ ε → (∀ d, d = 1 ∨ d = -1 → nearTrace univ fullAngles R ε (T.f d) (g d)) →
    |cutFlux K (fun y => p+L (flatGraph (g 1) y)) univ R (-Real.pi) Real.pi+
      cutFlux K (fun y => p+L (flatGraph (g (-1)) y)) univ R (-Real.pi) Real.pi-fullCapFlux K p L T R| ≤
      c*(R*ε+T.a*ε/R+ε^2/R)

theorem heightJet_germ {f g : Plane → ℝ} {D : Set Plane} {x : Plane} (h : f =ᶠ[𝓝 x] g) : heightJet f D x = heightJet g D x := by
  unfold heightJet
  rw [(h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h.self_of_nhds,h.self_of_nhds]

theorem halfStable.mono {K : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {T : StackHalfBridge} {ρ R c c' : ℝ} (h : halfStable K L T ρ R c) (hc : c ≤ c')
    (ha : 0 ≤ T.a) (hR : 0 ≤ R) : halfStable K L T ρ R c' := fun g ε h₀ h₁ h₂ =>
  (h g ε h₀ h₁ h₂).trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem fullStable.mono {K : E3 → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {T : FullBridge} {R c c' : ℝ} (h : fullStable K p L T R c) (hc : c ≤ c')
    (ha : 0 ≤ T.a) (hR : 0 ≤ R) : fullStable K p L T R c' := fun g ε h₀ h₁ =>
  (h g ε h₀ h₁).trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem two_changes {x₁ x₂ y₁ y₂ e : ℝ} (h₁ : |x₁-y₁| ≤ e) (h₂ : |x₂-y₂| ≤ e) : |x₁+x₂-(y₁+y₂)| ≤ 2*e := by
  have : x₁+x₂-(y₁+y₂) = (x₁-y₁)+(x₂-y₂) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Perturbation of the cap fluxes, half centre**, uniformly in the data. -/
theorem half_cap_perturb {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {Kf : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3} {h δ α : ℝ} (T : StackHalfBridge) (v : ℂ → ℝ), T.gap = gapPlane v →
    (∀ X, Kf (L X) = L (cross ax X)) → |h| ≤ 4 → ‖ax-vec3 h 0 1‖ ≤ δ → δ ≤ Real.sqrt τ →
    0 < T.a → τ ≤ K*T.a → T.a ≤ K*τ → |T.c| ≤ K*T.a →
    MemScaledHolder (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ)
      (uncurry T.B) →
    scaledHolderNorm (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ)
      (uncurry T.B) ≤ K*articleInitialErrorMatchingRadius τ^2 →
    halfGapEstimate K τ T.a T.c α v →
    ∀ R : ℝ, 2*Real.sqrt τ < R → R ≤ articleInitialErrorMatchingRadius τ →
    (∀ θ ∈ halfAngles, ContDiffAt ℝ 1 (uncurry T.B) (R • cutNormal θ)) →
    halfStable Kf L T (Real.sqrt τ) R (C*|Real.log τ|^2) := by
  obtain ⟨C,hC,pert⟩ := half_perturb
  have A₁ := abs_nonneg (Real.log (5*K))
  have A₂ := abs_nonneg (Real.log (4/K))
  have M1 : 1 ≤ cutConst K := by unfold cutConst; linarith
  have M2 : 2*K ≤ cutConst K := by unfold cutConst; linarith
  have K0 : 0 < K := by linarith
  have M0 : 0 < cutConst K := by linarith
  refine ⟨2*(C*(7*cutConst K)),by positivity,?_⟩
  filter_upwards [log_small (3*cutConst K*K) (show (0:ℝ) < min (1/112) (1/64) by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds] with τ hs hτ hτ1
  intro Kf L ax h δ α T v hgap hKf hh hax hδs ha ha₁ ha₂ hβ mP nP hv R hR₁ hR₂ sP g ε hε hεR near
  have τ0 : 0 < τ := hτ
  have ℓ1 : 1 ≤ |Real.log τ| := by
    have := Real.log_lt_log τ0 hτ1
    rw [Real.log_exp] at this
    rw [abs_of_neg (by linarith)]
    linarith
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr τ0
  have ss : Real.sqrt τ*Real.sqrt τ = τ := Real.mul_self_sqrt τ0.le
  have mr : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  rw [mr] at mP nP hR₂
  have ℓ2 : 1 ≤ |Real.log τ|^2 := one_le_pow₀ ℓ1
  obtain ⟨Λ,hΛ⟩ : ∃ Λ, Λ = cutConst K*|Real.log τ|^2 := ⟨_,rfl⟩
  have Λ1 : 1 ≤ Λ := by rw [hΛ]; exact one_le_mul_of_one_le_of_one_le M1 ℓ2
  have MΛ : cutConst K ≤ Λ := by rw [hΛ]; exact le_mul_of_one_le_right M0.le ℓ2
  have small : 3*(Λ*K)*Real.sqrt τ ≤ min (1/112) (1/64) := le_trans (le_of_eq (by rw [hΛ]; ring)) hs
  obtain ⟨s64,-,-,ΛR,ΛR',Λa,Λa'⟩ := cut_sizes hK s0 ss Λ1 small ha₂ hR₁.le hR₂
  have R0 : 0 < R := by linarith
  have Λ0 : 0 < Λ := by linarith
  have aR0 : 0 < T.a/R := div_pos ha R0
  have hlog : |Real.log (2*R/T.a)| ≤ Λ := by
    refine (log_cut hK τ0 ℓ1 ha ha₁ ha₂ hR₁.le hR₂).trans ?_
    rw [hΛ]
    exact mul_le_mul_of_nonneg_right (by unfold cutConst; linarith) (by positivity)
  have KΛ : 2*K ≤ Λ := M2.trans MΛ
  have β1 : |T.c| ≤ Λ*T.a := hβ.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  have KR : 2*K*R ≤ Λ*R := mul_le_mul_of_nonneg_right KΛ R0.le
  obtain ⟨cb,tb⟩ := ball_trace (D := halfPlane) (I := halfAngles) (R := R) (by norm_num) mP nP R0.le hR₂
    fun θ hθ => ⟨sP θ hθ,halfPlane_unique _ (cut_mem R0.le hθ)⟩
  obtain ⟨cv,tv⟩ := half_gap_trace K0.le τ0 ha hv hR₁.le (by linarith) (by linarith)
  have nb (θ) (hθ : θ ∈ halfAngles) : ‖heightJet (uncurry T.B) halfPlane (R • cutNormal θ)‖ ≤ Λ*R := by
    obtain ⟨b₀,b₁⟩ := tb θ hθ
    have e₁ : K*(5/2*Real.sqrt τ) ≤ 2*K*R := by
      have := mul_le_mul_of_nonneg_left hR₁.le K0.le
      have : 0 ≤ K*Real.sqrt τ := by positivity
      linarith
    have e₂ : K*(5/2*Real.sqrt τ)^2 ≤ K*(5/2*Real.sqrt τ) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) (by linarith) two_ne_zero) K0.le
    exact norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs]; linarith,by linarith⟩
  have aa : T.a ≤ T.a/R := by
    rw [le_div_iff₀ R0]
    exact mul_le_of_le_one_right ha.le (by linarith)
  have nw (θ) (hθ : θ ∈ halfAngles) : ‖heightJet (gapPlane v) halfPlane (R • cutNormal θ)‖ ≤ 7*(Λ*(T.a/R)) := by
    set w := heightJet (gapPlane v) halfPlane (R • cutNormal θ)
    have q : K*|Real.log τ|^2 ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have n₁ : ‖w-(evenPart T.a R θ+oddPart T.c R θ)‖ ≤ Λ*T.a := by
      refine (tv θ hθ).2.trans ?_
      calc K*T.a*|Real.log τ|^2*R = K*|Real.log τ|^2*(T.a*R) := by ring
        _ ≤ Λ*(T.a*1) := mul_le_mul q (mul_le_mul_of_nonneg_left (by linarith) ha.le) (by positivity) Λ0.le
        _ = _ := by ring
    obtain ⟨e₁,e₂⟩ := evenPart_bounds ha R0 (by linarith) Λ1 hlog hθ
    have o : ‖oddPart T.c R θ‖ ≤ Λ*T.a := by
      refine norm_prod_le_iff.mpr ⟨?_,norm_prod_le_iff.mpr ⟨?_,β1⟩⟩
      · change |T.c*(R*Real.sin θ)| ≤ _
        rw [abs_mul,abs_mul,abs_of_pos R0]
        have : R*|Real.sin θ| ≤ 1*1 := mul_le_mul (by linarith) (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
        exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans β1
      · change |(0:ℝ)| ≤ _
        rw [abs_zero]
        positivity
    have z₁ : ‖((0:ℝ),(T.a/R) • cutNormal θ)‖ ≤ T.a/R := by
      rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
      exact e₂
    have t₁ := norm_add_le (w-(evenPart T.a R θ+oddPart T.c R θ)) (evenPart T.a R θ+oddPart T.c R θ)
    rw [sub_add_cancel] at t₁
    have t₂ := norm_add_le (evenPart T.a R θ) (oddPart T.c R θ)
    have t₃ := norm_add_le (evenPart T.a R θ-(0,(T.a/R) • cutNormal θ)) (0,(T.a/R) • cutNormal θ)
    rw [sub_add_cancel] at t₃
    have z₃ : Λ*T.a ≤ Λ*(T.a/R) := mul_le_mul_of_nonneg_left aa Λ0.le
    have z₅ : T.a/R ≤ Λ*(T.a/R) := le_mul_of_one_le_left aR0.le Λ1
    linarith
  have one (d : ℝ) (hd : d = 1 ∨ d = -1) : |cutFlux Kf (fun y => L (chartGraph (g d) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)-
      cutFlux Kf (fun y => L (chartGraph (articlePregluingPlateauGraph d (uncurry T.B) T.gap) y)) halfPlane R
        (-(Real.pi/2)) (Real.pi/2)| ≤ C*(7*Λ*(R+T.a/R)*ε+ε^2/R) := by
    obtain ⟨cg,ng⟩ := near d hd
    have germ (θ : ℝ) := plateau_germ s0 hR₁ (by linarith) (tailHeight T.χ T.a T.k T.c d T.B)
      (articlePregluingPlateauGraph d (uncurry T.B) T.gap) (T.outer d) θ
    have col (θ : ℝ) : heightJet (T.collar (Real.sqrt τ) d) halfPlane (R • cutNormal θ) =
        heightJet (articlePregluingPlateauGraph d (uncurry T.B) T.gap) halfPlane (R • cutNormal θ) := heightJet_germ (germ θ)
    have val (θ : ℝ) : T.collar (Real.sqrt τ) d (R • cutNormal θ) =
        articlePregluingPlateauGraph d (uncurry T.B) T.gap (R • cutNormal θ) := (germ θ).self_of_nhds
    have pj (θ) (hθ : θ ∈ halfAngles) := plateau_jet d ((sP θ hθ).differentiableAt one_ne_zero).differentiableWithinAt
      (tv θ hθ).1 (halfPlane_unique _ (cut_mem R0.le hθ))
    rw [← hgap] at pj cv nw
    have d1 : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    let u : ℝ → ℝ × Plane := fun θ => heightJet (articlePregluingPlateauGraph d (uncurry T.B) T.gap) halfPlane (R • cutNormal θ)
    let e : ℝ → ℝ × Plane := fun θ => heightJet (g d) halfPlane (R • cutNormal θ)-u θ
    have ue (θ : ℝ) : u θ+e θ = heightJet (g d) halfPlane (R • cutNormal θ) := add_sub_cancel _ _
    have cu : ContinuousOn u halfAngles := (cb.add (cv.const_smul d)).congr fun θ hθ => (pj θ hθ).2
    have R1 : R ≤ 7*Λ*(R+T.a/R) := by
      have : R ≤ Λ*R := le_mul_of_one_le_left R0.le Λ1
      have : 0 ≤ Λ*(T.a/R) := by positivity
      linarith
    have main := pert (R := R) (ρ := 7*Λ*(R+T.a/R)) (δ := δ) (h := h) (ε := ε) (ax := ax) (u := u) (e := e) R0 R1
      (by linarith) (by linarith) hε hεR hh hax cu (by simpa only [ue] using cg) fun θ hθ => by
        refine ⟨?_,?_,?_⟩
        · change ‖heightJet _ _ _‖ ≤ _
          rw [(pj θ hθ).2]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul,Real.norm_eq_abs,d1,one_mul]
          have : 0 ≤ Λ*R := by positivity
          linarith [nb θ hθ,nw θ hθ]
        · have := (ng θ hθ).2.1
          rw [val] at this
          exact this
        · have := (ng θ hθ).2.2
          rw [col] at this
          exact this
    simp only [ue] at main
    rw [cutFlux_half hKf (f := g d) fun θ hθ => ⟨(ng θ hθ).1,halfPlane_unique _ (cut_mem R0.le hθ),
        cut_denom R0.le (by linarith) _⟩,
      cutFlux_half hKf (f := articlePregluingPlateauGraph d (uncurry T.B) T.gap) fun θ hθ =>
        ⟨(pj θ hθ).1,halfPlane_unique _ (cut_mem R0.le hθ),cut_denom R0.le (by linarith) _⟩]
    exact main
  rw [halfCapFlux_plateau s0 hR₁ (by linarith)]
  refine (two_changes (one 1 (.inl rfl)) (one (-1) (.inr rfl))).trans ?_
  have q : ε^2/R ≤ 7*Λ*(ε^2/R) := le_mul_of_one_le_left (by positivity) (by linarith)
  calc 2*(C*(7*Λ*(R+T.a/R)*ε+ε^2/R)) ≤ 2*(C*(7*Λ*(R+T.a/R)*ε+7*Λ*(ε^2/R))) := by gcongr
    _ = _ := by rw [hΛ]; ring

/-- **Perturbation of the cap fluxes, full centre**, uniformly in the data. -/
theorem full_cap_perturb {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {α : ℝ} {P v : Plane → ℝ} (T : FullBridge) (k : E2), ‖k‖ ≤ 1 →
    0 < T.a → |T.b|+|T.c| ≤ K*T.a →
    MemScaledHolder (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ) P →
    scaledHolderNorm (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ) P ≤
      K*articleInitialErrorMatchingRadius τ^2 →
    fullGapEstimate K τ T.a T.b T.c α v →
    ∀ R : ℝ, 2*Real.sqrt τ < R → R ≤ articleInitialErrorMatchingRadius τ →
    (∀ θ ∈ fullAngles, ContDiffAt ℝ 1 P (R • cutNormal θ)) →
    (∀ d θ, T.f d =ᶠ[𝓝 (R • cutNormal θ)] articlePregluingPlateauGraph d P v) →
    fullStable (tangentTranslation L k) p L T R (C*|Real.log τ|^2) := by
  have K0 : 0 < K := by linarith
  have pp := Real.pi_pos
  refine ⟨2*(12*Real.pi*(14*K)),by positivity,?_⟩
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [hs.eventually (eventually_le_nhds (show (0:ℝ) < 1/100 by norm_num)),self_mem_nhdsWithin,
    (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds] with τ small hτ hτ1
  intro p L α P v T k hk ha hbc mP nP hv R hR₁ hR₂ sP germ g ε hε near
  have τ0 : 0 < τ := hτ
  have ℓ1 : 1 ≤ |Real.log τ| := by
    have := Real.log_lt_log τ0 hτ1
    rw [Real.log_exp] at this
    rw [abs_of_neg (by linarith)]
    linarith
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr τ0
  have mr : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  rw [mr] at mP nP hR₂
  have ℓ2 : 1 ≤ |Real.log τ|^2 := one_le_pow₀ ℓ1
  have R0 : 0 < R := by linarith
  obtain ⟨Λ,hΛ⟩ : ∃ Λ, Λ = K*|Real.log τ|^2 := ⟨_,rfl⟩
  have Λ7 : K ≤ Λ := by rw [hΛ]; exact le_mul_of_one_le_right K0.le ℓ2
  have Λ0 : 0 < Λ := by linarith
  have aR0 : 0 < T.a/R := div_pos ha R0
  have aa : T.a ≤ T.a/R := by
    rw [le_div_iff₀ R0]
    exact mul_le_of_le_one_right ha.le (by linarith)
  obtain ⟨cb,tb⟩ := ball_trace (D := univ) (I := fullAngles) (R := R) (by norm_num) mP nP R0.le hR₂
    fun θ hθ => ⟨sP θ hθ,uniqueDiffWithinAt_univ⟩
  obtain ⟨cv,tv⟩ := full_gap_trace K0.le τ0 ha hv hR₁.le (by linarith)
  have gc : Continuous fun p : ℝ × Plane => (!₂[p.2.1,p.2.2] : E2) := by fun_prop
  have cg : ContinuousOn (fun θ => planeGrad P univ (R • cutNormal θ)) fullAngles := gc.comp_continuousOn cb
  have nb (θ) (hθ : θ ∈ fullAngles) : ‖planeGrad P univ (R • cutNormal θ)‖ ≤ 3*(Λ*R) := by
    refine (pair_norm_le (tb θ hθ).2).trans ?_
    have e₁ := mul_le_mul_of_nonneg_left hR₁.le K0.le
    have e₂ : K*R ≤ Λ*R := mul_le_mul_of_nonneg_right Λ7 R0.le
    have : 0 ≤ Λ*R := by positivity
    linarith
  have nv (θ) (hθ : θ ∈ fullAngles) : ‖planeGrad v univ (R • cutNormal θ)‖ ≤ 5*(Λ*(T.a/R)) := by
    have t₀ := (tv θ hθ).2
    have t₁ := norm_add_le (planeGrad v univ (R • cutNormal θ)-((T.a/R) • circleNormal θ+!₂[T.b,T.c]))
      ((T.a/R) • circleNormal θ+!₂[T.b,T.c])
    rw [sub_add_cancel] at t₁
    have t₂ := norm_add_le ((T.a/R) • circleNormal θ) (!₂[T.b,T.c] : E2)
    rw [norm_smul,circleNormal_norm,mul_one,Real.norm_eq_abs,abs_of_pos aR0] at t₂
    have t₃ : ‖(!₂[T.b,T.c] : E2)‖ ≤ 2*(K*T.a) := pair_norm_le (p := (T.b,T.c)) (norm_prod_le_iff.mpr
      ⟨by rw [Real.norm_eq_abs]; linarith [abs_nonneg T.c],by rw [Real.norm_eq_abs]; linarith [abs_nonneg T.b]⟩)
    have z₁ : K*T.a ≤ Λ*(T.a/R) := mul_le_mul Λ7 aa ha.le Λ0.le
    have z₂ : T.a/R ≤ Λ*(T.a/R) := le_mul_of_one_le_left aR0.le (by linarith)
    have z₃ : K*T.a*|Real.log τ|^2*R ≤ Λ*(T.a/R) := by
      calc K*T.a*|Real.log τ|^2*R = Λ*(T.a*R) := by rw [hΛ]; ring
        _ ≤ Λ*(T.a*1) := by gcongr; linarith
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left aa Λ0.le
    linarith
  have one (d : ℝ) (hd : d = 1 ∨ d = -1) :
      |cutFlux (tangentTranslation L k) (fun y => p+L (flatGraph (g d) y)) univ R (-Real.pi) Real.pi-
        cutFlux (tangentTranslation L k) (fun y => p+L (flatGraph (T.f d) y)) univ R (-Real.pi) Real.pi| ≤
        12*Real.pi*(5*Λ*(R+T.a/R)*(2*ε)+(2*ε)^2/R) := by
    obtain ⟨ch,ng⟩ := near d hd
    have d1 : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    have df (θ) (hθ : θ ∈ fullAngles) : DifferentiableAt ℝ (T.f d) (R • cutNormal θ) :=
      (((sP θ hθ).differentiableAt one_ne_zero).add ((tv θ hθ).1.const_mul d)).congr_of_eventuallyEq (germ d θ)
    have fj (θ) (hθ : θ ∈ fullAngles) : planeGrad (T.f d) univ (R • cutNormal θ) =
        planeGrad P univ (R • cutNormal θ)+d • planeGrad v univ (R • cutNormal θ) := by
      rw [← plateau_grad d ((sP θ hθ).differentiableAt one_ne_zero) (tv θ hθ).1]
      unfold planeGrad
      rw [heightJet_germ (germ d θ)]
    let u : ℝ → E2 := fun θ => planeGrad (T.f d) univ (R • cutNormal θ)
    let e : ℝ → E2 := fun θ => planeGrad (g d) univ (R • cutNormal θ)-u θ
    have ue (θ : ℝ) : u θ+e θ = planeGrad (g d) univ (R • cutNormal θ) := add_sub_cancel _ _
    have cu : ContinuousOn u fullAngles := (cg.add (cv.const_smul d)).congr fun θ hθ => fj θ hθ
    have main := full_perturb (R := R) (ρ := 5*Λ*(R+T.a/R)) (ε := 2*ε) (k := k) (u := u) (e := e) R0 (by positivity) hk cu
      (by simp only [ue]; exact gc.comp_continuousOn ch)
      fun θ hθ => by
        constructor
        · change ‖planeGrad _ _ _‖ ≤ _
          rw [fj θ hθ]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul,Real.norm_eq_abs,d1,one_mul]
          have : 0 ≤ Λ*R := by positivity
          linarith [nb θ hθ,nv θ hθ]
        · have h := pair_norm_le (ng θ hθ).2.2
          have : e θ = !₂[((heightJet (g d) univ (R • cutNormal θ)).2-(heightJet (T.f d) univ (R • cutNormal θ)).2).1,
              ((heightJet (g d) univ (R • cutNormal θ)).2-(heightJet (T.f d) univ (R • cutNormal θ)).2).2] := by
            ext i
            fin_cases i <;> rfl
          rw [this]
          exact h.trans (le_of_eq (by ring))
    simp only [ue] at main
    unfold tangentTranslation
    rw [cutFlux_full k (f := g d) fun θ hθ => (ng θ hθ).1.differentiableAt univ_mem,cutFlux_full k (f := T.f d) df]
    exact main
  unfold fullCapFlux
  refine (two_changes (one 1 (.inl rfl)) (one (-1) (.inr rfl))).trans ?_
  have q : 4*(ε^2/R) ≤ 14*Λ*(ε^2/R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have q' : 0 ≤ Λ*((R+T.a/R)*ε) := by positivity
  calc 2*(12*Real.pi*(5*Λ*(R+T.a/R)*(2*ε)+(2*ε)^2/R)) = 2*(12*Real.pi)*(10*(Λ*((R+T.a/R)*ε))+4*(ε^2/R)) := by ring
    _ ≤ 2*(12*Real.pi)*(14*(Λ*((R+T.a/R)*ε))+14*Λ*(ε^2/R)) := by gcongr; norm_num
    _ = _ := by rw [hΛ]; ring

end SteklovLean.Realization.Flux
