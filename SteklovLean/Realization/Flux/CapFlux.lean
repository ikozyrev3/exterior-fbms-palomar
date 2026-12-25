module

public import SteklovLean.Realization.Finite.FullBridgeModel
public import SteklovLean.Realization.Finite.StackCollarChart
public import SteklovLean.Realization.Flux.HalfPair

@[expose] public section

/-!
# The cap fluxes of the bridges (lem:flux)

`halfCapFlux` and `fullCapFlux` are the sums of the fluxes through the two plateau cuts `{r = R}` of a bridge of the
construction, oriented away from the cap. The parametrizations are the collar maps of the constructed bridges.

* `half_cap_flux`: at a half centre of the doubling the flux of `c⁻¹ e₃ × X` is `-2 π a β + O*(a² R + a⁴/R³)`;
* `full_cap_flux`: at a full centre the flux of the translation `k` is `-4 π a ⟨β,k⟩ + O*(a² R + a⁴/R³)`.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
  SteklovLean.Realization.Finite.ScaledHolder
open Steklov.Realization.Analytic (fullCentreVectorGraphFlux)
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The flux depends on the parametrization only near the cut. -/
theorem cutFlux_congr {K : E3 → E3} {Φ Ψ : Plane → E3} {D : Set Plane} {R α β : ℝ} (hαβ : α ≤ β)
    (h : ∀ θ ∈ Icc α β, Φ =ᶠ[𝓝 (R • cutNormal θ)] Ψ) : cutFlux K Φ D R α β = cutFlux K Ψ D R α β := by
  refine integral_congr fun θ hθ => ?_
  rw [uIcc_of_le hαβ] at hθ
  have e := h θ hθ
  unfold cutDensity
  rw [(e.filter_mono nhdsWithin_le_nhds).fderivWithin_eq e.self_of_nhds,e.self_of_nhds]

theorem flatRadius_cut {R : ℝ} (hR : 0 < R) (θ : ℝ) : flatRadius (R • cutNormal θ) = R := flat_cut hR θ

/-- Between the radii `2ρ` and `3ρ` the interpolated height is the plateau. -/
theorem plateau_germ {ρ R : ℝ} (hρ : 0 < ρ) (h₁ : 2*ρ < R) (h₂ : R < 3*ρ) (tail plateau outer : Plane → ℝ) (θ : ℝ) :
    articlePregluingThreeStageInterpolation ρ tail plateau outer =ᶠ[𝓝 (R • cutNormal θ)] plateau := by
  have r := flatRadius_cut (by linarith : 0 < R) θ
  filter_upwards [flatRadius_continuous.continuousAt.eventually_const_lt (show 2*ρ < flatRadius (R • cutNormal θ) by rwa [r]),
    flatRadius_continuous.continuousAt.eventually_lt_const (show flatRadius (R • cutNormal θ) < 3*ρ by rwa [r])] with x a b
  rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _
      (by rw [← flatRadius_sq]; exact pow_le_pow_left₀ (by positivity) a.le 2),
    articlePregluingOuterInterpolation_eq_plateau hρ _ _ _
      (by rw [← flatRadius_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) b.le 2)]

/-! ### Half centres -/

/-- **The flux through the two cuts of a half bridge.** -/
def halfCapFlux (K : E3 → E3) (L : E3 ≃ₗᵢ[ℝ] E3) (T : StackHalfBridge) (ρ R : ℝ) : ℝ :=
  cutFlux K (fun y => L (collarGraph T ρ 1 y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
    cutFlux K (fun y => L (collarGraph T ρ (-1) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)


theorem halfCapFlux_plateau {K : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {T : StackHalfBridge} {ρ R : ℝ} (hρ : 0 < ρ) (h₁ : 2*ρ < R)
    (h₂ : R < 3*ρ) : halfCapFlux K L T ρ R =
      cutFlux K (fun y => L (chartGraph (articlePregluingPlateauGraph 1 (uncurry T.B) T.gap) y)) halfPlane R
        (-(Real.pi/2)) (Real.pi/2)+
      cutFlux K (fun y => L (chartGraph (articlePregluingPlateauGraph (-1) (uncurry T.B) T.gap) y)) halfPlane R
        (-(Real.pi/2)) (Real.pi/2) := by
  unfold halfCapFlux
  have e (d : ℝ) := cutFlux_congr (K := K) (D := halfPlane) (R := R) (α := -(Real.pi/2)) (β := Real.pi/2)
    (Φ := fun y => L (collarGraph T ρ d y))
    (Ψ := fun y => L (chartGraph (articlePregluingPlateauGraph d (uncurry T.B) T.gap) y)) (by linarith [symm_cube])
    fun θ _ => by
      filter_upwards [plateau_germ hρ h₁ h₂ (tailHeight T.χ T.a T.k T.c d T.B)
        (articlePregluingPlateauGraph d (uncurry T.B) T.gap) (T.outer d) θ] with y hy
      change L (sphereChart (articlePregluingVerticalGraphPoint (T.collar ρ d) y)) = _
      have : T.collar ρ d y = articlePregluingPlateauGraph d (uncurry T.B) T.gap y := hy
      rw [graphPoint_eq,this,← graphPoint_eq]
      rfl
  rw [e,e]

theorem critical_slope {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1/2) :
    |Real.sqrt (1-realizationCriticalParameter d^2)/realizationCriticalParameter d| ≤ 4 := by
  have h := realizationCriticalParameter_ge_half hd1
  have s : Real.sqrt (1-realizationCriticalParameter d^2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (realizationCriticalParameter d)])
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by linarith)]
  linarith

/-- **Cap fluxes, half centre of the doubling**, uniformly in the data of the bridge. -/
theorem half_cap_flux {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d ≤ 1/2 →
    ∀ (θ : Real.Angle) (T : StackHalfBridge) (v : ℂ → ℝ) (α : ℝ), T.gap = gapPlane v →
      0 < T.a → τ ≤ K*T.a → T.a ≤ K*τ → |T.c| ≤ K*T.a →
      MemScaledHolder (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ)
        (uncurry T.B) →
      scaledHolderNorm (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ)
        (uncurry T.B) ≤ K*articleInitialErrorMatchingRadius τ^2 →
      halfGapEstimate K τ T.a T.c α v → markedGraph (realizationCriticalParameter d) θ.toReal (Real.sqrt τ) (uncurry T.B) →
      ∀ R : ℝ, 2*Real.sqrt τ < R → R ≤ articleInitialErrorMatchingRadius τ →
        |halfCapFlux (rotationField (realizationCriticalParameter d)) (halfFrame (realizationCriticalParameter d) θ) T
            (Real.sqrt τ) R+2*Real.pi*T.a*T.c| ≤ C*|Real.log τ|^8*(T.a^2*R+T.a^4/R^3) := by
  obtain ⟨C,hC,pair⟩ := half_pair hK
  obtain ⟨ε,hε,even⟩ := base_even
  refine ⟨C,hC,?_⟩
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [pair,hs.eventually (eventually_le_nhds (show 0 < min ε (1/100) by positivity)),self_mem_nhdsWithin]
    with τ pair small hτ d hd hd1 θ T v α hgap ha ha₁ ha₂ hc mB nB hv marks R hR₁ hR₂
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have K0 : 0 < K := by linarith
  have mr : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  have hR₂' : R ≤ 5/2*Real.sqrt τ := hR₂
  have R0 : 0 < R := by linarith
  have c1 := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  have small₁ := small.trans (min_le_left _ _)
  have small₂ := small.trans (min_le_right _ _)
  have nx (θ : ℝ) : ‖R • cutNormal θ‖ ≤ R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos R0]
    exact mul_le_of_le_one_right R0.le (cutNormal_norm θ)
  have sP (φ : ℝ) : ContDiffAt ℝ 1 (uncurry T.B) (R • cutNormal φ) := by
    obtain ⟨-,-,-,-,h⟩ := marks (R • cutNormal φ) ((nx φ).trans (by linarith))
    exact h.of_le (by exact_mod_cast le_top)
  have sym (φ) (hφ : φ ∈ halfAngles) : heightJet (uncurry T.B) halfPlane (R • cutNormal (-φ)) =
      heightMirror (heightJet (uncurry T.B) halfPlane (R • cutNormal φ)) := by
    refine even_trace hφ ?_ ((sP φ).differentiableAt one_ne_zero) R0.le
    filter_upwards [isOpen_ball.mem_nhds (show R • cutNormal φ ∈ ball (0:Plane) (4*Real.sqrt τ) by
      rw [mem_ball_zero_iff]; exact (nx φ).trans_lt (by linarith))] with x hx
    exact even d hd hd1 θ _ _ small₁ marks x (mem_ball_zero_iff.mp hx).le
  obtain ⟨cb,tb⟩ := ball_trace (D := halfPlane) (I := halfAngles) (R := R) (by norm_num) mB nB R0.le hR₂
    fun φ hφ => ⟨sP φ,halfPlane_unique _ (cut_mem R0.le hφ)⟩
  have nb (φ) (hφ : φ ∈ halfAngles) : ‖heightJet (uncurry T.B) halfPlane (R • cutNormal φ)‖ ≤ 2*K*R := by
    obtain ⟨b₀,b₁⟩ := tb φ hφ
    rw [mr] at b₀ b₁
    have e₁ : K*(5/2*Real.sqrt τ) ≤ 2*K*R := by
      have := mul_le_mul_of_nonneg_left hR₁.le K0.le
      have : 0 ≤ K*Real.sqrt τ := by positivity
      linarith
    have e₂ : K*(5/2*Real.sqrt τ)^2 ≤ K*(5/2*Real.sqrt τ) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) (by linarith) two_ne_zero) K0.le
    exact norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs]; linarith,by linarith⟩
  have main := pair (h := Real.sqrt (1-realizationCriticalParameter d^2)/realizationCriticalParameter d) (δ := 0)
    (ax := vec3 (Real.sqrt (1-realizationCriticalParameter d^2)/realizationCriticalParameter d) 0 1)
    (rotation_halfFrame c1.1 c1.2 θ) (critical_slope hd hd1) (by simp) le_rfl s0.le ha ha₁ ha₂ hc mB nB hv hR₁.le hR₂
    (fun φ _ => sP φ) cb fun φ hφ => ⟨nb φ hφ,by simp,sym φ hφ⟩
  have base : cutFlux (rotationField (realizationCriticalParameter d))
      (fun y => halfFrame (realizationCriticalParameter d) θ (chartGraph (uncurry T.B) y)) halfPlane R
      (-(Real.pi/2)) (Real.pi/2) = 0 := by
    rw [cutFlux_half (rotation_halfFrame c1.1 c1.2 θ) (f := uncurry T.B) fun φ hφ =>
      ⟨((sP φ).differentiableAt one_ne_zero).differentiableWithinAt,halfPlane_unique _ (cut_mem R0.le hφ),
        cut_denom R0.le (by linarith) _⟩,half_base_symm sym,mul_zero]
  rw [base,mul_zero,sub_zero,zero_mul,zero_div,add_zero] at main
  rw [halfCapFlux_plateau s0 hR₁ (by linarith),hgap]
  exact main

/-! ### Full centres -/

/-- **The flux through the two cuts of a full bridge**, with centre `p` and tangent frame `L`. -/
def fullCapFlux (K : E3 → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (T : FullBridge) (R : ℝ) : ℝ :=
  cutFlux K (fun y => p+L (flatGraph (T.f 1) y)) univ R (-Real.pi) Real.pi+
    cutFlux K (fun y => p+L (flatGraph (T.f (-1)) y)) univ R (-Real.pi) Real.pi

/-- The translation in the direction `k` of the tangent plane. -/
def tangentTranslation (L : E3 ≃ₗᵢ[ℝ] E3) (k : E2) : E3 → E3 := fun _ => L (vec3 (k.ofLp 0) (k.ofLp 1) 0)


theorem plateau_grad {P v : Plane → ℝ} {x : Plane} (d : ℝ) (hP : DifferentiableAt ℝ P x) (hv : DifferentiableAt ℝ v x) :
    planeGrad (articlePregluingPlateauGraph d P v) univ x = planeGrad P univ x+d • planeGrad v univ x := by
  unfold planeGrad
  rw [(plateau_jet d hP.differentiableWithinAt hv.differentiableWithinAt uniqueDiffWithinAt_univ).2]
  ext i
  fin_cases i <;> simp

/-- **The flux of a pair at a full centre**, uniformly in the data. The base flux is assumed to vanish. -/
theorem full_pair {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {a b c α R : ℝ} {P v : Plane → ℝ} (k : E2), ‖k‖ ≤ 1 →
    0 < a → τ ≤ K*a → |b|+|c| ≤ K*a →
    MemScaledHolder (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ) P →
    scaledHolderNorm (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ) P ≤
      K*articleInitialErrorMatchingRadius τ^2 →
    fullGapEstimate K τ a b c α v → 2*Real.sqrt τ ≤ R → R ≤ articleInitialErrorMatchingRadius τ →
    (∀ θ ∈ fullAngles, ContDiffAt ℝ 1 P (R • cutNormal θ)) →
    ∫ θ in -Real.pi..Real.pi, fullCentreVectorGraphFlux (planeGrad P univ (R • cutNormal θ)) k (circleNormal θ) = 0 →
    |cutFlux (tangentTranslation L k) (fun y => p+L (flatGraph (articlePregluingPlateauGraph 1 P v) y)) univ R (-Real.pi) Real.pi+
      cutFlux (tangentTranslation L k) (fun y => p+L (flatGraph (articlePregluingPlateauGraph (-1) P v) y)) univ R
        (-Real.pi) Real.pi+4*Real.pi*a*(b*k.ofLp 0+c*k.ofLp 1)| ≤ C*|Real.log τ|^12*(a^2*R+a^4/R^3) := by
  have K0 : 0 < K := by linarith
  refine ⟨3000*Real.pi*(7*K)^6,by positivity,?_⟩
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [hs.eventually (eventually_le_nhds (show (0:ℝ) < 1/100 by norm_num)),self_mem_nhdsWithin,
    (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds] with τ small hτ hτ1
  intro p L a b c α R P v k hk ha ha₁ hbc mP nP hv hR₁ hR₂ sP base
  have τ0 : 0 < τ := hτ
  have ℓ1 : 1 ≤ |Real.log τ| := by
    have := Real.log_lt_log τ0 hτ1
    rw [Real.log_exp] at this
    rw [abs_of_neg (by linarith)]
    linarith
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr τ0
  have ss : Real.sqrt τ^2 = τ := Real.sq_sqrt τ0.le
  have mr : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  rw [mr] at mP nP hR₂
  have ℓ2 : 1 ≤ |Real.log τ|^2 := one_le_pow₀ ℓ1
  have R0 : 0 < R := by linarith
  obtain ⟨Λ,hΛ⟩ : ∃ Λ, Λ = 7*K*|Real.log τ|^2 := ⟨_,rfl⟩
  have Λ7 : 7*K ≤ Λ := by rw [hΛ]; exact le_mul_of_one_le_right (by positivity) ℓ2
  obtain ⟨cb,tb⟩ := ball_trace (D := univ) (I := fullAngles) (R := R) (by norm_num) mP nP R0.le hR₂
    fun θ hθ => ⟨sP θ hθ,uniqueDiffWithinAt_univ⟩
  obtain ⟨cv,tv⟩ := full_gap_trace K0.le τ0 ha hv hR₁ (by linarith)
  have cg : ContinuousOn (fun θ => planeGrad P univ (R • cutNormal θ)) fullAngles := by
    have g : Continuous fun p : ℝ × Plane => (!₂[p.2.1,p.2.2] : E2) := by fun_prop
    exact g.comp_continuousOn cb
  have nb (θ) (hθ : θ ∈ fullAngles) : ‖planeGrad P univ (R • cutNormal θ)‖ ≤ Λ*R := by
    refine (pair_norm_le (tb θ hθ).2).trans ?_
    have e₁ := mul_le_mul_of_nonneg_left hR₁ K0.le
    have e₂ : 7*K*R ≤ Λ*R := mul_le_mul_of_nonneg_right Λ7 R0.le
    have : 0 ≤ K*R := by positivity
    linarith
  have nβ : ‖(!₂[b,c] : E2)‖ ≤ Λ*a := by
    have : ‖((b,c) : Plane)‖ ≤ K*a := norm_prod_le_iff.mpr
      ⟨by rw [Real.norm_eq_abs]; linarith [abs_nonneg c],by rw [Real.norm_eq_abs]; linarith [abs_nonneg b]⟩
    have e := pair_norm_le this
    have : 7*K*a ≤ Λ*a := mul_le_mul_of_nonneg_right Λ7 ha.le
    have : 0 ≤ K*a := by positivity
    linarith
  have nv (θ) (hθ : θ ∈ fullAngles) :
      ‖planeGrad v univ (R • cutNormal θ)-((a/R) • circleNormal θ+!₂[b,c])‖ ≤ Λ*a*R := by
    refine (tv θ hθ).2.trans ?_
    rw [hΛ]
    have : 0 ≤ K*|Real.log τ|^2*(a*R) := by positivity
    linarith
  have rs : R^2 ≤ Λ*a := by
    have e₁ : R^2 ≤ (5/2*Real.sqrt τ)^2 := pow_le_pow_left₀ R0.le hR₂ 2
    have e₂ : 7*K*a ≤ Λ*a := mul_le_mul_of_nonneg_right Λ7 ha.le
    have : (5/2*Real.sqrt τ)^2 = 25/4*τ := by rw [mul_pow,ss]; norm_num
    linarith
  have main := full_cap (Λ := Λ) (b := fun θ => planeGrad P univ (R • cutNormal θ))
    (v := fun θ => planeGrad v univ (R • cutNormal θ)) (β := !₂[b,c]) ha R0 (by linarith) (by linarith) rs hk nβ cg cv nb nv
  have i₁ := full_integrable (k := k) (u := fun θ => planeGrad P univ (R • cutNormal θ)+planeGrad v univ (R • cutNormal θ))
    (cg.add cv)
  have i₂ := full_integrable (k := k) (u := fun θ => planeGrad P univ (R • cutNormal θ)-planeGrad v univ (R • cutNormal θ))
    (cg.sub cv)
  have i₃ := full_integrable (k := k) cg
  rw [intervalIntegral.integral_sub (i₁.add i₂) (i₃.const_mul 2),intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_const_mul,base,mul_zero,sub_zero] at main
  have fl (d : ℝ) : cutFlux (tangentTranslation L k) (fun y => p+L (flatGraph (articlePregluingPlateauGraph d P v) y)) univ R
      (-Real.pi) Real.pi = R*∫ θ in -Real.pi..Real.pi, fullCentreVectorGraphFlux
        (planeGrad P univ (R • cutNormal θ)+d • planeGrad v univ (R • cutNormal θ)) k (circleNormal θ) := by
    unfold tangentTranslation
    rw [cutFlux_full k (f := articlePregluingPlateauGraph d P v) fun θ hθ =>
      ((sP θ hθ).differentiableAt one_ne_zero).add ((tv θ hθ).1.const_mul d)]
    congr 1
    refine integral_congr fun θ hθ => ?_
    rw [full_uIcc] at hθ
    beta_reduce
    rw [← plateau_grad d ((sP θ hθ).differentiableAt one_ne_zero) (tv θ hθ).1]
    rfl
  have ip : ⟪(!₂[b,c] : E2),k⟫ = b*k.ofLp 0+c*k.ofLp 1 := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp [mul_comm]
  rw [ip] at main
  rw [fl,fl]
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg]
  rw [← mul_add]
  refine main.trans (le_of_eq ?_)
  rw [hΛ]
  ring

end SteklovLean.Realization.Flux
