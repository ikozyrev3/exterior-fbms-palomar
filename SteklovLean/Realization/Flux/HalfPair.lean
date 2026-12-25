module

public import SteklovLean.Realization.Flux.CutTrace
public import SteklovLean.Realization.Flux.HalfBase

@[expose] public section

/-!
# The flux of a pair of graphs at a half centre

`half_pair` is the half-centre formula of lem:flux with explicit constants: for the two graphs `P ± v` over a middle graph `P`,
where `v` satisfies the gap estimate of the construction, the sum of the two fluxes minus twice the flux of the middle graph is
`-2 π a β` up to `C |log τ|^8 (a² R + a⁴/R³ + δ a²/R)`. Here `δ` measures how far the rotation field and the middle graph are
from the symmetric situation; it is zero in the doubling. The constants depend only on the constant of the data.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
  SteklovLean.Realization.Finite.ScaledHolder
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-- Powers of the logarithm are small against `√τ`. -/
theorem log_small (m : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, m*|Real.log τ|^2*Real.sqrt τ ≤ κ := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1/4) (by norm_num)).pow 2 |>.const_mul m
  rw [zero_pow two_ne_zero,mul_zero] at h
  filter_upwards [h.eventually (eventually_le_nhds hκ),self_mem_nhdsWithin] with τ h hτ
  have e : (τ^(1/4:ℝ))^2 = Real.sqrt τ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (le_of_lt hτ),Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow,e] at h
  rw [sq_abs,mul_assoc]
  exact h

theorem halfDensity_continuousOn : ContinuousOn halfDensity smallJets := by
  obtain ⟨M,-,jb⟩ := halfDensity_bound
  exact fun y hy => (jb.smooth y hy).continuousAt.continuousWithinAt

theorem half_integrable {R δ h : ℝ} {ax : E3} {u : ℝ → ℝ × Plane} (hR : 0 ≤ R) (hR1 : R ≤ 1/4) (hδ : δ ≤ 1) (hh : |h| ≤ 4)
    (hax : ‖ax-vec3 h 0 1‖ ≤ δ) (cu : ContinuousOn u halfAngles) (hu : ∀ θ ∈ halfAngles, ‖u θ‖ ≤ 1/4) :
    IntervalIntegrable (fun θ => halfDensity (cutJet R ax (u θ) θ)) volume (-(Real.pi/2)) (Real.pi/2) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith [symm_cube])]
  have cn := cutNormal_continuous
  exact halfDensity_continuousOn.comp (cn.continuousOn.prodMk (continuousOn_const.prodMk ((cn.const_smul R).continuousOn.prodMk
    ((continuous_fst.comp_continuousOn cu).prodMk (continuous_snd.comp_continuousOn cu)))))
    fun θ hθ => cutJet_mem hR hR1 hδ hh hax (hu θ hθ) θ

theorem cut_mem {R θ : ℝ} (hR : 0 ≤ R) (h : θ ∈ halfAngles) : R • cutNormal θ ∈ halfPlane :=
  mul_nonneg hR (Real.cos_nonneg_of_mem_Icc h)

theorem cut_denom {R θ : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (f : Plane → ℝ) :
    sphereChartDenom (articlePregluingVerticalGraphPoint f (R • cutNormal θ)) ≠ 0 := by
  have e : (articlePregluingVerticalGraphPoint f (R • cutNormal θ)).ofLp 0 = R*Real.cos θ :=
    articlePregluingVerticalGraphPoint_coord0 _ _
  unfold sphereChartDenom
  rw [e]
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hR
  have : 0 ≤ ‖articlePregluingVerticalGraphPoint f (R • cutNormal θ)‖^2/4 := by positivity
  exact (by linarith : 0 < 1-R*Real.cos θ+‖articlePregluingVerticalGraphPoint f (R • cutNormal θ)‖^2/4).ne'

/-- The jet of a plateau graph. -/
theorem plateau_jet {P v : Plane → ℝ} {D : Set Plane} {x : Plane} (d : ℝ) (hP : DifferentiableWithinAt ℝ P D x)
    (hv : DifferentiableWithinAt ℝ v D x) (hD : UniqueDiffWithinAt ℝ D x) :
    DifferentiableWithinAt ℝ (articlePregluingPlateauGraph d P v) D x ∧
      heightJet (articlePregluingPlateauGraph d P v) D x = heightJet P D x+d • heightJet v D x := by
  have h := hP.hasFDerivWithinAt.add (hv.hasFDerivWithinAt.const_mul d)
  refine ⟨h.differentiableWithinAt,?_⟩
  unfold heightJet
  have e : fderivWithin ℝ (articlePregluingPlateauGraph d P v) D x = fderivWithin ℝ P D x+d • fderivWithin ℝ v D x :=
    h.fderivWithin hD
  rw [e]
  simp [articlePregluingPlateauGraph]

/-- The logarithm on the cut. -/
theorem log_cut {K τ a R : ℝ} (hK : 1 ≤ K) (hτ : 0 < τ) (hℓ : 1 ≤ |Real.log τ|) (ha : 0 < a) (h₁ : τ ≤ K*a) (h₂ : a ≤ K*τ)
    (hR₁ : 2*Real.sqrt τ ≤ R) (hR₂ : R ≤ 5/2*Real.sqrt τ) :
    |Real.log (2*R/a)| ≤ (|Real.log (5*K)|+|Real.log (4/K)|+1)*|Real.log τ|^2 := by
  have s0 := Real.sqrt_pos.mpr hτ
  have K0 : 0 < K := by linarith
  have ss := Real.mul_self_sqrt hτ.le
  have R0 : 0 < R := by linarith
  have ls : Real.log (Real.sqrt τ) = Real.log τ/2 := Real.log_sqrt hτ.le
  have up : 2*R/a ≤ 5*K*(Real.sqrt τ)⁻¹ := by
    rw [div_le_iff₀ ha,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ s0]
    nlinarith
  have low : 4/K*(Real.sqrt τ)⁻¹ ≤ 2*R/a := by
    rw [le_div_iff₀ ha,← div_eq_mul_inv,div_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have q := mul_le_mul_of_nonneg_left hR₁ (show 0 ≤ 2*(K*Real.sqrt τ) by positivity)
    have : 2*(K*Real.sqrt τ)*(2*Real.sqrt τ) = 4*(K*τ) := by linear_combination 4*K*ss
    linarith
  have l₁ := Real.log_le_log (by positivity) up
  have l₂ := Real.log_le_log (by positivity) low
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,ls] at l₁ l₂
  have A := abs_nonneg (Real.log (5*K))
  have B := abs_nonneg (Real.log (4/K))
  have L := le_abs_self (Real.log τ)
  have L' := neg_abs_le (Real.log τ)
  have Q : |Real.log τ| ≤ |Real.log τ|^2 := by nlinarith
  have t : |Real.log (5*K)|+|Real.log (4/K)|+|Real.log τ| ≤ (|Real.log (5*K)|+|Real.log (4/K)|+1)*|Real.log τ|^2 := by
    nlinarith
  refine le_trans (abs_le.mpr ⟨?_,?_⟩) t
  · linarith [neg_abs_le (Real.log (4/K))]
  · linarith [le_abs_self (Real.log (5*K))]

/-- The constant that dominates all sizes on the cut. -/
def cutConst (K : ℝ) : ℝ := 2*K+(|Real.log (5*K)|+|Real.log (4/K)|+1)

/-- The sizes on the cut, for `Λ = M |log τ|²`. -/
theorem cut_sizes {K τ a R Λ κ s : ℝ} (hK : 1 ≤ K) (s0 : 0 < s) (ss : s*s = τ) (hΛ : 1 ≤ Λ)
    (small : 3*(Λ*K)*s ≤ min κ (1/64)) (h₂ : a ≤ K*τ) (hR₁ : 2*s ≤ R) (hR₂ : R ≤ 5/2*s) :
    3*s ≤ 1/64 ∧ s ≤ κ ∧ a/R ≤ K*s ∧ Λ*R ≤ κ ∧ Λ*R ≤ 1/64 ∧ Λ*(a/R) ≤ κ ∧ Λ*(a/R) ≤ 1/64 := by
  have Λ0 : 0 < Λ := by linarith
  have K0 : 0 < K := by linarith
  have q : Λ ≤ Λ*K := le_mul_of_one_le_right Λ0.le hK
  have small' : 3*Λ*s ≤ min κ (1/64) := le_trans (mul_le_mul_of_nonneg_right (by linarith) s0.le) small
  have k₁ := small.trans (min_le_left _ _)
  have k₂ := small.trans (min_le_right _ _)
  have k₃ := small'.trans (min_le_left _ _)
  have k₄ := small'.trans (min_le_right _ _)
  have Λs : s ≤ Λ*s := le_mul_of_one_le_left s0.le hΛ
  have R0 : 0 < R := by linarith
  have aR : a/R ≤ K*s := by
    rw [div_le_iff₀ R0]
    have q := mul_le_mul_of_nonneg_left (show s ≤ R by linarith) (show 0 ≤ K*s by positivity)
    have : K*s*s = K*τ := by linear_combination K*ss
    linarith
  have ΛRs : Λ*R ≤ 3*Λ*s := by
    have := mul_le_mul_of_nonneg_left hR₂ Λ0.le
    have : 0 ≤ Λ*s := by positivity
    linarith
  have Λa := mul_le_mul_of_nonneg_left aR Λ0.le
  have pos : 0 ≤ Λ*K*s := by positivity
  exact ⟨by linarith,by linarith,aR,ΛRs.trans k₃,ΛRs.trans k₄,by linarith,by linarith⟩

/-- The size of the increment on the cut. -/
theorem increment_size {a R Λ β θ : ℝ} {w : ℝ × Plane} (ha : 0 < a) (R0 : 0 < R) (R1 : R ≤ 1/64) (Λ1 : 1 ≤ Λ)
    (hlog : |Real.log (2*R/a)| ≤ Λ) (β1 : |β| ≤ Λ*a) (hΛ : Λ*(a/R) ≤ 1/64) (hθ : θ ∈ halfAngles)
    (nw : ‖w-(evenPart a R θ+oddPart β R θ)‖ ≤ Λ*a*R) : ‖w‖ ≤ 13/64 := by
  have Λ0 : 0 < Λ := by linarith
  have aR0 : 0 < a/R := div_pos ha R0
  obtain ⟨e₁,e₂⟩ := evenPart_bounds ha R0 (by linarith) Λ1 hlog hθ
  have o : ‖oddPart β R θ‖ ≤ Λ*a := by
    refine norm_prod_le_iff.mpr ⟨?_,norm_prod_le_iff.mpr ⟨?_,β1⟩⟩
    · change |β*(R*Real.sin θ)| ≤ _
      rw [abs_mul,abs_mul,abs_of_pos R0]
      have : R*|Real.sin θ| ≤ 1*1 := mul_le_mul (by linarith) (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans β1
    · change |(0:ℝ)| ≤ _
      rw [abs_zero]
      positivity
  have aa : a ≤ a/R := by
    rw [le_div_iff₀ R0]
    exact mul_le_of_le_one_right ha.le (by linarith)
  have z₁ : ‖((0:ℝ),(a/R) • cutNormal θ)‖ ≤ a/R := by
    rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    exact e₂
  have z₂ : ‖w‖ ≤ Λ*a*R+(4*Λ*a+a/R+Λ*a) := by
    have := norm_add_le (w-(evenPart a R θ+oddPart β R θ)) (evenPart a R θ+oddPart β R θ)
    rw [sub_add_cancel] at this
    have q := norm_add_le (evenPart a R θ) (oddPart β R θ)
    have q' := norm_add_le (evenPart a R θ-(0,(a/R) • cutNormal θ)) (0,(a/R) • cutNormal θ)
    rw [sub_add_cancel] at q'
    linarith
  have z₃ : Λ*a ≤ Λ*(a/R) := mul_le_mul_of_nonneg_left aa Λ0.le
  have z₄ : Λ*a*R ≤ Λ*a := mul_le_of_le_one_right (by positivity) (by linarith)
  have z₅ : a/R ≤ Λ*(a/R) := le_mul_of_one_le_left aR0.le Λ1
  linarith

/-- The fluxes of a pair as one integral over the cut. -/
theorem pair_integral {Kf : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3} {h δ R : ℝ} {P w : Plane → ℝ}
    (hKf : ∀ X, Kf (L X) = L (cross ax X)) (hh : |h| ≤ 4) (hax : ‖ax-vec3 h 0 1‖ ≤ δ) (hδ : δ ≤ 1) (R0 : 0 < R) (R1 : R ≤ 1/4)
    (dP : ∀ θ ∈ halfAngles, DifferentiableWithinAt ℝ P halfPlane (R • cutNormal θ))
    (dw : ∀ θ ∈ halfAngles, DifferentiableWithinAt ℝ w halfPlane (R • cutNormal θ))
    (cb : ContinuousOn (fun θ => heightJet P halfPlane (R • cutNormal θ)) halfAngles)
    (cw : ContinuousOn (fun θ => heightJet w halfPlane (R • cutNormal θ)) halfAngles)
    (sb : ∀ θ ∈ halfAngles, ‖heightJet P halfPlane (R • cutNormal θ)‖ ≤ 1/64)
    (sw : ∀ θ ∈ halfAngles, ‖heightJet w halfPlane (R • cutNormal θ)‖ ≤ 13/64) :
    cutFlux Kf (fun y => L (chartGraph (articlePregluingPlateauGraph 1 P w) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
      cutFlux Kf (fun y => L (chartGraph (articlePregluingPlateauGraph (-1) P w) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)-
      2*cutFlux Kf (fun y => L (chartGraph P y)) halfPlane R (-(Real.pi/2)) (Real.pi/2) =
    R*(∫ θ in -(Real.pi/2)..Real.pi/2,
      (halfDensity (cutJet R ax (heightJet P halfPlane (R • cutNormal θ)+heightJet w halfPlane (R • cutNormal θ)) θ)+
        halfDensity (cutJet R ax (heightJet P halfPlane (R • cutNormal θ)-heightJet w halfPlane (R • cutNormal θ)) θ)-
        2*halfDensity (cutJet R ax (heightJet P halfPlane (R • cutNormal θ)) θ))) := by
  have i₁ := half_integrable
    (u := fun θ => heightJet P halfPlane (R • cutNormal θ)+heightJet w halfPlane (R • cutNormal θ)) R0.le R1 hδ hh hax (cb.add cw)
    fun θ hθ => (norm_add_le _ _).trans (by linarith [sb θ hθ,sw θ hθ])
  have i₂ := half_integrable
    (u := fun θ => heightJet P halfPlane (R • cutNormal θ)-heightJet w halfPlane (R • cutNormal θ)) R0.le R1 hδ hh hax (cb.sub cw)
    fun θ hθ => (norm_sub_le _ _).trans (by linarith [sb θ hθ,sw θ hθ])
  have i₃ := half_integrable R0.le R1 hδ hh hax cb fun θ hθ => (sb θ hθ).trans (by norm_num)
  have u (θ) (hθ : θ ∈ halfAngles) := halfPlane_unique _ (cut_mem R0.le hθ)
  have dn (f : Plane → ℝ) (θ : ℝ) := cut_denom (θ := θ) R0.le (by linarith : R < 1) f
  have f₀ := cutFlux_half hKf (f := P) (D := halfPlane) (R := R) fun θ hθ => ⟨dP θ hθ,u θ hθ,dn P θ⟩
  have fl (d : ℝ) := cutFlux_half hKf (f := articlePregluingPlateauGraph d P w) (D := halfPlane) (R := R)
    fun θ hθ => ⟨(plateau_jet d (dP θ hθ) (dw θ hθ) (u θ hθ)).1,u θ hθ,dn _ θ⟩
  have g (d : ℝ) : (∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R ax
      (heightJet (articlePregluingPlateauGraph d P w) halfPlane (R • cutNormal θ)) θ)) =
      ∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R ax
        (heightJet P halfPlane (R • cutNormal θ)+d • heightJet w halfPlane (R • cutNormal θ)) θ) := by
    refine integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith [symm_cube])] at hθ
    beta_reduce
    rw [(plateau_jet d (dP θ hθ) (dw θ hθ) (u θ hθ)).2]
  rw [f₀,fl,fl,g,g,intervalIntegral.integral_sub (i₁.add i₂) (i₃.const_mul 2),intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_const_mul]
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg]
  ring

/-- **The flux of a pair at a half centre** (lem:flux, half centre), uniformly in the data. -/
theorem half_pair {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {Kf : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3} {h δ a β α R : ℝ} {P : Plane → ℝ} {v : ℂ → ℝ} {bs : ℝ → ℝ × Plane},
    (∀ X, Kf (L X) = L (cross ax X)) → |h| ≤ 4 → ‖ax-vec3 h 0 1‖ ≤ δ → 0 ≤ δ → δ ≤ Real.sqrt τ →
    0 < a → τ ≤ K*a → a ≤ K*τ → |β| ≤ K*a →
    MemScaledHolder (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ) P →
    scaledHolderNorm (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ) P ≤
      K*articleInitialErrorMatchingRadius τ^2 →
    halfGapEstimate K τ a β α v → 2*Real.sqrt τ ≤ R → R ≤ articleInitialErrorMatchingRadius τ →
    (∀ θ ∈ halfAngles, ContDiffAt ℝ 1 P (R • cutNormal θ)) → ContinuousOn bs halfAngles →
    (∀ θ ∈ halfAngles, ‖bs θ‖ ≤ 2*K*R ∧ ‖heightJet P halfPlane (R • cutNormal θ)-bs θ‖ ≤ δ ∧ bs (-θ) = heightMirror (bs θ)) →
    |cutFlux Kf (fun y => L (chartGraph (articlePregluingPlateauGraph 1 P (gapPlane v)) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
      cutFlux Kf (fun y => L (chartGraph (articlePregluingPlateauGraph (-1) P (gapPlane v)) y)) halfPlane R
        (-(Real.pi/2)) (Real.pi/2)-
      2*cutFlux Kf (fun y => L (chartGraph P y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)+2*Real.pi*a*β| ≤
      C*|Real.log τ|^8*(a^2*R+a^4/R^3+δ*a^2/R) := by
  obtain ⟨C,κ,hC,hκ,cap⟩ := half_cap
  have A₁ := abs_nonneg (Real.log (5*K))
  have A₂ := abs_nonneg (Real.log (4/K))
  have M1 : 1 ≤ cutConst K := by unfold cutConst; linarith
  have M2 : 2*K ≤ cutConst K := by unfold cutConst; linarith
  have K0 : 0 < K := by linarith
  have M0 : 0 < cutConst K := by linarith
  refine ⟨C*cutConst K^4,by positivity,?_⟩
  have κ' : 0 < min κ (1/64) := by positivity
  filter_upwards [log_small (3*cutConst K*K) κ',self_mem_nhdsWithin,
    (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds] with τ hs hτ hτ1
  intro Kf L ax h δ a β α R P v bs hKf hh hax hδ hδs ha ha₁ ha₂ hβ mP nP hv hR₁ hR₂ sP cbs hbs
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
  have small : 3*(Λ*K)*Real.sqrt τ ≤ min κ (1/64) := le_trans (le_of_eq (by rw [hΛ]; ring)) hs
  obtain ⟨s64,sκ,-,ΛR,ΛR',Λa,Λa'⟩ := cut_sizes hK s0 ss Λ1 small ha₂ hR₁ hR₂
  have R0 : 0 < R := by linarith
  have Λ0 : 0 < Λ := by linarith
  have hlog : |Real.log (2*R/a)| ≤ Λ := by
    refine (log_cut hK τ0 ℓ1 ha ha₁ ha₂ hR₁ hR₂).trans ?_
    rw [hΛ]
    exact mul_le_mul_of_nonneg_right (by unfold cutConst; linarith) (by positivity)
  have KΛ : 2*K ≤ Λ := M2.trans MΛ
  have β1 : |β| ≤ Λ*a := hβ.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  have KR : 2*K*R ≤ Λ*R := mul_le_mul_of_nonneg_right KΛ R0.le
  obtain ⟨cb,tb⟩ := ball_trace (D := halfPlane) (I := halfAngles) (R := R) (by norm_num) mP nP R0.le hR₂
    fun θ hθ => ⟨sP θ hθ,halfPlane_unique _ (cut_mem R0.le hθ)⟩
  obtain ⟨cv,tv⟩ := half_gap_trace K0.le τ0 ha hv hR₁ (by linarith) (by linarith)
  have nb (θ) (hθ : θ ∈ halfAngles) : ‖heightJet P halfPlane (R • cutNormal θ)‖ ≤ Λ*R := by
    obtain ⟨b₀,b₁⟩ := tb θ hθ
    have e₁ : K*(5/2*Real.sqrt τ) ≤ 2*K*R := by
      have := mul_le_mul_of_nonneg_left hR₁ K0.le
      have : 0 ≤ K*Real.sqrt τ := by positivity
      linarith
    have e₂ : K*(5/2*Real.sqrt τ)^2 ≤ K*(5/2*Real.sqrt τ) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) (by linarith) two_ne_zero) K0.le
    exact norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs]; linarith,by linarith⟩
  have nw (θ) (hθ : θ ∈ halfAngles) :
      ‖heightJet (gapPlane v) halfPlane (R • cutNormal θ)-(evenPart a R θ+oddPart β R θ)‖ ≤ Λ*a*R := by
    refine (tv θ hθ).2.trans ?_
    have q : K*|Real.log τ|^2 ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc K*a*|Real.log τ|^2*R = K*|Real.log τ|^2*(a*R) := by ring
      _ ≤ Λ*(a*R) := mul_le_mul_of_nonneg_right q (by positivity)
      _ = _ := by ring
  have estimate := cap (Λ := Λ) (δ := δ) (h := h) (ax := ax) (bs := bs)
    (b := fun θ => heightJet P halfPlane (R • cutNormal θ)) (v := fun θ => heightJet (gapPlane v) halfPlane (R • cutNormal θ))
    ha R0 Λ1 ΛR Λa hδ (hδs.trans sκ) hh hax hlog β1 cb cbs cv
    (fun θ hθ => ⟨nb θ hθ,(hbs θ hθ).1.trans KR,(hbs θ hθ).2.1,(hbs θ hθ).2.2⟩) nw
  rw [pair_integral hKf hh hax (by linarith) R0 (by linarith)
    (fun θ hθ => ((sP θ hθ).differentiableAt one_ne_zero).differentiableWithinAt) (fun θ hθ => (tv θ hθ).1) cb cv
    (fun θ hθ => (nb θ hθ).trans ΛR') fun θ hθ => increment_size ha R0 (by linarith) Λ1 hlog β1 Λa' hθ (nw θ hθ)]
  refine estimate.trans (le_of_eq ?_)
  rw [hΛ]
  ring

end SteklovLean.Realization.Flux
