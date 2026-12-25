module

public import SteklovLean.Realization.Analytic.MovedCurvature

@[expose] public section

/-! **The curvature of the graphs of one height over moving charts.** The charts `X_p ∘ ψ_p` are given near `q₀` by one local chart, and the heights `u_p` are one height `w` in the coordinates `q`: `u_p ∘ ψ_p = w` near `q₀`. Then the normalized curvature of the
graph of `u_p` over `X_p` at `ψ_p q₀` converges for `p → p₀`, if the graph is an immersion for `p₀` and the charts have values in the exterior of the ball. The regularity of `X_p` and `u_p` follows from that of the compositions. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Filter Metric Function Jets Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem fderiv_injective_of_planeJac {ψ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} (h : planeJac ψ q ≠ 0) : Injective (fderiv ℝ ψ q) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [e, map_add, map_smul, map_smul] at hv
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
  unfold planeJac at h
  have a : v.1 = 0 := by
    refine (mul_eq_zero.mp (?_ : v.1 * _ = 0)).resolve_right h
    linear_combination (fderiv ℝ ψ q (0, 1)).2 * h1 - (fderiv ℝ ψ q (0, 1)).1 * h2
  have b : v.2 = 0 := by
    refine (mul_eq_zero.mp (?_ : v.2 * _ = 0)).resolve_right h
    linear_combination (fderiv ℝ ψ q (1, 0)).1 * h2 - (fderiv ℝ ψ q (1, 0)).2 * h1
  exact Prod.ext a b

/-- **The regularity in the old coordinates** follows from the regularity in the new ones. -/
theorem contDiffAt_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → E} {ψ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} (hψ : ContDiffAt ℝ n ψ q) (hJ : planeJac ψ q ≠ 0) (h : ContDiffAt ℝ n (fun x => f (ψ x)) q) :
    ContDiffAt ℝ n f (ψ q) := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ q).toLinearMap (fderiv_injective_of_planeJac hJ)).toContinuousLinearEquiv
  have he : HasFDerivAt ψ (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) q := (hψ.differentiableAt hn').hasFDerivAt.congr_fderiv (by ext <;> rfl)
  have ci := hψ.to_localInverse he hn'
  have q0 : hψ.localInverse he hn' (ψ q) = q := hψ.localInverse_apply_image he hn'
  have c : ContDiffAt ℝ n ((fun x => f (ψ x)) ∘ hψ.localInverse he hn') (ψ q) := ContDiffAt.comp _ (by rw [q0]; exact h) ci
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [(hψ.hasStrictFDerivAt' he hn').eventually_right_inverse] with y hy
  change f y = f (ψ (hψ.localInverse he hn' y))
  exact congrArg f hy.symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The limit of the curvature for one height over moving charts.** -/
theorem IsLocalChart.height_curvature_tendsto {P : Type*} {l : Filter P} {L : P → V} {p₀ : P} {S : Set (ℝ × ℝ)} {X : P → ℝ × ℝ → ExteriorAmbient} {ψ : P → ℝ × ℝ → ℝ × ℝ} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart l L p₀ S (fun p q => X p (ψ p q)) q₀ 𝒳) (hS : S ∈ 𝓝 q₀) (hp : pure p₀ ≤ l) (hL : Tendsto L l (𝓝 (L p₀))) {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η U β)
    (hβ : ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (ext : ∀ᶠ p in l, 1 ≤ ‖X p (ψ p q₀)‖) (hψ : ∀ᶠ p in l, ContDiffAt ℝ 3 (ψ p) q₀ ∧ 0 < planeJac (ψ p) q₀)
    {u : P → ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hw : ContDiffAt ℝ 2 w q₀) (hu : ∀ᶠ p in l, (fun q => u p (ψ p q)) =ᶠ[𝓝 q₀] w) (hs : |w q₀| < η)
    (inj : Injective (fderiv ℝ (auxiliaryChartGraph β (X p₀) (chartNormal (X p₀)) (u p₀)) (ψ p₀ q₀))) {r : P → ℝ} (hr : Tendsto r l (𝓝 (r p₀))) :
    Tendsto (fun p => chartCurvature β (X p) (r p) (u p) (ψ p q₀)) l (𝓝 (chartCurvature β (X p₀) (r p₀) (u p₀) (ψ p₀ q₀))) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4⟩ := h'
  rw [nhdsWithin_eq_nhds.mpr hS] at h4
  have ev : ∀ᶠ p in l, (fun q => X p (ψ p q)) =ᶠ[𝓝 q₀] fun q => 𝒳 (L p, q) := h4.curry
  have near : ∀ᶠ y in 𝓝 (L p₀, q₀), ContDiffAt ℝ 3 𝒳 y := h1.eventually (by simp)
  have cc : ∀ᶠ p in l, ContDiffAt ℝ 3 (fun q => X p (ψ p q)) q₀ := by
    filter_upwards [ev, (hL.prodMk_nhds tendsto_const_nhds).eventually near] with p e c
    exact (ContDiffAt.comp q₀ (g := 𝒳) (f := fun q => (L p, q)) c (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq e
  have hX : ∀ᶠ p in l, ContDiffAt ℝ 3 (X p) (ψ p q₀) := by
    filter_upwards [cc, hψ] with p c e using contDiffAt_of_comp (n := 3) (by norm_num) e.1 e.2.ne' c
  have hu2 : ∀ᶠ p in l, ContDiffAt ℝ 2 (u p) (ψ p q₀) := by
    filter_upwards [hu, hψ] with p c e using contDiffAt_of_comp (n := 2) (by norm_num) (e.1.of_le (by norm_num)) e.2.ne' (hw.congr_of_eventuallyEq c)
  -- the charts are immersions
  have ij : ∀ᶠ p in l, Injective (fderiv ℝ (X p) (ψ p q₀)) := by
    have cr := (slice_derivs_continuousAt (h1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))).1
    have i₀ : crossOf (fderiv ℝ (fun q => 𝒳 (L p₀, q)) q₀) ≠ 0 := by
      have a : gdet (surfaceEntries (fun q => 𝒳 (L p₀, q)) q₀) = gdet (entries (jetOf fun q => 𝒳 (L p₀, q)) 0 q₀) := rfl
      rw [← a, gdet_chart] at h2
      exact norm_ne_zero_iff.mp (pow_ne_zero_iff two_ne_zero |>.mp h2.ne')
    have t : Tendsto (fun p => crossOf (fderiv ℝ (fun q => 𝒳 (L p, q)) q₀)) l (𝓝 (crossOf (fderiv ℝ (fun q => 𝒳 (L p₀, q)) q₀))) :=
      (crossOf_contDiff.continuous.tendsto _).comp (cr.tendsto.comp (hL.prodMk_nhds tendsto_const_nhds))
    filter_upwards [ev, t.eventually_ne i₀, hX, hψ] with p e c c1 c2
    have d1 := (c1.differentiableAt (by norm_num)).hasFDerivAt
    have d2 := (c2.1.differentiableAt (by norm_num)).hasFDerivAt
    have e1 : fderiv ℝ (fun q => 𝒳 (L p, q)) q₀ = (fderiv ℝ (X p) (ψ p q₀)).comp (fderiv ℝ (ψ p) q₀) := e.fderiv_eq.symm.trans (d1.comp q₀ d2).fderiv
    have i := injective_of_cross c
    rw [e1] at i
    have sj : Surjective (fderiv ℝ (ψ p) q₀) := LinearMap.surjective_of_injective (f := (fderiv ℝ (ψ p) q₀).toLinearMap) (fderiv_injective_of_planeJac c2.2.ne')
    intro a b hab
    obtain ⟨a, rfl⟩ := sj a
    obtain ⟨b, rfl⟩ := sj b
    exact congrArg _ (i hab)
  have ph : ∀ᶠ p in l, (X p (ψ p q₀), (Ω (X p (ψ p q₀)))⁻¹ • chartNormal (X p) (ψ p q₀)) ∈ U := by
    filter_upwards [ext, ij] with p a c using hV _ _ a (unitCross_norm c)
  have u₀ := hp hu
  have ψ₀ : ContDiffAt ℝ 3 (ψ p₀) q₀ ∧ 0 < planeJac (ψ p₀) q₀ := hp hψ
  have X₀ : ContDiffAt ℝ 3 (X p₀) (ψ p₀ q₀) := hp hX
  have s₀ : |u p₀ (ψ p₀ q₀)| < η := by rw [show u p₀ (ψ p₀ q₀) = w q₀ from u₀.self_of_nhds]; exact hs
  refine h.moved_curvature_tendsto hS hp le_rfl hL fl hβ ph hψ hX hu2 (hp hu2) (fun m => ?_) (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact s₀) (gdet_chart_pos ?_) hr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu] with p e
    exact (congrFun (vjet_congr u₀) m).trans (congrFun (vjet_congr e) m).symm
  · -- the graph in the new coordinates
    have cJ : ContinuousAt (planeJac (ψ p₀)) q₀ := by
      have c := (ψ₀.1.fderiv_right (m := 2) (by norm_num)).continuousAt
      have c1 (w : ℝ × ℝ) : ContinuousAt (fun q => fderiv ℝ (ψ p₀) q w) q₀ := c.clm_apply continuousAt_const
      exact ((c1 _).fst.mul (c1 _).snd).sub ((c1 _).snd.mul (c1 _).fst)
    have g : auxiliaryChartGraph β (fun v => X p₀ (ψ p₀ v)) (chartNormal fun v => X p₀ (ψ p₀ v)) (fun v => u p₀ (ψ p₀ v)) =ᶠ[𝓝 q₀] fun v => auxiliaryChartGraph β (X p₀) (chartNormal (X p₀)) (u p₀) (ψ p₀ v) := by
      filter_upwards [cJ.eventually (lt_mem_nhds ψ₀.2), eventually_hasFDerivAt (ψ₀.1.of_le (by norm_num)), ψ₀.1.continuousAt.eventually (eventually_hasFDerivAt (X₀.of_le (by norm_num)))] with q q1 q2 q3
      simp only [auxiliaryChartGraph, chartNormal_comp q3.differentiableAt q2.differentiableAt q1]
    have dG : DifferentiableAt ℝ (auxiliaryChartGraph β (X p₀) (chartNormal (X p₀)) (u p₀)) (ψ p₀ q₀) := by
      by_contra n
      rw [fderiv_zero_of_not_differentiableAt n] at inj
      have := @inj (1, 0) (0, 0) rfl
      simp at this
    rw [g.fderiv_eq]
    refine (congrArg (fun T : ℝ × ℝ →L[ℝ] ExteriorAmbient => Injective T) (dG.hasFDerivAt.comp q₀ (ψ₀.1.differentiableAt (by norm_num)).hasFDerivAt).fderiv).mpr ?_
    exact inj.comp (fderiv_injective_of_planeJac ψ₀.2.ne')


end Steklov.Realization.Analytic
