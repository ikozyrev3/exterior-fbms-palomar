module

public import SteklovLean.Realization.Nonlinear.PatchCurvature
public import SteklovLean.Realization.Nonlinear.TaylorRemainder

@[expose] public section

/-! **The nonlinear remainder on one patch**, for lem:nonlinear. On a patch of scale `r` the remainder `Ω r² H(M_u) - Ω r² H(M) - r² 𝓛 u`, `𝓛 = conjJacobi`, is `r Ω` times the Taylor remainder of
`patchCurvature` at the jet of `u/r` (`patch_remainder_eq`). With `exists_patch_bound` this is the bound `C r (‖u/r‖ + ‖u'/r‖) ‖(u - u')/r‖ = (C/r) (‖u‖ + ‖u'‖) ‖u - u'‖` of the article. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- **At the zero height the graph is the chart itself**, for the jets; `π` is the projection to the position. -/
theorem compJet_zero {K C : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup C] [NormedSpace ℝ C] {E : K × C × ℝ → ExteriorAmbient} {π : C →L[ℝ] ExteriorAmbient}
    (h0 : ∀ κ z, E (κ, (z, 0)) = π z) {κ : K} {n : Fin 6 → C} (hE : ContDiffAt ℝ 2 E (κ, (n 0, 0))) : compJet E κ (fun m => (n m, (0 : ℝ))) = fun m => π (n m) := by
  let ι : C →L[ℝ] K × C × ℝ := (ContinuousLinearMap.inr ℝ K (C × ℝ)).comp (ContinuousLinearMap.inl ℝ C ℝ)
  have dι (z : C) : HasFDerivAt (fun z : C => (κ, (z, (0 : ℝ)))) ι z := (hasFDerivAt_prodMk_right κ (z, (0 : ℝ))).comp z (hasFDerivAt_prodMk_left z (0 : ℝ))
  have ct : ContinuousAt (fun z : C => (κ, (z, (0 : ℝ)))) (n 0) := (dι _).continuousAt
  have first : ∀ᶠ z in 𝓝 (n 0), ∀ v : C, fderiv ℝ E (κ, (z, 0)) (0, (v, 0)) = π v := by
    filter_upwards [ct.eventually (hE.eventually (by simp))] with z hz v
    have h1 := ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (dι z)).congr_of_eventuallyEq (f₁ := π) (Eventually.of_forall fun z => (h0 κ z).symm)
    exact congrArg (fun L : C →L[ℝ] ExteriorAmbient => L v) (h1.unique π.hasFDerivAt)
  have second (v w : C) : fderiv ℝ (fderiv ℝ E) (κ, (n 0, 0)) (0, (v, 0)) (0, (w, 0)) = 0 := by
    have h1 : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) (κ, (n 0, 0))) (κ, (n 0, 0)) := ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (h1.comp (n 0) (dι _)).clm_apply (hasFDerivAt_const ((0 : K), (w, (0 : ℝ))) (n 0))
    have h3 := h2.unique ((hasFDerivAt_const (π w) (n 0)).congr_of_eventuallyEq (first.mono fun z hz => hz w))
    simpa [ι] using congrArg (fun L : C →L[ℝ] ExteriorAmbient => L v) h3
  have f := first.self_of_nhds
  funext m
  fin_cases m <;> simp [compJet, h0, f, second]

/-- **The quadratic estimate on a patch**, uniformly for the parameters in a compact set on which the chart `Y` is immersed. The scale `r = 0` is allowed. -/
theorem exists_patch_bound {E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient} {S : Set ((ℝ × ExteriorAmbient) × Phase × ℝ)} (hS : IsOpen S) (hE : ContDiffOn ℝ ∞ E S)
    (h0 : ∀ κ z, E (κ, (z, 0)) = z.1) {A : Set PatchParam} (hA : IsCompact A) (hAS : ∀ a ∈ A, (a.1, (a.2 0, (0 : ℝ))) ∈ S ∧ 0 < gdet (vecEntries fun m => (a.2 m).1)) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ (∀ a ∈ A, ∀ w : Fin 6 → ℝ, ‖w‖ ≤ ρ → (a, w) ∈ patchDomain E S) ∧
      ∀ (X : Type) (D : Set X) (h : X → X → ℝ) (a : X → PatchParam) (B : ℝ) (j j' : X → Fin 6 → ℝ) (m m' e : ℝ), (∀ x y, 0 ≤ h x y) → 0 ≤ B → (∀ x ∈ D, a x ∈ A) →
        (∀ x ∈ D, ∀ y ∈ D, ‖a x - a y‖ ≤ B * h x y) → 0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → VB D h m j → VB D h m' j' → VB D h e (fun x => j x - j' x) →
        HB D h (K * (2 + B) * ((m + m') * e)) fun x =>
          (patchCurvature E (a x, j x) - patchCurvature E (a x, 0) - fderiv ℝ (patchCurvature E) (a x, 0) (0, j x)) -
            (patchCurvature E (a x, j' x) - patchCurvature E (a x, 0) - fderiv ℝ (patchCurvature E) (a x, 0) (0, j' x)) := by
  obtain ⟨o, c⟩ := patchCurvature_smooth hS hE
  refine exists_remainder_bound o (c.of_le (by simp)) hA fun a ha => ⟨(hAS a ha).1, ?_⟩
  have e := compJet_zero (π := ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient) h0 (n := a.2) ((hE.contDiffAt (hS.mem_nhds (hAS a ha).1)).of_le (by simp))
  change 0 < gdet (vecEntries (compJet E a.1 fun m => (a.2 m, 0)))
  rw [e]
  exact (hAS a ha).2

/-- The unit normal does not see a translation and a dilation. -/
theorem chartNormal_scale {Y : ℝ × ℝ → ExteriorAmbient} {r : ℝ} (hr : 0 < r) (P : ExteriorAmbient) {p : ℝ × ℝ} (hY : DifferentiableAt ℝ Y p) :
    fderiv ℝ (fun q => P + r • Y q) p = r • fderiv ℝ Y p ∧ chartNormal (fun q => P + r • Y q) p = chartNormal Y p := by
  have e : fderiv ℝ (fun q => P + r • Y q) p = r • fderiv ℝ Y p := ((hY.hasFDerivAt.const_smul r).const_add P).fderiv
  refine ⟨e, ?_⟩
  have c : crossOf (r • fderiv ℝ Y p) = (r * r) • crossOf (fderiv ℝ Y p) := by
    ext i
    fin_cases i <;> simp [crossOf, articleAmbientCross, cross_apply] <;> ring
  rw [chartNormal, chartNormal, e, unitCross, unitCross, c, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
  congr 1
  field_simp

/-- **The derivative of `patchCurvature` in the height is the operator of the chart**: `Ω D₂Φ(a, 0) j = r 𝓛 u`, for `u = r w`, `j` the jet of `w`. -/
theorem fderiv_patchCurvature {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient}
    (hE : ContDiffOn ℝ ∞ E {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η}) (h0 : ∀ κ z, E (κ, (z, 0)) = z.1)
    (e : ∀ r P y v t, (P + r • y, v) ∈ V → r * t ∈ ball (0 : ℝ) η → (β ((P + r • y, v), r * t)).1 = P + r • E ((r, P), (y, v), t))
    {r : ℝ} (hr : 0 < r) {P : ExteriorAmbient} {Y : ℝ × ℝ → ExteriorAmbient} {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hY : ContDiffAt ℝ 3 Y p) (inj : Function.Injective (fderiv ℝ Y p))
    (hw : ContDiffAt ℝ 2 w p) (h1 : 1 ≤ ‖P + r • Y p‖) :
    let X := fun q => P + r • Y q
    let a : PatchParam := ((r, P), fun m => (vjet Y p m, vjet (fun q => (Ω (X q))⁻¹ • chartNormal X q) p m))
    (X p, (Ω (X p))⁻¹ • chartNormal X p) ∈ V → ∀ {D₀ : Set (ℝ × ℝ)}, D₀ ∈ 𝓝 p → ∀ {U : Fin 6 → ℝ × ℝ → ℝ}, IsJet D₀ U → (∀ q ∈ D₀, U 0 q = r * w q) →
      (a, (0 : Fin 6 → ℝ)) ∈ patchDomain E {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η} ∧
      W (X p) * fderiv ℝ (patchCurvature E) (a, 0) (0, vjet w p) = r * conjJacobi (surfaceEntries X p) fun m => U m p := by
  intro X a hV D₀ hD₀ U hU hU0
  let S : Set ((ℝ × ExteriorAmbient) × Phase × ℝ) := {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η}
  have hS : IsOpen S := (fl.2.1.preimage (by fun_prop : Continuous fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2))).inter
    (isOpen_ball.preimage (by fun_prop : Continuous fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => q.1.1 * q.2.2))
  have hX : ContDiffAt ℝ 3 X p := contDiffAt_const.add (hY.const_smul r)
  have hX2 : ContDiffAt ℝ 2 X p := hX.of_le (by norm_num)
  have injX : Function.Injective (fderiv ℝ X p) := by
    rw [(chartNormal_scale hr P (hY.differentiableAt (by norm_num))).1]
    exact (smul_right_injective _ hr.ne').comp inj
  have hN : ContDiffAt ℝ 2 (fun q => (Ω (X q))⁻¹ • chartNormal X q) p :=
    ((inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp p hX2).smul (chartNormal_contDiffAt hX injX)
  have mem : ((r, P), ((Y p, (Ω (X p))⁻¹ • chartNormal X p), (0 : ℝ))) ∈ S := ⟨hV, by simpa using fl.1⟩
  have dom : (a, (0 : Fin 6 → ℝ)) ∈ patchDomain E S := by
    refine ⟨mem, ?_⟩
    have := compJet_zero (π := ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient) h0 (n := a.2) ((hE.contDiffAt (hS.mem_nhds mem)).of_le (by simp))
    change 0 < gdet (vecEntries (compJet E a.1 fun m => (a.2 m, 0)))
    rw [this]
    exact gdet_chart_pos inj
  refine ⟨dom, ?_⟩
  obtain ⟨o, c⟩ := patchCurvature_smooth hS hE
  have line : HasDerivAt (fun s : ℝ => (a, s • vjet w p)) ((0 : PatchParam), vjet w p) 0 :=
    (hasDerivAt_const (0 : ℝ) a).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const (vjet w p)).congr_deriv (one_smul ℝ _))
  have f1 : HasFDerivAt (patchCurvature E) (fderiv ℝ (patchCurvature E) (a, 0)) (a, (0 : ℝ) • vjet w p) := by
    rw [zero_smul]
    exact ((c.contDiffAt (o.mem_nhds dom)).differentiableAt (by simp)).hasFDerivAt
  have d1 := (f1.comp_hasDerivAt (0 : ℝ) line).const_mul (W (X p))
  have d2 := (hasDerivAt_normalized_mean fl hβ hX injX h1 hV (contDiffAt_const.mul hw) hD₀ hU hU0).const_mul r
  refine d1.unique (d2.congr_of_eventuallyEq ?_)
  have small : ∀ᶠ s : ℝ in 𝓝 0, r * (s * w p) ∈ ball (0 : ℝ) η :=
    (by fun_prop : Continuous fun s : ℝ => r * (s * w p)).continuousAt.eventually (isOpen_ball.mem_nhds (by simpa using fl.1))
  filter_upwards [small] with s hs
  have h := patchCurvature_eq hE fl.2.1 e hr (hY.of_le (by norm_num)) hN (contDiffAt_const (c := s) |>.mul hw) hV hs
  have js : vjet (fun q => s * w q) p = s • vjet w p := by
    have q1 : fderiv ℝ (fun q => s * w q) =ᶠ[𝓝 p] fun q => s • fderiv ℝ w q := (eventually_hasFDerivAt hw).mono fun q hq => (hq.const_mul s).fderiv
    have q2 : fderiv ℝ (fderiv ℝ fun q => s * w q) p = s • fderiv ℝ (fderiv ℝ w) p := by
      rw [q1.fderiv_eq]
      exact ((second_hasFDerivAt hw).const_smul s).fderiv
    funext m
    fin_cases m <;> simp [vjet, q1.self_of_nhds, q2]
  rw [js] at h
  simp only [Function.comp_apply]
  rw [← h, show (fun q => s * (r * w q)) = fun q => r * (s * w q) from funext fun q => by ring]
  ring

/-- **The remainder on a patch.** For `X = P + r Y` and `u = r w` with the jet `U`: `Ω r² H(M_u) - Ω r² H(M) - r² 𝓛 u` is `r Ω` times the Taylor remainder of `patchCurvature` at the jet of `w`. -/
theorem patch_remainder_eq {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient}
    (hE : ContDiffOn ℝ ∞ E {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η}) (h0 : ∀ κ z, E (κ, (z, 0)) = z.1)
    (e : ∀ r P y v t, (P + r • y, v) ∈ V → r * t ∈ ball (0 : ℝ) η → (β ((P + r • y, v), r * t)).1 = P + r • E ((r, P), (y, v), t))
    {r : ℝ} (hr : 0 < r) {P : ExteriorAmbient} {Y : ℝ × ℝ → ExteriorAmbient} {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hY : ContDiffAt ℝ 3 Y p) (inj : Function.Injective (fderiv ℝ Y p))
    (hw : ContDiffAt ℝ 2 w p) (h1 : 1 ≤ ‖P + r • Y p‖) (hs : r * w p ∈ ball (0 : ℝ) η) :
    let X := fun q => P + r • Y q
    let a : PatchParam := ((r, P), fun m => (vjet Y p m, vjet (fun q => (Ω (X q))⁻¹ • chartNormal X q) p m))
    let H := fun u : ℝ × ℝ → ℝ => W (X p) * r ^ 2 * mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) p)
    (X p, (Ω (X p))⁻¹ • chartNormal X p) ∈ V → ∀ {D₀ : Set (ℝ × ℝ)}, D₀ ∈ 𝓝 p → ∀ {U : Fin 6 → ℝ × ℝ → ℝ}, IsJet D₀ U → (∀ q ∈ D₀, U 0 q = r * w q) →
      H (fun q => r * w q) - H (fun _ => 0) - r ^ 2 * conjJacobi (surfaceEntries X p) (fun m => U m p) =
        r * W (X p) * (patchCurvature E (a, vjet w p) - patchCurvature E (a, 0) - fderiv ℝ (patchCurvature E) (a, 0) (0, vjet w p)) := by
  intro X a H hV D₀ hD₀ U hU hU0
  have hd := (fderiv_patchCurvature fl hβ hE h0 e hr hY inj hw h1 hV hD₀ hU hU0).2
  have hX : ContDiffAt ℝ 3 X p := contDiffAt_const.add (hY.const_smul r)
  have injX : Function.Injective (fderiv ℝ X p) := by
    rw [(chartNormal_scale hr P (hY.differentiableAt (by norm_num))).1]
    exact (smul_right_injective _ hr.ne').comp inj
  have hN : ContDiffAt ℝ 2 (fun q => (Ω (X q))⁻¹ • chartNormal X q) p :=
    ((inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp p (hX.of_le (by norm_num))).smul (chartNormal_contDiffAt hX injX)
  have k1 := patchCurvature_eq hE fl.2.1 e hr (hY.of_le (by norm_num)) hN hw hV hs
  have k0 := patchCurvature_eq hE fl.2.1 e hr (hY.of_le (by norm_num)) hN (contDiffAt_const (c := (0 : ℝ))) hV (by simpa using fl.1)
  have z : vjet (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by funext m; fin_cases m <;> simp [vjet]
  simp only [z, mul_zero] at k0
  change W (X p) * r ^ 2 * _ - W (X p) * r ^ 2 * _ - _ = _
  linear_combination (r * W (X p)) * k1 - (r * W (X p)) * k0 + r * hd


end Steklov.Realization.Nonlinear
