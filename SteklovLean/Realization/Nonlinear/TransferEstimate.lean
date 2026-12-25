module

public import SteklovLean.Realization.Nonlinear.JetChange
public import SteklovLean.Realization.Nonlinear.RemainderChange

@[expose] public section

/-! **The quadratic estimate in other coordinates**, for lem:nonlinear. Let `X = P + r Y` have the bounds of `ChartBounds`, and let `ψ` be a change of coordinates with bounded 2-jet, Hölder increments of it, and
Jacobian bounded below. Then the remainder of the chart `X ∘ ψ` has the quadratic estimate (`exists_transfer_estimate`). No increments of the third derivatives of `ψ` are needed, although the third derivatives of
`X ∘ ψ` contain them. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

theorem surfaceEntries_congr {f g : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) : surfaceEntries f p = surfaceEntries g p := by
  have h2 : (fun v => scalarEmb (W (f v))) =ᶠ[𝓝 p] fun v => scalarEmb (W (g v)) := h.mono fun q hq => by simp only [hq]
  have a1 := h.fderiv (𝕜 := ℝ)
  have a2 := a1.fderiv (𝕜 := ℝ)
  have b1 := h2.fderiv (𝕜 := ℝ)
  have b2 := b1.fderiv (𝕜 := ℝ)
  funext e
  rcases e with ⟨k, j⟩ | m
  · fin_cases j <;> simp [surfaceEntries, entries, jetOf, a1.self_of_nhds, a2.self_of_nhds]
  · fin_cases m <;> simp [surfaceEntries, entries, scalarJet, jetOf, h2.self_of_nhds, b1.self_of_nhds, b2.self_of_nhds]

/-- The remainder depends only on the germ of the chart. -/
theorem chartRemainder_congr_chart {β : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient} {X X' : ℝ × ℝ → ExteriorAmbient} {r : ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : X =ᶠ[𝓝 p] X') : Nonlinear.chartRemainder β X r u p = Nonlinear.chartRemainder β X' r u p := by
  have n : chartNormal X =ᶠ[𝓝 p] chartNormal X' := (h.fderiv (𝕜 := ℝ)).mono fun q hq => by simp only [chartNormal, hq]
  have e (u : ℝ × ℝ → ℝ) : auxiliaryChartGraph β X (chartNormal X) u =ᶠ[𝓝 p] auxiliaryChartGraph β X' (chartNormal X') u := by
    filter_upwards [h, n] with q h1 h2
    simp only [auxiliaryChartGraph, h1, h2]
  rw [Nonlinear.chartRemainder, Nonlinear.chartRemainder, surfaceEntries_congr (e u), surfaceEntries_congr (e _), surfaceEntries_congr h, h.self_of_nhds]

theorem chartRemainder_congr {β : Phase × ℝ → Phase} {X : ℝ × ℝ → ExteriorAmbient} {r : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : u =ᶠ[𝓝 p] v) : chartRemainder β X r u p = chartRemainder β X r v p := by
  have e : auxiliaryChartGraph β X (chartNormal X) u =ᶠ[𝓝 p] auxiliaryChartGraph β X (chartNormal X) v := h.mono fun q hq => by simp only [auxiliaryChartGraph, hq]
  rw [chartRemainder, chartRemainder, surfaceEntries_congr e, vjet_congr h]

/-- **The auxiliary graphs of small heights are immersed, uniformly on patches.** -/
theorem exists_patch_area {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {Z : Set Phase} (hZ : IsCompact Z) (hZV : Z ⊆ V) {M c r₀ : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (r B : ℝ) (P : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient), 0 < r → r ≤ r₀ → PatchBounds Z M c B D h r P Y →
      ∀ p ∈ D, ∀ u : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 u p → ‖vjet u p‖ ≤ ρ * r → u p ∈ ball (0 : ℝ) η ∧
        0 < gdet (surfaceEntries (auxiliaryChartGraph β (fun q => P + r • Y q) (chartNormal fun q => P + r • Y q) u) p) := by
  obtain ⟨E, hE, h0, ex⟩ := exists_expansion_zero fl hβ
  have hS := scaledDomain_isOpen (η := η) fl.2.1
  obtain ⟨ρ, -, hρ, -, dom, -⟩ := exists_patch_bound hS hE h0 (patchSet_isCompact hZ M c r₀) fun a ha => ⟨⟨hZV ha.2.2, by simpa using fl.1⟩, hc.trans_le ha.2.1⟩
  refine ⟨ρ, hρ, fun D h r B P Y hr hr₀ b p hp u hu ju => ?_⟩
  let X : ℝ × ℝ → ExteriorAmbient := fun q => P + r • Y q
  let n : ℝ × ℝ → ExteriorAmbient := fun q => (Ω (X q))⁻¹ • chartNormal X q
  have hY := b.smooth p hp
  have hY2 : ContDiffAt ℝ 2 Y p := hY.of_le (by norm_num)
  have hX : ContDiffAt ℝ 3 X p := contDiffAt_const.add (hY.const_smul r)
  have injX : Function.Injective (fderiv ℝ X p) := by
    rw [(chartNormal_scale hr P (hY.differentiableAt (by norm_num))).1]
    exact (smul_right_injective _ hr.ne').comp (b.immersed p hp)
  have hn : ContDiffAt ℝ 2 n p := ((inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp p (hX.of_le (by norm_num))).smul (chartNormal_contDiffAt hX injX)
  have hw : ContDiffAt ℝ 2 (fun q => r⁻¹ * u q) p := contDiffAt_const.mul hu
  have ruw (q : ℝ × ℝ) : r * (r⁻¹ * u q) = u q := mul_inv_cancel_left₀ hr.ne' _
  have d := dom _ (b.mem_patchSet hM hr hr₀ hp) (r⁻¹ • vjet u p) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_comm]; exact ju)
  have mem : ((r, P), ((Y p, n p), r⁻¹ * u p)) ∈ scaledDomain η V := d.1
  have hup : u p ∈ ball (0 : ℝ) η := by have := mem.2; rwa [ruw] at this
  have hV : (X p, n p) ∈ V := hZV (b.phase p hp)
  refine ⟨hup, ?_⟩
  let G : ℝ × ℝ → ExteriorAmbient := fun q => E ((r, P), ((Y q, n q), r⁻¹ * u q))
  have g : auxiliaryChartGraph β X (chartNormal X) u =ᶠ[𝓝 p] fun q => P + r • G q := by
    filter_upwards [(hX.continuousAt.prodMk hn.continuousAt).eventually (fl.2.1.mem_nhds hV), hu.continuousAt.eventually (isOpen_ball.mem_nhds hup)] with q h1 h2
    have := ex r P (Y q) (n q) (r⁻¹ * u q) h1 (by rw [ruw]; exact h2)
    rw [ruw] at this
    exact this
  have hc' : ContDiffAt ℝ 2 (fun q => ((Y q, n q), r⁻¹ * u q)) p := (hY2.prodMk hn).prodMk hw
  have hEp : ContDiffAt ℝ 2 E ((r, P), ((Y p, n p), r⁻¹ * u p)) := (hE.contDiffAt (hS.mem_nhds mem)).of_le (by simp)
  have hG : ContDiffAt ℝ 2 G p := ContDiffAt.comp p (g := E) hEp (contDiffAt_const.prodMk hc')
  have jG : vjet G p = compJet E (r, P) fun m => ((vjet Y p m, vjet n p m), (r⁻¹ • vjet u p) m) := by
    refine (vjet_comp (E := E) (κ := (r, P)) hEp hc').trans (congrArg _ (funext fun m => ?_))
    rw [vjet_prodMk (hY2.prodMk hn) hw m, vjet_prodMk hY2 hn m, vjet_const_mul hu]
  have pos : 0 < gdet (vecEntries (vjet G p)) := by rw [jG]; exact d.2
  have cG : crossOf (fderiv ℝ G p) ≠ 0 := fun z => by
    have := gdet_chart G p
    rw [z, norm_zero, zero_pow two_ne_zero] at this
    exact pos.ne' this
  have inj : Function.Injective (fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) u) p) := by
    rw [g.fderiv_eq, (chartNormal_scale hr P (hG.differentiableAt (by norm_num))).1]
    exact (smul_right_injective _ hr.ne').comp (injective_of_cross cG)
  exact gdet_chart_pos inj

/-- A local inverse of a change of coordinates. -/
theorem exists_local_inverse {ψ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hψ : ContDiffAt ℝ 3 ψ p) (hJ : planeJac ψ p ≠ 0) : ∃ φ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ 3 φ (ψ p) ∧ ∀ᶠ q in 𝓝 p, φ (ψ q) = q := by
  have inj : Function.Injective (fderiv ℝ ψ p) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have b : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [b, map_add, map_smul, map_smul] at hw
    have e1 := congrArg Prod.fst hw
    have e2 := congrArg Prod.snd hw
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e1 e2
    have z1 : planeJac ψ p * w.1 = 0 := by unfold planeJac; linear_combination (fderiv ℝ ψ p (0, 1)).2 * e1 - (fderiv ℝ ψ p (0, 1)).1 * e2
    have z2 : planeJac ψ p * w.2 = 0 := by unfold planeJac; linear_combination (fderiv ℝ ψ p (1, 0)).1 * e2 - (fderiv ℝ ψ p (1, 0)).2 * e1
    exact Prod.ext ((mul_eq_zero.mp z1).resolve_left hJ) ((mul_eq_zero.mp z2).resolve_left hJ)
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) inj).toContinuousLinearEquiv
  have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ ψ p := by ext <;> rfl
  have hd : HasFDerivAt ψ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by rw [he]; exact (hψ.differentiableAt (by norm_num)).hasFDerivAt
  exact ⟨hψ.localInverse hd (by norm_num), hψ.to_localInverse hd (by norm_num), (hψ.hasStrictFDerivAt' hd (by norm_num)).eventually_left_inverse⟩

/-- **The quadratic estimate in other coordinates.** `ρ` and `K` depend only on the flow and on the bounds `M, c, r₀, B` of the chart and `N, d, L` of the change of coordinates. -/
theorem exists_transfer_estimate {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {M c r₀ B N d L : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) (hN : 0 ≤ N) (hd : 0 < d) (hL : 1 ≤ L) (hV : unitPhases (M + r₀ * M) ⊆ V) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (D D' : Set (ℝ × ℝ)) (h h' : ℝ × ℝ → ℝ × ℝ → ℝ) (r : ℝ) (P : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (ψ : ℝ × ℝ → ℝ × ℝ), (∀ x y, 0 ≤ h x y) → (∀ x y, 0 ≤ h' x y) →
      0 < r → r ≤ r₀ → ChartBounds M c B D' h' r P Y → (∀ p ∈ D, ψ p ∈ D') → (∀ p ∈ D, ∀ q ∈ D, h' (ψ p) (ψ q) ≤ L * h p q) → (∀ p ∈ D, ContDiffAt ℝ 3 ψ p) → VB D h N (vjet ψ) →
      (∀ p ∈ D, d ≤ planeJac ψ p) → ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
        m ≤ ρ * r → m' ≤ ρ * r → VB D h m (vjet w) → VB D h m' (vjet w') → VB D h e (fun p => vjet w p - vjet w' p) →
        HB D h (K / r * ((m + m') * e)) fun p => chartRemainder β (fun q => P + r • Y (ψ q)) r w p - chartRemainder β (fun q => P + r • Y (ψ q)) r w' p := by
  obtain ⟨M', B', hM', hB', pb⟩ := exists_patchBounds (r₀ := r₀) hM hc hB
  have hZ := unitPhases_isCompact (M + r₀ * M)
  obtain ⟨ρ₁, K, hρ₁, hK, est⟩ := exists_patch_estimate_along fl hβ hZ hV (r₀ := r₀) hM' hc hL
  obtain ⟨ρ₂, hρ₂, area⟩ := exists_patch_area fl hβ hZ hV (r₀ := r₀) hM' hc
  obtain ⟨T, hT, tr⟩ := exists_jet_transfer hN hd
  have T0 : 0 < T := one_pos.trans_le hT
  have L0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨min ρ₁ ρ₂ / T, K * (2 + B' * L) * T ^ 2, by positivity, by positivity, ?_⟩
  intro D D' h h' r P Y ψ hh hh' hr hr₀ cb maps hψh hψ jψ hJ w w' m m' e hw hw' hm hm' he hmρ hmρ' jw jw' jd
  have b := pb D' h' r P Y hh' hr hr₀ cb
  have J0 (p) (hp : p ∈ D) : 0 < planeJac ψ p := hd.trans_le (hJ p hp)
  have loc : ∀ p ∈ D, ∃ φ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ 3 φ (ψ p) ∧ ∀ᶠ q in 𝓝 p, φ (ψ q) = q := fun p hp => exists_local_inverse (hψ p hp) (J0 p hp).ne'
  choose! φ hφ inv using loc
  have thr {k : ℝ} (hk : k ≤ min ρ₁ ρ₂ / T * r) : T * k ≤ min ρ₁ ρ₂ * r := by
    have := mul_le_mul_of_nonneg_left hk T0.le
    rwa [show T * (min ρ₁ ρ₂ / T * r) = min ρ₁ ρ₂ * r by field_simp] at this
  -- the height in the first chart, near the image of a point
  have cu {w : ℝ × ℝ → ℝ} (hw : ∀ p ∈ D, ContDiffAt ℝ 2 w p) (p) (hp : p ∈ D) : ContDiffAt ℝ 2 (fun x => w (φ p x)) (ψ p) := by
    refine ContDiffAt.comp (ψ p) (g := w) ?_ ((hφ p hp).of_le (by norm_num))
    rw [(inv p hp).self_of_nhds]; exact hw p hp
  have near {w : ℝ × ℝ → ℝ} (p) (hp : p ∈ D) : w =ᶠ[𝓝 p] fun q => w (φ p (ψ q)) := (inv p hp).mono fun q hq => (congrArg w hq).symm
  have ju {w : ℝ × ℝ → ℝ} (hw : ∀ p ∈ D, ContDiffAt ℝ 2 w p) (p) (hp : p ∈ D) : vjet (fun x => w (φ p x)) (ψ p) = jetInv (vjet ψ p) (vjet w p) := by
    rw [vjet_congr (near (w := w) p hp), vjet_comp_height (cu hw p hp) ((hψ p hp).of_le (by norm_num)), jetInv_apply (c := vjet ψ p) (J0 p hp).ne']
  have vb {f g : ℝ × ℝ → Fin 6 → ℝ} {k : ℝ} (hf : VB D h k f) (e : ∀ p ∈ D, g p = jetInv (vjet ψ p) (f p)) : VB D h (T * k) g := by
    have t := tr D h ψ hh jψ hJ f k hf
    exact ⟨fun p hp => by rw [e p hp]; exact t.bound p hp, fun p hp q hq => by rw [e p hp, e q hq]; exact t.incr p hp q hq⟩
  have v1 := vb jw (ju hw)
  have v2 := vb jw' (ju hw')
  have v3 := vb (g := fun p => vjet (fun x => w (φ p x)) (ψ p) - vjet (fun x => w' (φ p x)) (ψ p)) jd fun p hp => by rw [ju hw p hp, ju hw' p hp, map_sub]
  have small {k : ℝ} (hk : k ≤ min ρ₁ ρ₂ / T * r) : T * k ≤ ρ₁ * r := (thr hk).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have small2 {k : ℝ} (hk : k ≤ min ρ₁ ρ₂ / T * r) : T * k ≤ ρ₂ * r := (thr hk).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have fin := est D D' h h' r B' P Y ψ hh hr hr₀ hB' b maps hψh (fun p x => w (φ p x)) (fun p x => w' (φ p x)) (T * m) (T * m') (T * e) (cu hw) (cu hw') (by positivity) (by positivity) (by positivity)
    (small hmρ) (small hmρ') v1 v2 v3
  have eq {w : ℝ × ℝ → ℝ} {k : ℝ} (hw : ∀ p ∈ D, ContDiffAt ℝ 2 w p) (hk : k ≤ min ρ₁ ρ₂ / T * r) (v : VB D h (T * k) fun p => vjet (fun x => w (φ p x)) (ψ p)) (p) (hp : p ∈ D) :
      chartRemainder β (fun q => P + r • Y q) r (fun x => w (φ p x)) (ψ p) = chartRemainder β (fun q => P + r • Y (ψ q)) r w p := by
    obtain ⟨a1, a2⟩ := area D' h' r B' P Y hr hr₀ b (ψ p) (maps p hp) _ (cu hw p hp) ((v.bound p hp).trans (small2 hk))
    have hX : ContDiffAt ℝ 3 (fun q => P + r • Y q) (ψ p) := contDiffAt_const.add ((b.smooth _ (maps p hp)).const_smul r)
    have injX : Function.Injective (fderiv ℝ (fun q => P + r • Y q) (ψ p)) := by
      rw [(chartNormal_scale hr P ((b.smooth _ (maps p hp)).differentiableAt (by norm_num))).1]
      exact (smul_right_injective _ hr.ne').comp (b.immersed _ (maps p hp))
    rw [chartRemainder_congr (near (w := w) p hp)]
    exact (chartRemainder_comp fl hβ hX injX (hψ p hp) (J0 p hp) (b.exterior _ (maps p hp)) (hV (b.phase _ (maps p hp))) (cu hw p hp) a1 a2 r).symm
  refine (fin.congr fun p hp => ?_).mono hh (le_of_eq ?_)
  · rw [eq hw hmρ v1 p hp, eq hw' hmρ' v2 p hp]
  · ring


end Steklov.Realization.Nonlinear
