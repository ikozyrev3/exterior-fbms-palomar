module

public import SteklovLean.Realization.Nonlinear.ExteriorFlow
public import SteklovLean.Realization.Nonlinear.TransferEstimate

@[expose] public section

/-! **The quadratic estimate far from the sphere**, for lem:nonlinear: the outer parts of the sheets and the ends. There `Ω = 1` and the auxiliary flow is straight, so the remainder is invariant under
translations and homogeneous under dilations of space. A patch of any size `R`, at any distance, is moved to a patch of size one at a fixed place. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

theorem straight_omega {x : ExteriorAmbient} (hx : 3 ≤ ‖x‖) : W x = 1 ∧ Ω x = 1 := by
  refine ⟨omega_eq_one hx, ?_⟩
  unfold articleSectionTwoAuxiliaryAmbientOmega articleSectionTwoAuxiliaryAmbientOmegaProfile
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ ‖x‖ - 2 by linarith)]
  simp

theorem crossOf_smul (r : ℝ) (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) : crossOf (r • D) = r ^ 2 • crossOf D := by
  ext i
  fin_cases i <;> simp [crossOf, articleAmbientCross, cross_apply] <;> ring

theorem unitCross_smul {r : ℝ} (hr : 0 < r) (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) : unitCross (r • D) = unitCross D := by
  have h : r ^ 2 ≠ 0 := by positivity
  rw [unitCross, unitCross, crossOf_smul, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
  congr 1
  field_simp

theorem fderiv_smul_real {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (r : ℝ) (f : ℝ × ℝ → G) (q : ℝ × ℝ) : fderiv ℝ (fun x => r • f x) q = r • fderiv ℝ f q := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · by_cases h : DifferentiableAt ℝ f q
    · exact (h.hasFDerivAt.const_smul r).fderiv
    · rw [fderiv_zero_of_not_differentiableAt h, smul_zero]
      refine fderiv_zero_of_not_differentiableAt fun h' => h ?_
      have := h'.const_smul r⁻¹
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp [smul_smul, inv_mul_cancel₀ hr]

theorem vjet_smul_real (r : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : vjet (fun q => r * f q) p = r • vjet f p := by
  have h1 : fderiv ℝ (fun q => r * f q) = fun q => r • fderiv ℝ f q := funext fun q => fderiv_smul_real r f q
  have h2 : fderiv ℝ (fderiv ℝ fun q => r * f q) p = r • fderiv ℝ (fderiv ℝ f) p := by rw [h1]; exact fderiv_smul_real r (fderiv ℝ f) p
  funext m
  fin_cases m
  exacts [rfl, congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (1, 0)) (congrFun h1 p), congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (0, 1)) (congrFun h1 p),
    congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ => T (1, 0) (1, 0)) h2, congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ => T (0, 1) (1, 0)) h2,
    congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ => T (0, 1) (0, 1)) h2]

/-- A homothety of the chart. -/
theorem fderiv_homothety (X : ℝ × ℝ → ExteriorAmbient) (P P' : ExteriorAmbient) {r : ℝ} (hr : r ≠ 0) : fderiv ℝ (fun q => P' + r • (X q - P)) = fun q => r • fderiv ℝ X q := by
  funext q
  rw [fderiv_const_add, fderiv_smul_real, fderiv_sub_const]

theorem vjet_homothety (X : ℝ × ℝ → ExteriorAmbient) (P P' : ExteriorAmbient) {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) (m : Fin 5) :
    vjet (fun q => P' + r • (X q - P)) p m.succ = r • vjet X p m.succ := by
  have h1 := fderiv_homothety X P P' hr
  have h2 : fderiv ℝ (fderiv ℝ fun q => P' + r • (X q - P)) p = r • fderiv ℝ (fderiv ℝ X) p := by rw [h1]; exact fderiv_smul_real r (fderiv ℝ X) p
  fin_cases m
  exacts [congrArg (fun T : ℝ × ℝ →L[ℝ] ExteriorAmbient => T (1, 0)) (congrFun h1 p), congrArg (fun T : ℝ × ℝ →L[ℝ] ExteriorAmbient => T (0, 1)) (congrFun h1 p),
    congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ExteriorAmbient => T (1, 0) (1, 0)) h2, congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ExteriorAmbient => T (0, 1) (1, 0)) h2,
    congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ExteriorAmbient => T (0, 1) (0, 1)) h2]

theorem entries_homothety (X : ℝ × ℝ → ExteriorAmbient) (P P' : ExteriorAmbient) {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) (i : Fin 3 × Fin 5) :
    surfaceEntries (fun q => P' + r • (X q - P)) p (.inl i) = r * surfaceEntries X p (.inl i) := by
  obtain ⟨k, j⟩ := i
  change jetOf _ k j.succ p = r * jetOf _ k j.succ p
  rw [jetOf_eq_vjet, jetOf_eq_vjet, vjet_homothety X P P' hr]
  rfl

/-- In the straight region the graph is the Euclidean normal graph. -/
theorem straight_graph {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) {X : ℝ × ℝ → ExteriorAmbient} {w : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (hX : 13 / 4 < ‖X q‖) (hn : ‖chartNormal X q‖ = 1) (hw : |w q| < η) (hw' : |w q| < 1 / 32) :
    auxiliaryChartGraph β X (chartNormal X) w q = X q + w q • chartNormal X q := by
  have o := (straight_omega (by linarith : 3 ≤ ‖X q‖)).2
  have m := hV (X q) (chartNormal X q) (by linarith) hn
  rw [o, inv_one, one_smul] at m
  change (β ((X q, (Ω (X q))⁻¹ • chartNormal X q), w q)).1 = _
  rw [o, inv_one, one_smul, flow_straight fl m hX (by rw [hn]; linarith) hw hw']

/-- **Homogeneity of the remainder in the straight region.** -/
theorem chartRemainder_homothety {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {X : ℝ × ℝ → ExteriorAmbient} {P P' : ExteriorAmbient} {R : ℝ} (hR : 0 < R) {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : ∀ᶠ q in 𝓝 p, 13 / 4 < ‖X q‖ ∧ 13 / 4 < ‖P' + R⁻¹ • (X q - P)‖ ∧ ‖chartNormal X q‖ = 1 ∧ (|w q| < η ∧ |w q| < 1 / 32) ∧ |R⁻¹ * w q| < η ∧ |R⁻¹ * w q| < 1 / 32) (hη : 0 < η) :
    Nonlinear.chartRemainder β X R w p = R * Nonlinear.chartRemainder β (fun q => P' + R⁻¹ • (X q - P)) 1 (fun q => R⁻¹ * w q) p := by
  let X' := fun q => P' + R⁻¹ • (X q - P)
  have R0 : R⁻¹ ≠ 0 := by positivity
  have nn : chartNormal X' = chartNormal X := by
    funext q
    simp only [chartNormal, X']
    rw [fderiv_homothety X P P' R0]
    exact unitCross_smul (by positivity) _
  have g (v : ℝ × ℝ → ℝ) (hv : ∀ᶠ q in 𝓝 p, (|v q| < η ∧ |v q| < 1 / 32) ∧ |R⁻¹ * v q| < η ∧ |R⁻¹ * v q| < 1 / 32) :
      R⁻¹ * mean (surfaceEntries (auxiliaryChartGraph β X' (chartNormal X') fun q => R⁻¹ * v q) p) = mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) v) p) := by
    have e : (auxiliaryChartGraph β X' (chartNormal X') fun q => R⁻¹ * v q) =ᶠ[𝓝 p] fun q => P' + R⁻¹ • (auxiliaryChartGraph β X (chartNormal X) v q - P) := by
      filter_upwards [h, hv] with q ⟨a1, a2, a3, _⟩ ⟨⟨b1, b2⟩, b3, b4⟩
      rw [straight_graph fl hV a1 a3 b1 b2, straight_graph (X := X') fl hV a2 (by rw [nn]; exact a3) b3 b4, nn]
      simp only [X', mul_smul]
      module
    rw [surfaceEntries_congr e]
    exact mean_scale (by positivity) (entries_homothety _ P P' R0 p)
  have g1 := g w (h.mono fun q hq => hq.2.2.2)
  have g0 := g (fun _ => 0) (Eventually.of_forall fun q => by simp [hη])
  have o1 : (fun q => scalarEmb (W (X' q))) =ᶠ[𝓝 p] fun q => scalarEmb (W (X q)) := h.mono fun q hq => by
    change scalarEmb (W (X' q)) = scalarEmb (W (X q))
    rw [(straight_omega (x := X' q) (by linarith [hq.2.1])).1, (straight_omega (x := X q) (by linarith [hq.1])).1]
  have c : conjJacobi (surfaceEntries X' p) (vjet (fun q => R⁻¹ * w q) p) = R * conjJacobi (surfaceEntries X p) (vjet w p) := by
    have hw (j : Fin 6) : surfaceEntries X' p (.inr j) = surfaceEntries X p (.inr j) := by
      have b1 := o1.fderiv (𝕜 := ℝ)
      have b2 := b1.fderiv (𝕜 := ℝ)
      change jetOf (fun q => scalarEmb (W (X' q))) 0 j p = jetOf (fun q => scalarEmb (W (X q))) 0 j p
      fin_cases j <;> simp [jetOf, o1.eq_of_nhds, b1.eq_of_nhds, b2.eq_of_nhds]
    have v : vjet (fun q => R⁻¹ * w q) p = fun m => R⁻¹ * vjet w p m := vjet_smul_real R⁻¹ w p
    have gp : 0 < gdet (surfaceEntries X p) := by
      have n := h.self_of_nhds.2.2.1
      rw [gdet_chart]
      refine pow_pos (norm_pos_iff.mpr fun z => ?_) 2
      rw [chartNormal, unitCross, z, smul_zero, norm_zero] at n
      exact one_ne_zero n.symm
    have s := conjJacobi_scale hR (entries_homothety X P P' R0 p) hw gp (vjet w p)
    have l : conjJacobi (surfaceEntries X' p) (fun m => R⁻¹ * vjet w p m) = R⁻¹ * conjJacobi (surfaceEntries X' p) (vjet w p) := by
      simp only [conjJacobi, Jets.jacobi, prodJet, Matrix.cons_val]; ring
    rw [v, l]
    first
      | (rw [s]; field_simp)
      | (rw [← s]; field_simp)
  have hp := h.self_of_nhds
  have w1 : W (X p) = 1 := (straight_omega (by linarith [hp.1])).1
  have w1' : W (X' p) = 1 := (straight_omega (x := X' p) (by linarith [hp.2.1])).1
  change _ = R * Nonlinear.chartRemainder β X' 1 (fun q => R⁻¹ * w q) p
  simp only [Nonlinear.chartRemainder]
  rw [c, w1, w1', ← g1, ← g0]
  simp only [mul_zero]
  field_simp

/-- **Reduction of the straight region to a fixed place.** An estimate at the scale one for `P' + Y` gives the estimate at the scale `R` for `P + R Y`, for heights smaller than the time of the flow. -/
theorem straight_reduction {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {ρ K : ℝ} (hρ : 0 < ρ) {D : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ → ℝ} {R : ℝ} {P P' : ExteriorAmbient} {Y : ℝ × ℝ → ExteriorAmbient}
    (hD : IsOpen D) (hR : 0 < R) (im : ∀ p ∈ D, crossOf (fderiv ℝ Y p) ≠ 0) (far : ∀ p ∈ D, 13 / 4 < ‖P + R • Y p‖ ∧ 13 / 4 < ‖P' + Y p‖)
    (est : ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) →
        0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ * 1 → m' ≤ ρ * 1 → VB D h m (vjet w) → VB D h m' (vjet w') → VB D h e (fun p => vjet w p - vjet w' p) →
        HB D h (K / 1 * ((m + m') * e)) fun p => Nonlinear.chartRemainder β (fun q => P' + (1 : ℝ) • Y q) 1 w p - Nonlinear.chartRemainder β (fun q => P' + (1 : ℝ) • Y q) 1 w' p) :
    ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) →
        0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ min ρ (min (η / 2) (1 / 64)) → m' ≤ min ρ (min (η / 2) (1 / 64)) → m ≤ min ρ (min (η / 2) (1 / 64)) * R → m' ≤ min ρ (min (η / 2) (1 / 64)) * R → VB D h m (vjet w) → VB D h m' (vjet w') → VB D h e (fun p => vjet w p - vjet w' p) →
        HB D h (K / R * ((m + m') * e)) fun p => Nonlinear.chartRemainder β (fun q => P + R • Y q) R w p - Nonlinear.chartRemainder β (fun q => P + R • Y q) R w' p := by
  intro w w' m m' e hw hw' hm hm' he hmρ hmρ' hmR hmR' jw jw' jd
  have R0 : 0 < R := hR
  have Ri0 : 0 < R⁻¹ := by positivity
  have vs (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : vjet (fun q => R⁻¹ * v q) p = R⁻¹ • vjet v p := vjet_smul_real R⁻¹ v p
  have sc {f : ℝ × ℝ → Fin 6 → ℝ} {k : ℝ} (hf : VB D h k f) : VB D h (R⁻¹ * k) fun p => R⁻¹ • f p :=
    ⟨fun p hp => by rw [norm_smul, Real.norm_of_nonneg Ri0.le]; exact mul_le_mul_of_nonneg_left (hf.bound p hp) Ri0.le,
      fun p hp q hq => by rw [← smul_sub, norm_smul, Real.norm_of_nonneg Ri0.le, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.incr p hp q hq) Ri0.le⟩
  have key (v : ℝ × ℝ → ℝ) (k : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ min ρ (min (η / 2) (1 / 64))) (hk' : R⁻¹ * k ≤ min ρ (min (η / 2) (1 / 64))) (jv : VB D h k (vjet v)) (p) (hp : p ∈ D) :
      Nonlinear.chartRemainder β (fun q => P + R • Y q) R v p = R * Nonlinear.chartRemainder β (fun q => P' + (1 : ℝ) • Y q) 1 (fun q => R⁻¹ * v q) p := by
    have hη' : 0 < η := hη
    have ee : (fun q => P' + (1 : ℝ) • Y q) = fun q => P' + R⁻¹ • ((P + R • Y q) - P) := by
      funext q; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ R0.ne']
    rw [ee]
    refine chartRemainder_homothety (X := fun q => P + R • Y q) fl hV R0 ?_ hη
    filter_upwards [hD.mem_nhds hp] with q hq
    have k1 : |v q| ≤ k := (norm_le_pi_norm (vjet v q) 0).trans (jv.bound q hq)
    have k2 : k ≤ η / 2 := hk.trans ((min_le_right _ _).trans (min_le_left _ _))
    have k3 : k ≤ 1 / 64 := hk.trans ((min_le_right _ _).trans (min_le_right _ _))
    have k4 : |R⁻¹ * v q| ≤ R⁻¹ * k := by rw [abs_mul, abs_of_pos Ri0]; exact mul_le_mul_of_nonneg_left k1 Ri0.le
    have k5 : R⁻¹ * k ≤ η / 2 := hk'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have k6 : R⁻¹ * k ≤ 1 / 64 := hk'.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨(far q hq).1, ?_, ?_, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ R0.ne', one_smul]; exact (far q hq).2
    · have f : fderiv ℝ (fun q => P + R • Y q) q = R • fderiv ℝ Y q := by rw [fderiv_const_add, fderiv_smul_real]
      rw [chartNormal, f, unitCross_smul R0, unitCross, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ fun z => im q hq (norm_eq_zero.mp z)
  have small {k : ℝ} (hk : k ≤ min ρ (min (η / 2) (1 / 64)) * R) : R⁻¹ * k ≤ min ρ (min (η / 2) (1 / 64)) := by
    rw [inv_mul_le_iff₀ R0, mul_comm]; exact hk
  have small' {k : ℝ} (hk : k ≤ min ρ (min (η / 2) (1 / 64)) * R) : R⁻¹ * k ≤ ρ * 1 := by
    rw [mul_one]; exact (small hk).trans (min_le_left _ _)
  have t := est (fun q => R⁻¹ * w q) (fun q => R⁻¹ * w' q) (R⁻¹ * m) (R⁻¹ * m') (R⁻¹ * e) (fun p hp => contDiffAt_const.mul (hw p hp)) (fun p hp => contDiffAt_const.mul (hw' p hp))
    (by positivity) (by positivity) (by positivity) (small' hmR) (small' hmR')
    ⟨fun p hp => by rw [vs]; exact (sc jw).bound p hp, fun p hp q hq => by rw [vs, vs]; exact (sc jw).incr p hp q hq⟩
    ⟨fun p hp => by rw [vs]; exact (sc jw').bound p hp, fun p hp q hq => by rw [vs, vs]; exact (sc jw').incr p hp q hq⟩
    ⟨fun p hp => by rw [vs, vs, ← smul_sub]; exact (sc jd).bound p hp, fun p hp q hq => by simp only [vs, ← smul_sub]; have := (sc jd).incr p hp q hq; rwa [← smul_sub] at this⟩
  have q : K / R * ((m + m') * e) = R * (K / 1 * ((R⁻¹ * m + R⁻¹ * m') * (R⁻¹ * e))) := by field_simp
  rw [q]
  refine ⟨fun p hp => ?_, fun p hp p' hp' => ?_⟩
  · rw [key w m hm hmρ (small hmR) jw p hp, key w' m' hm' hmρ' (small hmR') jw' p hp, ← mul_sub, abs_mul, abs_of_pos R0]
    exact mul_le_mul_of_nonneg_left (t.bound p hp) R0.le
  · rw [key w m hm hmρ (small hmR) jw p hp, key w' m' hm' hmρ' (small hmR') jw' p hp, key w m hm hmρ (small hmR) jw p' hp', key w' m' hm' hmρ' (small hmR') jw' p' hp', ← mul_sub, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos R0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (t.incr p hp p' hp') R0.le

/-- **The quadratic estimate in the straight region**: `X = P + R Y`, with `R > 0` and `P` of any size. `Y` has the bounds of a patch at a fixed place `P'`. The heights are smaller than the time of the flow. -/
theorem exists_straight_estimate {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {M c B : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (R : ℝ) (P P' : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient), IsOpen D → (∀ x y, 0 ≤ h x y) → 0 < R →
      ChartBounds M c B D h 1 P' Y → (∀ p ∈ D, 13 / 4 < ‖P + R • Y p‖ ∧ 13 / 4 < ‖P' + Y p‖) → ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) →
        0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → m ≤ ρ * R → m' ≤ ρ * R → VB D h m (vjet w) → VB D h m' (vjet w') → VB D h e (fun p => vjet w p - vjet w' p) →
        HB D h (K / R * ((m + m') * e)) fun p => Nonlinear.chartRemainder β (fun q => P + R • Y q) R w p - Nonlinear.chartRemainder β (fun q => P + R • Y q) R w' p := by
  have hZ : unitPhases (M + 1 * M) ⊆ V := by
    rintro _ ⟨⟨x, n⟩, ⟨⟨-, hx⟩, hn⟩, rfl⟩
    exact hV x n hx (mem_sphere_zero_iff_norm.mp hn)
  obtain ⟨ρ, K, hρ, hK, est⟩ := exists_chart_estimate fl hβ (r₀ := 1) hM hc hB hZ
  refine ⟨min ρ (min (η / 2) (1 / 64)), K, by positivity, hK, ?_⟩
  intro D h R P P' Y hD hh hR b far
  refine straight_reduction fl hη hV hρ hD hR (fun p hp z => ?_) far (est D h 1 P' Y hh one_pos le_rfl b)
  have a := b.area p hp
  rw [z] at a
  norm_num at a
  linarith

/-- **The straight region in other coordinates**: `X = P + R (Y ∘ ψ)`, where `ψ` has a bounded 2-jet and only three derivatives. -/
theorem exists_straight_transfer {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {M c B N d L : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) (hN : 0 ≤ N) (hd : 0 < d) (hL : 1 ≤ L) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (D D' : Set (ℝ × ℝ)) (h h' : ℝ × ℝ → ℝ × ℝ → ℝ) (R : ℝ) (P P' : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (ψ : ℝ × ℝ → ℝ × ℝ), IsOpen D → (∀ x y, 0 ≤ h x y) → (∀ x y, 0 ≤ h' x y) → 0 < R →
      ChartBounds M c B D' h' 1 P' Y → (∀ p ∈ D, ψ p ∈ D') → (∀ p ∈ D, ∀ q ∈ D, h' (ψ p) (ψ q) ≤ L * h p q) → (∀ p ∈ D, ContDiffAt ℝ 3 ψ p) → VB D h N (vjet ψ) → (∀ p ∈ D, d ≤ planeJac ψ p) →
      (∀ p ∈ D, 13 / 4 < ‖P + R • Y (ψ p)‖ ∧ 13 / 4 < ‖P' + Y (ψ p)‖) → ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) →
        0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → m ≤ ρ * R → m' ≤ ρ * R → VB D h m (vjet w) → VB D h m' (vjet w') → VB D h e (fun p => vjet w p - vjet w' p) →
        HB D h (K / R * ((m + m') * e)) fun p => Nonlinear.chartRemainder β (fun q => P + R • Y (ψ q)) R w p - Nonlinear.chartRemainder β (fun q => P + R • Y (ψ q)) R w' p := by
  have hZ : unitPhases (M + 1 * M) ⊆ V := by
    rintro _ ⟨⟨x, n⟩, ⟨⟨-, hx⟩, hn⟩, rfl⟩
    exact hV x n hx (mem_sphere_zero_iff_norm.mp hn)
  obtain ⟨ρ, K, hρ, hK, est⟩ := exists_transfer_estimate fl hβ (r₀ := 1) hM hc hB hN hd hL hZ
  refine ⟨min ρ (min (η / 2) (1 / 64)), K, by positivity, hK, ?_⟩
  intro D D' h h' R P P' Y ψ hD hh hh' hR b maps hψh hψ jψ hJ far
  refine straight_reduction (Y := fun q => Y (ψ q)) fl hη hV hρ hD hR (fun p hp => ?_) far (est D D' h h' 1 P' Y ψ hh hh' one_pos le_rfl b maps hψh hψ jψ hJ)
  rw [crossOf_comp ((b.smooth _ (maps p hp)).differentiableAt (by norm_num)) ((hψ p hp).differentiableAt (by norm_num))]
  refine smul_ne_zero (hd.trans_le (hJ p hp)).ne' fun z => ?_
  have a := b.area _ (maps p hp)
  rw [z] at a
  norm_num at a
  linarith


end Steklov.Realization.Nonlinear
