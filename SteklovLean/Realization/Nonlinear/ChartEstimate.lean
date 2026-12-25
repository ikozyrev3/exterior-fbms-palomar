module

public import SteklovLean.Realization.Nonlinear.PatchEstimate

@[expose] public section

/-! **The quadratic estimate on a patch from bounds of the chart alone**, for lem:nonlinear. The jets of the auxiliary normal `Ω⁻¹ ν` and the factor `Ω` are smooth functions of the scale, the base point
and the jets of `Y` and `DY`; so `ChartBounds` (derivatives of `Y` to order three with increments, area element from below) gives `PatchBounds`, hence the estimate. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff NNReal
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient
local notation "Frame" => ExteriorAmbient × (ℝ × ℝ →L[ℝ] ExteriorAmbient)

/-- The phases `(x, Ω⁻¹ n)` with `1 ≤ |x| ≤ R`, `|n| = 1`. -/
def unitPhases (R : ℝ) : Set Phase := (fun q : Phase => (q.1, (Ω q.1)⁻¹ • q.2)) '' ((closedBall 0 R ∩ {x | 1 ≤ ‖x‖}) ×ˢ sphere 0 1)

theorem unitPhases_isCompact (R : ℝ) : IsCompact (unitPhases R) := by
  have h : Continuous fun x : ExteriorAmbient => (Ω x)⁻¹ := inverse_multiplier_smooth.continuous
  exact (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod (isCompact_sphere _ _)).image
    (continuous_fst.prodMk ((h.comp continuous_fst).smul continuous_snd))

/-- A function that is `C¹` near a compact set is bounded and Lipschitz there. -/
theorem exists_bound_lipschitz {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {f : G → H} {S A : Set G} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 1 f S) (hA : IsCompact A) (hAS : A ⊆ S) : ∃ K : ℝ, 0 ≤ K ∧ (∀ a ∈ A, ‖f a‖ ≤ K) ∧ ∀ a ∈ A, ∀ b ∈ A, ‖f a - f b‖ ≤ K * ‖a - b‖ := by
  obtain ⟨K₁, h₁⟩ := hA.exists_bound_of_continuousOn (hf.continuousOn.mono hAS)
  have hl : LocallyLipschitzOn A f := fun p hp => by
    obtain ⟨K, t, ht, h⟩ := (hf.contDiffAt (hS.mem_nhds (hAS hp))).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨K₂, h₂⟩ := hl.exists_lipschitzOnWith_of_compact hA
  exact ⟨max K₁ K₂, le_max_of_le_right K₂.2, fun a ha => (h₁ a ha).trans (le_max_left _ _),
    fun a ha b hb => (h₂.norm_sub_le ha hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

theorem injective_of_cross {D : ℝ × ℝ →L[ℝ] ExteriorAmbient} (h : crossOf D ≠ 0) : Function.Injective D := by
  refine (injective_iff_map_eq_zero D).mpr fun v hv => ?_
  have e : v.1 • D (1, 0) + v.2 • D (0, 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hv]
    congr 1
    ext <;> simp
  have c (i : Fin 3) : v.1 * D (1, 0) i + v.2 * D (0, 1) i = 0 := by simpa using congrArg (fun x : ExteriorAmbient => x i) e
  have k1 : v.1 • crossOf D = 0 := by
    ext i
    fin_cases i <;> simp [crossOf, articleAmbientCross, cross_apply, -mul_eq_zero]
    · linear_combination D (0, 1) 2 * c 1 - D (0, 1) 1 * c 2
    · linear_combination D (0, 1) 0 * c 2 - D (0, 1) 2 * c 0
    · linear_combination D (0, 1) 1 * c 0 - D (0, 1) 0 * c 1
  have k2 : v.2 • crossOf D = 0 := by
    ext i
    fin_cases i <;> simp [crossOf, articleAmbientCross, cross_apply, -mul_eq_zero]
    · linear_combination D (1, 0) 1 * c 2 - D (1, 0) 2 * c 1
    · linear_combination D (1, 0) 2 * c 0 - D (1, 0) 0 * c 2
    · linear_combination D (1, 0) 0 * c 1 - D (1, 0) 1 * c 0
  exact Prod.ext ((smul_eq_zero.mp k1).resolve_right h) ((smul_eq_zero.mp k2).resolve_right h)

theorem crossOf_contDiff : ContDiff ℝ ∞ crossOf := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  have k (v : ℝ × ℝ) (i : Fin 3) : ContDiff ℝ ∞ fun D : ℝ × ℝ →L[ℝ] ExteriorAmbient => D v i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.clm_apply contDiff_const)
  fin_cases i <;> simp only [crossOf, articleAmbientCross, cross_apply]
  exacts [((k _ 1).mul (k _ 2)).sub ((k _ 2).mul (k _ 1)), ((k _ 2).mul (k _ 0)).sub ((k _ 0).mul (k _ 2)), ((k _ 0).mul (k _ 1)).sub ((k _ 1).mul (k _ 0))]

/-- `Ω⁻¹ ν` as a function of scale, base point, position and differential. -/
def frameNormal (q : (ℝ × ExteriorAmbient) × Frame) : ExteriorAmbient := (Ω (q.1.2 + q.1.1 • q.2.1))⁻¹ • unitCross q.2.2

theorem frameNormal_smooth : IsOpen {q : (ℝ × ExteriorAmbient) × Frame | crossOf q.2.2 ≠ 0} ∧ ContDiffOn ℝ ∞ frameNormal {q | crossOf q.2.2 ≠ 0} := by
  have c : ContDiff ℝ ∞ fun q : (ℝ × ExteriorAmbient) × Frame => crossOf q.2.2 := crossOf_contDiff.comp (contDiff_snd.comp contDiff_snd)
  refine ⟨isOpen_ne_fun c.continuous continuous_const, ?_⟩
  have w : ContDiff ℝ ∞ fun q : (ℝ × ExteriorAmbient) × Frame => (Ω (q.1.2 + q.1.1 • q.2.1))⁻¹ := inverse_multiplier_smooth.comp (by fun_prop)
  exact w.contDiffOn.smul (((c.contDiffOn.norm ℝ fun q hq => hq).inv fun q hq => norm_ne_zero_iff.mpr hq).smul c.contDiffOn)

/-- The bounds of a chart `X = P + r Y` on `D`: the jets to order two of `Y` and of `DY`, with increments, and the area element from below. -/
structure ChartBounds (M c B : ℝ) (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (r : ℝ) (P : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) : Prop where
  base : ‖P‖ ≤ M
  smooth : ∀ p ∈ D, ContDiffAt ℝ 3 Y p
  area : ∀ p ∈ D, c ≤ ‖crossOf (fderiv ℝ Y p)‖ ^ 2
  exterior : ∀ p ∈ D, 1 ≤ ‖P + r • Y p‖
  chart : VB D h M (vjet Y)
  chart_incr : ∀ p ∈ D, ∀ q ∈ D, ‖vjet Y p - vjet Y q‖ ≤ B * h p q
  diff : VB D h M (vjet (fderiv ℝ Y))
  diff_incr : ∀ p ∈ D, ∀ q ∈ D, ‖vjet (fderiv ℝ Y) p - vjet (fderiv ℝ Y) q‖ ≤ B * h p q

theorem vjet_congr {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] {f g : ℝ × ℝ → C} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) : vjet f p = vjet g p := by
  have h1 := h.fderiv (𝕜 := ℝ)
  have h2 := h1.fderiv (𝕜 := ℝ)
  simp only [vjet, h.self_of_nhds, h1.self_of_nhds, h2.self_of_nhds]

theorem ChartBounds.immersed {M c B : ℝ} (hc : 0 < c) {D : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ → ℝ} {r : ℝ} {P : ExteriorAmbient} {Y : ℝ × ℝ → ExteriorAmbient} (b : ChartBounds M c B D h r P Y)
    {p : ℝ × ℝ} (hp : p ∈ D) : crossOf (fderiv ℝ Y p) ≠ 0 := fun e => by
  have := b.area p hp
  rw [e, norm_zero, zero_pow two_ne_zero] at this
  exact this.not_gt hc

/-- The jet of the auxiliary normal through the jets of `Y` and `DY`. -/
theorem vjet_normal {r : ℝ} (hr : 0 < r) {P : ExteriorAmbient} {Y : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hY : ContDiffAt ℝ 3 Y p) (hi : crossOf (fderiv ℝ Y p) ≠ 0) :
    vjet (fun q => (Ω (P + r • Y q))⁻¹ • chartNormal (fun q => P + r • Y q) q) p = compJet frameNormal (r, P) fun m => (vjet Y p m, vjet (fderiv ℝ Y) p m) := by
  have near : (fun q => (Ω (P + r • Y q))⁻¹ • chartNormal (fun q => P + r • Y q) q) =ᶠ[𝓝 p] fun q => frameNormal ((r, P), (Y q, fderiv ℝ Y q)) := by
    filter_upwards [eventually_hasFDerivAt (hY.of_le (by norm_num))] with q hq
    rw [(chartNormal_scale hr P hq.differentiableAt).2]
    rfl
  have h2 : ContDiffAt ℝ 2 Y p := hY.of_le (by norm_num)
  have h3 : ContDiffAt ℝ 2 (fderiv ℝ Y) p := hY.fderiv_right (by norm_num)
  have hF : ContDiffAt ℝ 2 frameNormal ((r, P), (Y p, fderiv ℝ Y p)) := (frameNormal_smooth.2.contDiffAt (frameNormal_smooth.1.mem_nhds hi)).of_le (by simp)
  rw [vjet_congr near, vjet_comp hF (h2.prodMk h3)]
  exact congrArg (compJet frameNormal (r, P)) (funext fun m => vjet_prodMk h2 h3 m)

/-- **Bounds of the chart give the bounds of the patch**, with constants that depend only on the bounds. -/
theorem exists_patchBounds {M c r₀ B : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) : ∃ M' B' : ℝ, 0 ≤ M' ∧ 0 ≤ B' ∧ ∀ (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (r : ℝ) (P : ExteriorAmbient)
    (Y : ℝ × ℝ → ExteriorAmbient), (∀ x y, 0 ≤ h x y) → 0 < r → r ≤ r₀ → ChartBounds M c B D h r P Y → PatchBounds (unitPhases (M + r₀ * M)) M' c B' D h r P Y := by
  have : ProperSpace ((ℝ × ExteriorAmbient) × (Fin 6 → Frame)) := FiniteDimensional.proper_real _
  have : ProperSpace ((ℝ × ExteriorAmbient) × ExteriorAmbient) := FiniteDimensional.proper_real _
  let R := max M r₀
  -- the normal
  let S₁ : Set ((ℝ × ExteriorAmbient) × (Fin 6 → Frame)) := {a | (a.1, a.2 0) ∈ {q : (ℝ × ExteriorAmbient) × Frame | crossOf q.2.2 ≠ 0}}
  have cr : Continuous fun a : (ℝ × ExteriorAmbient) × (Fin 6 → Frame) => crossOf (a.2 0).2 := crossOf_contDiff.continuous.comp (by fun_prop)
  let A₁ : Set ((ℝ × ExteriorAmbient) × (Fin 6 → Frame)) := closedBall 0 R ∩ {a | c ≤ ‖crossOf (a.2 0).2‖ ^ 2}
  have hA₁ : IsCompact A₁ := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (cr.norm.pow 2))
  have sub₁ : A₁ ⊆ S₁ := fun a ha e => by
    have : c ≤ ‖crossOf (a.2 0).2‖ ^ 2 := ha.2
    rw [e, norm_zero, zero_pow two_ne_zero] at this
    exact this.not_gt hc
  obtain ⟨K₁, k₁, n₁, l₁⟩ := exists_bound_lipschitz (f := fun a : (ℝ × ExteriorAmbient) × (Fin 6 → Frame) => compJet frameNormal a.1 a.2) (S := S₁) (isOpen_ne_fun cr continuous_const)
    (contDiffOn_pi.mpr fun m => (compJet_contDiffOn frameNormal_smooth.1 frameNormal_smooth.2 m).of_le (by simp)) hA₁ sub₁
  -- the factor
  have pc : ContDiff ℝ ∞ fun q : (ℝ × ExteriorAmbient) × ExteriorAmbient => q.1.2 + q.1.1 • q.2 := by fun_prop
  let S₂ : Set ((ℝ × ExteriorAmbient) × ExteriorAmbient) := {q | q.1.2 + q.1.1 • q.2 ≠ 0}
  let A₂ : Set ((ℝ × ExteriorAmbient) × ExteriorAmbient) := closedBall 0 R ∩ {q | 1 ≤ ‖q.1.2 + q.1.1 • q.2‖}
  have hA₂ : IsCompact A₂ := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const pc.continuous.norm)
  have sub₂ : A₂ ⊆ S₂ := fun a ha => norm_pos_iff.mp (one_pos.trans_le ha.2)
  obtain ⟨K₂, k₂, n₂, l₂⟩ := exists_bound_lipschitz (f := fun q : (ℝ × ExteriorAmbient) × ExteriorAmbient => W (q.1.2 + q.1.1 • q.2)) (S := S₂) (isOpen_ne_fun pc.continuous continuous_const)
    (fun q hq => (((articleAuxiliaryRadialOmegaAmbient_contDiffAt _ hq).comp q pc.contDiffAt).of_le (by simp)).contDiffWithinAt) hA₂ sub₂
  refine ⟨M + K₁ + K₂ + K₂ * B, B + K₁ * B, by positivity, by positivity, ?_⟩
  intro D h r P Y hh hr hr₀ b
  have hR : 0 ≤ R := hM.trans (le_max_left _ _)
  have κb : ‖((r, P) : ℝ × ExteriorAmbient)‖ ≤ R := norm_prod_le_iff.mpr ⟨(Real.norm_of_nonneg hr.le).trans_le (hr₀.trans (le_max_right _ _)), b.base.trans (le_max_left _ _)⟩
  let a : ℝ × ℝ → (ℝ × ExteriorAmbient) × (Fin 6 → Frame) := fun p => ((r, P), fun m => (vjet Y p m, vjet (fderiv ℝ Y) p m))
  have nor (p) (hp : p ∈ D) := vjet_normal hr (P := P) (b.smooth p hp) (b.immersed hc hp)
  have a₁ (p) (hp : p ∈ D) : a p ∈ A₁ := by
    refine ⟨mem_closedBall_zero_iff.mpr (norm_prod_le_iff.mpr ⟨κb, (pi_norm_le_iff_of_nonneg hR).mpr fun m => norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩), b.area p hp⟩
    exacts [(norm_le_pi_norm (vjet Y p) m).trans ((b.chart.bound p hp).trans (le_max_left _ _)), (norm_le_pi_norm (vjet (fderiv ℝ Y) p) m).trans ((b.diff.bound p hp).trans (le_max_left _ _))]
  have i₁ (p) (hp : p ∈ D) (q) (hq : q ∈ D) : ‖a p - a q‖ ≤ B * h p q := by
    have k0 : 0 ≤ B * h p q := mul_nonneg hB (hh p q)
    refine norm_prod_le_iff.mpr ⟨?_, (pi_norm_le_iff_of_nonneg k0).mpr fun m => norm_prod_le_iff.mpr
      ⟨(norm_le_pi_norm (vjet Y p - vjet Y q) m).trans (b.chart_incr p hp q hq), (norm_le_pi_norm (vjet (fderiv ℝ Y) p - vjet (fderiv ℝ Y) q) m).trans (b.diff_incr p hp q hq)⟩⟩
    change ‖((r, P) : ℝ × ExteriorAmbient) - (r, P)‖ ≤ _
    rwa [sub_self, norm_zero]
  have a₂ (p) (hp : p ∈ D) : ((r, P), Y p) ∈ A₂ :=
    ⟨mem_closedBall_zero_iff.mpr (norm_prod_le_iff.mpr ⟨κb, (norm_le_pi_norm (vjet Y p) 0).trans ((b.chart.bound p hp).trans (le_max_left _ _))⟩), b.exterior p hp⟩
  have s1 : 0 ≤ K₂ * B := mul_nonneg k₂ hB
  have s2 : 0 ≤ K₁ * B := mul_nonneg k₁ hB
  have Mle {x : ℝ} (hx : x ≤ M) : x ≤ M + K₁ + K₂ + K₂ * B := by linarith
  have Ble {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ B * y) : x ≤ (B + K₁ * B) * y := by nlinarith [mul_nonneg s2 hy]
  constructor
  · exact Mle b.base
  · exact b.smooth
  · exact fun p hp => injective_of_cross (b.immersed hc hp)
  · exact fun p hp => (b.area p hp).trans_eq (gdet_chart Y p).symm
  · exact b.exterior
  · intro p hp
    have hd : DifferentiableAt ℝ Y p := (b.smooth p hp).differentiableAt (by norm_num)
    refine ⟨(P + r • Y p, chartNormal (fun q => P + r • Y q) p), ⟨⟨mem_closedBall_zero_iff.mpr ?_, b.exterior p hp⟩, mem_sphere_zero_iff_norm.mpr ?_⟩, rfl⟩
    · refine (norm_add_le _ _).trans (add_le_add b.base ?_)
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul hr₀ ((norm_le_pi_norm (vjet Y p) 0).trans (b.chart.bound p hp)) (norm_nonneg _) (hr.le.trans hr₀)
    · rw [(chartNormal_scale hr P hd).2]
      exact unitCross_norm (injective_of_cross (b.immersed hc hp))
  · exact fun p hp m => Mle ((norm_le_pi_norm (vjet Y p) m).trans (b.chart.bound p hp))
  · intro p hp m
    rw [nor p hp]
    have := (norm_le_pi_norm _ m).trans (n₁ _ (a₁ p hp))
    exact this.trans (by linarith)
  · exact fun p hp q hq m => Ble (hh p q) ((norm_le_pi_norm (vjet Y p - vjet Y q) m).trans (b.chart_incr p hp q hq))
  · intro p hp q hq m
    rw [nor p hp, nor q hq]
    have := (norm_le_pi_norm _ m).trans ((l₁ _ (a₁ p hp) _ (a₁ q hq)).trans (mul_le_mul_of_nonneg_left (i₁ p hp q hq) k₁))
    exact this.trans (by nlinarith [mul_nonneg hB (hh p q)])
  · refine ⟨fun p hp => (n₂ _ (a₂ p hp)).trans (by linarith), fun p hp q hq => (l₂ _ (a₂ p hp) _ (a₂ q hq)).trans ?_⟩
    have e : ‖((r, P), Y p) - ((r, P), Y q)‖ ≤ B * h p q := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      exact (norm_le_pi_norm (vjet Y p - vjet Y q) 0).trans (b.chart_incr p hp q hq)
    have := mul_le_mul_of_nonneg_left e k₂
    nlinarith [mul_nonneg hM (hh p q), mul_nonneg k₁ (hh p q), mul_nonneg k₂ (hh p q)]

/-- **The quadratic estimate from bounds of the chart.** `ρ` and `K` depend only on the flow and on `M, c, r₀, B`. -/
theorem exists_chart_estimate {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {M c r₀ B : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) (hV : unitPhases (M + r₀ * M) ⊆ V) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (r : ℝ) (P : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient), (∀ x y, 0 ≤ h x y) → 0 < r → r ≤ r₀ →
      ChartBounds M c B D h r P Y → ∀ (u u' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 u p) → (∀ p ∈ D, ContDiffAt ℝ 2 u' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
        m ≤ ρ * r → m' ≤ ρ * r → VB D h m (vjet u) → VB D h m' (vjet u') → VB D h e (fun p => vjet u p - vjet u' p) →
        HB D h (K / r * ((m + m') * e)) fun p => chartRemainder β (fun q => P + r • Y q) r u p - chartRemainder β (fun q => P + r • Y q) r u' p := by
  obtain ⟨M', B', hM', hB', pb⟩ := exists_patchBounds (r₀ := r₀) hM hc hB
  obtain ⟨ρ, K, hρ, hK, est⟩ := exists_patch_estimate fl hβ (unitPhases_isCompact (M + r₀ * M)) hV (r₀ := r₀) hM' hc
  exact ⟨ρ, K * (2 + B'), hρ, by positivity, fun D h r P Y hh hr hr₀ b => est D h r B' P Y hh hr hr₀ hB' (pb D h r P Y hh hr hr₀ b)⟩


end Steklov.Realization.Nonlinear
