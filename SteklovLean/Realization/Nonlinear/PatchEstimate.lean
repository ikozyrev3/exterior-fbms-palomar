module

public import SteklovLean.Realization.Nonlinear.PatchRemainder

@[expose] public section

/-! **The quadratic estimate on a patch, in terms of bounds of the chart only**, for lem:nonlinear. The parameters of a patch (scale, base point, jets of the rescaled chart and of its auxiliary normal)
that satisfy fixed bounds form a compact set, so one constant serves every patch with these bounds, whatever the surface: `C/r (|u| + |u'|) |u - u'|` for `|u|, |u'| ≤ ρ r`. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- The domain of the rescaled exponential map. -/
def scaledDomain (η : ℝ) (V : Set Phase) : Set ((ℝ × ExteriorAmbient) × Phase × ℝ) := {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η}

theorem scaledDomain_isOpen {η : ℝ} {V : Set Phase} (hV : IsOpen V) : IsOpen (scaledDomain η V) :=
  (hV.preimage (by fun_prop : Continuous fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2))).inter
    (isOpen_ball.preimage (by fun_prop : Continuous fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => q.1.1 * q.2.2))

/-- The rescaled exponential map with the identity at the height zero for all parameters. -/
theorem exists_expansion_zero {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) :
    ∃ E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient, ContDiffOn ℝ ∞ E (scaledDomain η V) ∧ (∀ κ z, E (κ, (z, 0)) = z.1) ∧
      ∀ r P y v t, (P + r • y, v) ∈ V → r * t ∈ ball (0 : ℝ) η → (β ((P + r • y, v), r * t)).1 = P + r • E ((r, P), (y, v), t) := by
  classical
  obtain ⟨E, hE, e0, e⟩ := exists_expansion_scaled fl hβ
  refine ⟨fun q => if q ∈ scaledDomain η V then E q else q.2.1.1, hE.congr fun q hq => ite_eq_left hq, fun κ z => ?_, fun r P y v t h1 h2 => ?_⟩
  · by_cases h : (κ, (z, (0 : ℝ))) ∈ scaledDomain η V
    · refine (ite_eq_left h).trans ?_
      obtain ⟨r, P⟩ := κ
      obtain ⟨y, v⟩ := z
      rcases eq_or_ne r 0 with rfl | hr
      · rw [e0, zero_smul, add_zero]
      · have k := e r P y v 0 h.1 h.2
        rw [mul_zero, fl.2.2.1 _ h.1] at k
        exact (smul_right_injective _ hr (add_left_cancel k)).symm
    · exact ite_eq_right h
  · have h : ((r, P), (y, v), t) ∈ scaledDomain η V := ⟨h1, h2⟩
    exact (e r P y v t h1 h2).trans (congrArg (fun x => P + r • x) (ite_eq_left h).symm)

/-- The remainder of the normalized mean curvature at a point of a chart: `Ω r² H(M_u) - Ω r² H(M) - r² 𝓛 u`. -/
def chartRemainder (β : Phase × ℝ → Phase) (X : ℝ × ℝ → ExteriorAmbient) (r : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  W (X p) * r ^ 2 * mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) p) - W (X p) * r ^ 2 * mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun _ => 0) p) -
    r ^ 2 * conjJacobi (surfaceEntries X p) (vjet u p)

/-- The bounds of a patch `X = P + r Y` on the set `D`: jets of `Y` to order two and of `Ω⁻¹ ν` to order two, with increments; the area element from below; the phases in `Z`. -/
structure PatchBounds (Z : Set Phase) (M c B : ℝ) (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (r : ℝ) (P : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) : Prop where
  base : ‖P‖ ≤ M
  smooth : ∀ p ∈ D, ContDiffAt ℝ 3 Y p
  immersed : ∀ p ∈ D, Function.Injective (fderiv ℝ Y p)
  area : ∀ p ∈ D, c ≤ gdet (vecEntries (vjet Y p))
  exterior : ∀ p ∈ D, 1 ≤ ‖P + r • Y p‖
  phase : ∀ p ∈ D, (P + r • Y p, (Ω (P + r • Y p))⁻¹ • chartNormal (fun q => P + r • Y q) p) ∈ Z
  chart : ∀ p ∈ D, ∀ m, ‖vjet Y p m‖ ≤ M
  normal : ∀ p ∈ D, ∀ m, ‖vjet (fun q => (Ω (P + r • Y q))⁻¹ • chartNormal (fun q => P + r • Y q) q) p m‖ ≤ M
  chart_incr : ∀ p ∈ D, ∀ q ∈ D, ∀ m, ‖vjet Y p m - vjet Y q m‖ ≤ B * h p q
  normal_incr : ∀ p ∈ D, ∀ q ∈ D, ∀ m, ‖vjet (fun q => (Ω (P + r • Y q))⁻¹ • chartNormal (fun q => P + r • Y q) q) p m -
    vjet (fun q => (Ω (P + r • Y q))⁻¹ • chartNormal (fun q => P + r • Y q) q) q m‖ ≤ B * h p q
  factor : HB D h M fun p => W (P + r • Y p)

theorem vjet_const_mul {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hw : ContDiffAt ℝ 2 w p) (s : ℝ) : vjet (fun q => s * w q) p = s • vjet w p := by
  have q1 : fderiv ℝ (fun q => s * w q) =ᶠ[𝓝 p] fun q => s • fderiv ℝ w q := (eventually_hasFDerivAt hw).mono fun q hq => (hq.const_mul s).fderiv
  have q2 : fderiv ℝ (fderiv ℝ fun q => s * w q) p = s • fderiv ℝ (fderiv ℝ w) p := by
    rw [q1.fderiv_eq]
    exact ((second_hasFDerivAt hw).const_smul s).fderiv
  funext m
  fin_cases m <;> simp [vjet, q1.self_of_nhds, q2]

/-- The jet of `scalarJet` is `vjet`. -/
theorem scalarJet_eq_vjet {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) (m : Fin 6) : scalarJet u m p = vjet u p m := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := scalarEmb.toContinuousLinearMap
  have q1 : fderiv ℝ (fun q => L (u q)) =ᶠ[𝓝 p] fun q => L.comp (fderiv ℝ u q) :=
    (eventually_hasFDerivAt hu).mono fun q hq => (L.hasFDerivAt.comp q hq).fderiv
  have q2 (v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q => L (u q)) p v w = L (fderiv ℝ (fderiv ℝ u) p v w) := by
    rw [q1.fderiv_eq]
    have := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (EuclideanSpace ℝ (Fin 1)) L).hasFDerivAt.comp p (second_hasFDerivAt hu)).fderiv
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => T v w) this
  have z (x : ℝ) : L x 0 = x := by simp [L, scalarEmb]
  fin_cases m
  · exact z _
  · exact (congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => T (1, 0) 0) q1.self_of_nhds).trans (z _)
  · exact (congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => T (0, 1) 0) q1.self_of_nhds).trans (z _)
  · exact (congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (q2 _ _)).trans (z _)
  · exact (congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (q2 _ _)).trans (z _)
  · exact (congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (q2 _ _)).trans (z _)

theorem HB_const_mul {X : Type} {D : Set X} {h : X → X → ℝ} {B : ℝ} {f : X → ℝ} (hf : HB D h B f) {a : ℝ} (ha : 0 ≤ a) : HB D h (a * B) fun x => a * f x :=
  ⟨fun x hx => by rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (hf.bound x hx) ha,
    fun x hx y hy => by rw [← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.incr x hx y hy) ha⟩

/-- The compact set of parameters. -/
def patchSet (Z : Set Phase) (M c r₀ : ℝ) : Set PatchParam :=
  closedBall 0 (max M r₀) ∩ {a | c ≤ gdet (vecEntries fun m => (a.2 m).1) ∧ (a.1.2 + a.1.1 • (a.2 0).1, (a.2 0).2) ∈ Z}

theorem patchSet_isCompact {Z : Set Phase} (hZ : IsCompact Z) (M c r₀ : ℝ) : IsCompact (patchSet Z M c r₀) := by
  have : ProperSpace PatchParam := FiniteDimensional.proper_real _
  have en (i : Entry) : Continuous fun a : PatchParam => vecEntries (fun m => (a.2 m).1) i := by
    rcases i with ⟨k, j⟩ | j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (by fun_prop : Continuous fun a : PatchParam => (a.2 j.succ).1)
    · exact continuous_const
  have hd (i j : Fin 5) : Continuous fun a : PatchParam => dot (vecEntries fun m => (a.2 m).1) i j :=
    (((en _).mul (en _)).add ((en _).mul (en _))).add ((en _).mul (en _))
  have hg : Continuous fun a : PatchParam => gdet (vecEntries fun m => (a.2 m).1) := ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 0 1))
  exact (isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const hg).inter
    (hZ.isClosed.preimage (by fun_prop : Continuous fun a : PatchParam => (a.1.2 + a.1.1 • (a.2 0).1, (a.2 0).2))))

/-- The parameters of a patch lie in the compact set. -/
theorem PatchBounds.mem_patchSet {Z : Set Phase} {M c B r r₀ : ℝ} {D : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ → ℝ} {P : ExteriorAmbient} {Y : ℝ × ℝ → ExteriorAmbient} (b : PatchBounds Z M c B D h r P Y)
    (hM : 0 ≤ M) (hr : 0 < r) (hr₀ : r ≤ r₀) {p : ℝ × ℝ} (hp : p ∈ D) :
    (((r, P), fun m => (vjet Y p m, vjet (fun q => (Ω (P + r • Y q))⁻¹ • chartNormal (fun q => P + r • Y q) q) p m)) : PatchParam) ∈ patchSet Z M c r₀ := by
  refine ⟨?_, b.area p hp, b.phase p hp⟩
  have M0 : 0 ≤ max M r₀ := hM.trans (le_max_left _ _)
  rw [mem_closedBall_zero_iff]
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, b.base.trans (le_max_left _ _)⟩, (pi_norm_le_iff_of_nonneg M0).mpr fun m =>
    norm_prod_le_iff.mpr ⟨(b.chart p hp m).trans (le_max_left _ _), (b.normal p hp m).trans (le_max_left _ _)⟩⟩
  exact (Real.norm_of_nonneg hr.le).trans_le (hr₀.trans (le_max_right _ _))

/-- **The quadratic estimate on a patch, along a map** `x : D → D'` into the parameter domain, for heights that may depend on the point; `x = id` is the usual case, and a change of coordinates is
another. The threshold `ρ` and the constant `K` depend only on the flow and on the bounds `Z, M, c, r₀, L`. -/
theorem exists_patch_estimate_along {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {Z : Set Phase} (hZ : IsCompact Z) (hZV : Z ⊆ V) {M c r₀ L : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hL : 1 ≤ L) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (D D' : Set (ℝ × ℝ)) (h h' : ℝ × ℝ → ℝ × ℝ → ℝ) (r B : ℝ) (P : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (x : ℝ × ℝ → ℝ × ℝ), (∀ x y, 0 ≤ h x y) → 0 < r → r ≤ r₀ → 0 ≤ B →
      PatchBounds Z M c B D' h' r P Y → (∀ p ∈ D, x p ∈ D') → (∀ p ∈ D, ∀ q ∈ D, h' (x p) (x q) ≤ L * h p q) →
      ∀ (u u' : ℝ × ℝ → ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 (u p) (x p)) → (∀ p ∈ D, ContDiffAt ℝ 2 (u' p) (x p)) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
        m ≤ ρ * r → m' ≤ ρ * r → VB D h m (fun p => vjet (u p) (x p)) → VB D h m' (fun p => vjet (u' p) (x p)) → VB D h e (fun p => vjet (u p) (x p) - vjet (u' p) (x p)) →
        HB D h (K * (2 + B * L) / r * ((m + m') * e)) fun p => chartRemainder β (fun q => P + r • Y q) r (u p) (x p) - chartRemainder β (fun q => P + r • Y q) r (u' p) (x p) := by
  obtain ⟨E, hE, h0, ex⟩ := exists_expansion_zero fl hβ
  have hS := scaledDomain_isOpen (η := η) fl.2.1
  obtain ⟨ρ₁, K, hρ₁, hK, -, est⟩ := exists_patch_bound hS hE h0 (patchSet_isCompact hZ M c r₀) fun a ha => ⟨⟨hZV ha.2.2, by simpa using fl.1⟩, hc.trans_le ha.2.1⟩
  have r₁ : 0 < max r₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨min ρ₁ (η / (2 * max r₀ 1)), 2 * (M * L * K), lt_min hρ₁ (div_pos fl.1 (by positivity)), by positivity, ?_⟩
  intro D D' h h' r B P Y x hh hr hr₀ hB b xD hx u u' m m' e hu hu' hm hm' he hmρ hmρ' ju ju' jd
  set ρ := min ρ₁ (η / (2 * max r₀ 1))
  let a : ℝ × ℝ → PatchParam := fun p => ((r, P), fun m => (vjet Y p m, vjet (fun q => (Ω (P + r • Y q))⁻¹ • chartNormal (fun q => P + r • Y q) q) p m))
  let j (u : ℝ × ℝ → ℝ × ℝ → ℝ) : ℝ × ℝ → Fin 6 → ℝ := fun p => r⁻¹ • vjet (u p) (x p)
  have ri : 0 < r⁻¹ := inv_pos.mpr hr
  have scale {f : ℝ × ℝ → Fin 6 → ℝ} {k : ℝ} (hf : VB D h k f) : VB D h (k / r) fun p => r⁻¹ • f p := by
    refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ri.le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hf.1 p hp) ri.le
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg ri.le, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.2 p hp q hq) ri.le
  have aA (p : ℝ × ℝ) (hp : p ∈ D') : a p ∈ patchSet Z M c r₀ := b.mem_patchSet hM hr hr₀ hp
  have ai (p : ℝ × ℝ) (hp : p ∈ D') (q : ℝ × ℝ) (hq : q ∈ D') : ‖a p - a q‖ ≤ B * h' p q := by
    have k0 : 0 ≤ B * h' p q := (norm_nonneg _).trans (b.chart_incr p hp q hq 0)
    refine norm_prod_le_iff.mpr ⟨?_, (pi_norm_le_iff_of_nonneg k0).mpr fun m => norm_prod_le_iff.mpr ⟨b.chart_incr p hp q hq m, b.normal_incr p hp q hq m⟩⟩
    change ‖((r, P) : ℝ × ExteriorAmbient) - (r, P)‖ ≤ _
    rwa [sub_self, norm_zero]
  have mr {k : ℝ} (hk : k ≤ ρ * r) : k / r ≤ ρ₁ := (div_le_of_le_mul₀ hr.le (lt_min hρ₁ (div_pos fl.1 (by positivity))).le hk).trans (min_le_left _ _)
  have base := est (ℝ × ℝ) D h (fun p => a (x p)) (B * L) (j u) (j u') (m / r) (m' / r) (e / r) hh (mul_nonneg hB (zero_le_one.trans hL)) (fun p hp => aA _ (xD p hp))
    (fun p hp q hq => (ai _ (xD p hp) _ (xD q hq)).trans ((mul_le_mul_of_nonneg_left (hx p hp q hq) hB).trans_eq (mul_assoc _ _ _).symm)) (by positivity) (by positivity) (by positivity) (mr hmρ) (mr hmρ') (scale ju) (scale ju')
    (by simpa only [j, smul_sub] using scale jd)
  have rem {u : ℝ × ℝ → ℝ} {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ D') (hu : ContDiffAt ℝ 2 u p) (hmρ : m ≤ ρ * r) (ju : ‖vjet u p‖ ≤ m) :
      chartRemainder β (fun q => P + r • Y q) r u p =
        r * W (P + r • Y p) * (patchCurvature E (a p, r⁻¹ • vjet u p) - patchCurvature E (a p, 0) - fderiv ℝ (patchCurvature E) (a p, 0) (0, r⁻¹ • vjet u p)) := by
    have hw : ContDiffAt ℝ 2 (fun q => r⁻¹ * u q) p := contDiffAt_const.mul hu
    have ruw (q : ℝ × ℝ) : r * (r⁻¹ * u q) = u q := mul_inv_cancel_left₀ hr.ne' _
    have small : r * (r⁻¹ * u p) ∈ ball (0 : ℝ) η := by
      rw [ruw, mem_ball_zero_iff]
      have k1 : ‖u p‖ ≤ m := (norm_le_pi_norm (vjet u p) 0).trans ju
      have k2 : ρ * r ≤ η / (2 * max r₀ 1) * max r₀ 1 := mul_le_mul (min_le_right _ _) (hr₀.trans (le_max_left _ _)) hr.le (div_pos fl.1 (by positivity)).le
      have k3 : η / (2 * max r₀ 1) * max r₀ 1 = η / 2 := by field_simp
      linarith [fl.1]
    obtain ⟨D₀, hD₀, U, hU, hU0, hUp⟩ : ∃ D₀ ∈ 𝓝 p, ∃ U : Fin 6 → ℝ × ℝ → ℝ, IsJet D₀ U ∧ (∀ q ∈ D₀, U 0 q = r * (r⁻¹ * u q)) ∧ (fun m => U m p) = vjet u p := by
      obtain ⟨O, hO, hOu⟩ := hu.contDiffOn le_rfl (by simp)
      have hO' : interior O ∈ 𝓝 p := interior_mem_nhds.mpr hO
      have cu : ContDiffOn ℝ 2 u (interior O) := hOu.mono interior_subset
      have J (q : ℝ × ℝ) (hq : q ∈ interior O) (m : Fin 6) : scalarJet u m q = vjet u q m := scalarJet_eq_vjet (cu.contDiffAt (isOpen_interior.mem_nhds hq)) m
      refine ⟨interior O, hO', scalarJet u, isJet_jetOf isOpen_interior (scalarEmb.contDiff.comp_contDiffOn cu) 0, fun q hq => ?_, funext fun m => J p (mem_of_mem_nhds hO') m⟩
      rw [ruw, scalarJet_value]
    have k := patch_remainder_eq fl hβ hE h0 ex hr (P := P) (b.smooth p hp) (b.immersed p hp) hw (b.exterior p hp) small (hZV (b.phase p hp)) hD₀ hU hU0
    simp only [ruw, hUp, vjet_const_mul hu] at k
    exact k
  have fac : HB D h (M * L) fun p => W (P + r • Y (x p)) :=
    ⟨fun p hp => (b.factor.bound _ (xD p hp)).trans (le_mul_of_one_le_right hM hL), fun p hp q hq =>
      (b.factor.incr _ (xD p hp) _ (xD q hq)).trans ((mul_le_mul_of_nonneg_left (hx p hp q hq) hM).trans_eq (mul_assoc _ _ _).symm)⟩
  have fin := HB_const_mul (HB.mul hh (by positivity) (by positivity) fac base) hr.le
  refine (fin.congr fun p hp => ?_).mono hh (le_of_eq ?_)
  · rw [rem (xD p hp) (hu p hp) hmρ (ju.1 p hp), rem (xD p hp) (hu' p hp) hmρ' (ju'.1 p hp)]
    ring
  · field_simp

/-- **The quadratic estimate on a patch.** The threshold `ρ` and the constant `K` depend only on the flow and on the bounds `Z, M, c, r₀`. -/
theorem exists_patch_estimate {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {Z : Set Phase} (hZ : IsCompact Z) (hZV : Z ⊆ V) {M c r₀ : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (r B : ℝ) (P : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient), (∀ x y, 0 ≤ h x y) → 0 < r → r ≤ r₀ → 0 ≤ B →
      PatchBounds Z M c B D h r P Y → ∀ (u u' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 u p) → (∀ p ∈ D, ContDiffAt ℝ 2 u' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
        m ≤ ρ * r → m' ≤ ρ * r → VB D h m (vjet u) → VB D h m' (vjet u') → VB D h e (fun p => vjet u p - vjet u' p) →
        HB D h (K * (2 + B) / r * ((m + m') * e)) fun p => chartRemainder β (fun q => P + r • Y q) r u p - chartRemainder β (fun q => P + r • Y q) r u' p := by
  obtain ⟨ρ, K, hρ, hK, est⟩ := exists_patch_estimate_along fl hβ hZ hZV (r₀ := r₀) hM hc le_rfl
  refine ⟨ρ, K, hρ, hK, fun D h r B P Y hh hr hr₀ hB b u u' m m' e hu hu' hm hm' he hmρ hmρ' ju ju' jd => ?_⟩
  have := est D D h h r B P Y id hh hr hr₀ hB b (fun _ hp => hp) (fun p _ q _ => (one_mul (h p q)).ge) (fun _ => u) (fun _ => u') m m' e hu hu' hm hm' he hmρ hmρ' ju ju' jd
  rwa [mul_one] at this


end Steklov.Realization.Nonlinear
