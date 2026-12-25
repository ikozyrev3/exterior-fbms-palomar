module

public import SteklovLean.Realization.Analytic.DoublingNeckFamily
public import SteklovLean.Realization.Analytic.NeckEdgeCondition
public import SteklovLean.Realization.Analytic.NeckEndContinuity

@[expose] public section

/-! **lem:continuity: the conormals at the ends of the necks of the doubling are continuous in the force.** After the identification of the lengths, the auxiliary conormals at `σ = ±S₀` are continuous in the force on the ball of radius
`d²` as operators between the fixed spaces. For the half necks the condition at the edges is proved (`IsHalfNeckChart.cutEnds`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph Collar
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_de0f0bce_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem IsLocalChart.congr_family {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {S : Set (ℝ × ℝ)} {Y Y' : P → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart l L p₀ S Y q₀ 𝒳) (e : ∀ᶠ p in l, Y' p = Y p) : IsLocalChart l L p₀ S Y' q₀ 𝒳 := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  filter_upwards [h.2.2.2, tendsto_fst.eventually e] with y h1 h2
  rw [h2]; exact h1

/-- Local charts of a periodic family at all angles. -/
theorem IsLocalChart.periodic {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {Y : P → ℝ × ℝ → ExteriorAmbient} {t : ℝ} (per : ∀ᶠ p in l, ∀ q : ℝ × ℝ, Y p (q + (0, 2 * Real.pi)) = Y p q)
    (h : ∀ φ : ℝ, |φ| ≤ 6 → ∃ 𝒳, IsLocalChart l L p₀ univ Y (t, φ) 𝒳) (φ : ℝ) : ∃ 𝒳, IsLocalChart l (fun p => (L p, (0 : ℝ))) p₀ univ Y (t, φ) 𝒳 := by
  obtain ⟨m, hm, -, m4⟩ := circle_rep (φ : AddCircle (2 * Real.pi))
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hm)
  have en : m = φ + n * (2 * Real.pi) := by
    have : (n : ℤ) • (2 * Real.pi) = m - φ := hn
    rw [zsmul_eq_mul] at this
    linarith
  obtain ⟨𝒳, h𝒳⟩ := h m (m4.trans (by norm_num))
  have h' : IsLocalChart l L p₀ univ Y ((fun x : ℝ × ℝ × ℝ => ((x.2.1, x.2.2 + n * (2 * Real.pi)) : ℝ × ℝ)) (0, (t, φ))) 𝒳 := by
    simpa only [← en] using h𝒳
  refine ⟨_, (IsLocalChart.move (N := fun _ => (0 : ℝ)) (M := fun x : ℝ × ℝ × ℝ => (x.2.1, x.2.2 + n * (2 * Real.pi))) h' (by fun_prop) tendsto_const_nhds (Eventually.of_forall fun p q _ => mem_univ _) one_pos fun p q => ?_).congr_family ?_⟩
  · refine le_of_eq ?_
    rw [one_mul]
    congr 1
    ext <;> simp
  · filter_upwards [per] with p hp
    funext q
    have e : ((q.1, q.2 + n * (2 * Real.pi)) : ℝ × ℝ) = q + (n : ℤ) • ((0, 2 * Real.pi) : ℝ × ℝ) := by ext <;> simp
    rw [e]
    exact ((show Function.Periodic (Y p) (0, 2 * Real.pi) from hp).zsmul n q).symm

/-- **The conormal of a chart placed by an isometry and moved along the neck.** -/
theorem aux_placed (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ) {Z : ℝ × ℝ → ExteriorAmbient} {t t₀ φ : ℝ} (e : Z =ᶠ[𝓝 (t₀, φ)] fun q => P + Q (Y (q.1 + (t - t₀), q.2))) :
    aux1 (chartEntries Z (t₀, φ)) = con1 (entries (jetOf Y) w (t, φ)) * (articleAuxiliaryRadialOmegaAmbient (P + Q (Y (t, φ))))⁻¹ ∧
      aux2 (chartEntries Z (t₀, φ)) = con2 (entries (jetOf Y) w (t, φ)) * (articleAuxiliaryRadialOmegaAmbient (P + Q (Y (t, φ))))⁻¹ := by
  let X : ℝ × ℝ → ExteriorAmbient := fun q => P + Q (Y q)
  have pp (q : ℝ × ℝ) : patchPoint (t - t₀) 0 1 q = (q.1 + (t - t₀), q.2) := by ext <;> simp [patchPoint, add_comm]
  have e1 : chartEntries Z (t₀, φ) = chartEntries (fun q => X (patchPoint (t - t₀) 0 1 q)) (t₀, φ) := chartEntries_congr (e.trans (Eventually.of_forall fun q => by simp only [X, pp]))
  have h := aux_patch X (t - t₀) 0 one_pos (t₀, φ)
  rw [pp, inv_one, one_mul, one_mul] at h
  have pt : ((t₀, φ).1 + (t - t₀), (t₀, φ).2) = (t, φ) := by ext <;> simp
  rw [pt] at h
  have k (u : Fin 6 → ℝ) := conormal_rigid P Q Y (t, φ) u
  have k1 := k ![0, 1, 0, 0, 0, 0]
  have k2 := k ![0, 0, 1, 0, 0, 0]
  simp only [conormal, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add] at k1 k2
  rw [e1, h.1, h.2]
  constructor
  · unfold aux1; rw [k1]; rfl
  · unfold aux2; rw [k2]; rfl

/-- The condition at the edges for a placed and moved chart. -/
theorem HasNeckEdges.cutEnds {a t t₀ : ℝ} (ha : 0 < a) {Y Z : ℝ × ℝ → ExteriorAmbient} (h : HasNeckEdges a Y t) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (e : ∀ φ, Z =ᶠ[𝓝 (t₀, φ)] fun q => 0 + Q (Y (q.1 + (t - t₀), q.2))) :
    CutEndsEdge (cutShift t₀ Z) := by
  intro φ₀ he
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * (Real.pi / 2) = φ₀ := by
    rcases he with rfl | rfl
    · exact ⟨1, .inl rfl, one_mul _⟩
    · exact ⟨-1, .inr rfl, neg_one_mul _⟩
  obtain ⟨K1, K2, k1, k2, ⟨d, k3⟩, k4⟩ := h s hs
  have p : a * Real.cosh t ≠ 0 := (mul_pos ha (Real.cosh_pos t)).ne'
  refine ⟨fun φ => (a * Real.cosh t)⁻¹ * K1 φ, fun φ => (a * Real.cosh t)⁻¹ * K2 φ, (k1.const_mul _).congr_deriv (mul_zero _), continuousAt_const.mul k3.continuousAt, (congrArg _ k2).trans (mul_zero _), ?_⟩
  filter_upwards [k4] with φ hφ
  obtain ⟨a1, a2⟩ := aux_placed 0 Q Y 0 (e φ)
  have n : articleAuxiliaryRadialOmegaAmbient (0 + Q (Y (t, φ))) = articleAuxiliaryRadialOmegaAmbient (Y (t, φ)) := by simp only [zero_add, articleAuxiliaryRadialOmegaAmbient, LinearIsometryEquiv.norm_map]
  rw [n] at a1 a2
  rw [(cutShift_aux t₀ Z φ).1, (cutShift_aux t₀ Z φ).2, a1, a2, ← hφ.1, ← hφ.2]
  constructor <;> field_simp

/-- Near the ends the identification of the lengths is a translation. -/
theorem stretch_near_end {S₀ S : ℝ} (h0 : 2 < S₀) (right : Bool) (hS : 0 < S₀) (φ : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 ((cylinderEndpoint hS right).1, φ), neckStretch S₀ S q.1 = q.1 + ((if right then S else -S) - (cylinderEndpoint hS right).1) := by
  cases right
  · have : ∀ᶠ q : ℝ × ℝ in 𝓝 (-S₀, φ), q.1 < -(S₀ - 1) := continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith : -S₀ < -(S₀ - 1)))
    filter_upwards [this] with q hq
    rw [neckStretch_start h0 S hq.le]
    change _ = q.1 + (-S - -S₀)
    ring
  · have : ∀ᶠ q : ℝ × ℝ in 𝓝 (S₀, φ), S₀ - 1 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith : S₀ - 1 < S₀))
    filter_upwards [this] with q hq
    rw [neckStretch_end h0 S hq.le]
    rfl

/-- **The half necks of the doubling satisfy the condition at the edges at both ends.** -/
theorem doubling_half_cutEnds (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ℝ → ℝ) {ψ : ℝ → ℝ} (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) (α K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (j : ZMod b) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ X, IsHalfNeckChart χ ψ α K' d j F X → ∀ (S₀ : ℝ) (_ : 2 < S₀) (hS₀ : 0 < S₀) (right : Bool),
      CutEndsEdge (cutShift (cylinderEndpoint hS₀ right).1 fun q => X (neckStretch S₀ (halfLength γ b d j F) q.1, q.2)) := by
  filter_upwards [half_neck_edges_family (matched_doublingFamily γ b) χ ψ1 α K'] with d fam j F hF X hX S₀ h2 hS₀ right
  obtain ⟨z, hz, r₃, h, S, B, v, data, hS, hcut, rfl⟩ := hX
  have eS : S = halfLength γ b d j F := by
    unfold halfLength
    rw [← congrFun (referenceLift_isLift γ b hz).boundaryWeight j]
    exact cutLength_unique data.1 hS hcut
  rw [← eS]
  have key := fam _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩ j B v data (h.outerData j) S hS hcut (cylinderEndpoint hS right) (by cases right <;> simp [cylinderEndpoint, abs_of_pos hS])
  have et : (cylinderEndpoint hS right).1 = if right then S else -S := by cases right <;> rfl
  refine HasNeckEdges.cutEnds data.1 key (halfFrame (realizationCriticalParameter d) ((ForceBallField.referenceData γ b d z).boundaryAngle j)) fun φ => ?_
  filter_upwards [stretch_near_end (S := S) h2 right hS₀ φ] with q hq
  rw [hq, et, zero_add]
  rfl

/-- The factor of the conormal at the ends of the full neck `i`: the radius of the cut times the auxiliary factor at the centre of the bridge. -/
def fullEndFactor (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (i : ZMod γ) (F : IndependentDoublingForces γ b) : ℝ :=
  5 / 2 * Real.sqrt (referenceWaist γ b d) * articleAuxiliaryRadialOmegaAmbient (fullPlaceLift (realizationCriticalParameter d) i (referenceLift γ b d F, bridgeCentre false))

/-- **The conormals at the ends of the full necks of the doubling are continuous in the force.** -/
theorem doubling_full_end_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : ZMod γ) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀) (right : Bool),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (fullLength γ b d i F) x - neckStretch S₀ (fullLength γ b d i F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsFullNeckChart χ ψ α K d i F (X F)) →
      let Z := fun F (q : ℝ × ℝ) => X F (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)
      let t := cylinderEndpoint hS right
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E →L[ℝ] NeckC2HolderJet hS.le α), ‖r‖ ≤ 1 →
      ∀ T₀ : E →L[ℝ] CircleC1Jet α, IsNeckTrace hS r t (fullEndFactor γ b d i 0) (Z 0) T₀ →
        ∃ T : IndependentDoublingForces γ b → E →L[ℝ] CircleC1Jet α, T 0 = T₀ ∧ ContinuousOn T (closedBall 0 (d ^ 2)) ∧ ∀ F ∈ closedBall 0 (d ^ 2), IsNeckTrace hS r t (fullEndFactor γ b d i F) (Z F) (T F) := by
  obtain ⟨δ, r, -, -, loc⟩ := doubling_neck_local_charts γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'
  filter_upwards [loc] with d loc
  obtain ⟨cF, cH, lF, lH⟩ := loc
  have pre : IsPreconnected (closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) := (convex_closedBall _ _).isPreconnected
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  intro i S₀ h2 hS right str X hX Z t E _ _ r' hr T₀ hT₀
  have ht : |t.1| ≤ S₀ := abs_le.mpr t.2
  have per (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (q : ℝ × ℝ) : Z F (q + (0, 2 * Real.pi)) = Z F q := by
    have := (hX F hF).periodic (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)
    simpa [Z] using this
  -- the auxiliary factor at the centre
  have centre (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) : ∃ (h0 : 0 < realizationCriticalParameter d) (h1 : realizationCriticalParameter d < 1),
      fullPlaceLift (realizationCriticalParameter d) i (referenceLift γ b d F, bridgeCentre false) ≠ 0 := by
    obtain ⟨z, hz, h0, h1, -⟩ := hX F hF
    refine ⟨h0, h1, fun e => ?_⟩
    rw [← fullPlaceLift_eq h0 h1 (referenceLift_isLift γ b hz) i] at e
    have n := annulusCylinderPosition_exterior h0 h1 (ForceBallField.referenceData γ b d z |>.fullPole i).val
    have e' : fullPlace h0 h1 (ForceBallField.referenceData γ b d z |>.fullPole i).val (bridgeCentre false) = annulusCylinderPosition (realizationCriticalParameter d) (ForceBallField.referenceData γ b d z |>.fullPole i).val := by
      rw [fullPlace_apply, show bridgeCentre false = 0 from rfl]; simp
    rw [← e', e, norm_zero] at n
    linarith
  have cc : ContinuousOn (fullEndFactor γ b d i) (closedBall 0 (d ^ 2)) := by
    obtain ⟨h0, h1, -⟩ := centre 0 z0
    have cL : ContinuousOn (fun F => fullPlaceLift (realizationCriticalParameter d) i (referenceLift γ b d F, bridgeCentre false)) (closedBall 0 (d ^ 2)) :=
      (fullPlaceLift_smooth h0 h1 i).continuous.comp_continuousOn ((continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn (cF i))).prodMk continuousOn_const)
    refine continuousOn_const.mul fun F hF => ?_
    obtain ⟨-, -, n⟩ := centre F hF
    exact ContinuousAt.comp_continuousWithinAt (g := articleAuxiliaryRadialOmegaAmbient) (f := fun F => fullPlaceLift (realizationCriticalParameter d) i (referenceLift γ b d F, bridgeCentre false))
      (articleAuxiliaryRadialOmegaAmbient_contDiffAt _ n).continuousAt (cL F hF)
  have c0 : fullEndFactor γ b d i 0 ≠ 0 := by
    have := Real.sqrt_pos.mpr (referenceWaist_pos (γ := γ) (b := b) d)
    exact mul_ne_zero (by positivity) (articleAuxiliaryRadialOmegaProfile_pos _).ne'
  exact exists_continuous_neck_trace hS hr ha ha1.le t pre ((cF i).prodMk continuousOn_const) per (fun F₀ hF₀ φ =>
    IsLocalChart.periodic (by filter_upwards [self_mem_nhdsWithin] with F hF using per F hF) (fun φ hφ => lF i S₀ h2 F₀ hF₀ (str F₀ hF₀) X hX (t.1, φ) ht hφ) φ) cc z0 c0 hT₀

/-- **The conormals at the ends of the half necks of the doubling are continuous in the force.** -/
theorem doubling_half_end_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (j : ZMod b) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀) (right : Bool),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (halfLength γ b d j F) x - neckStretch S₀ (halfLength γ b d j F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckChart χ ψ α K' d j F (X F)) →
      let Z := fun F (q : ℝ × ℝ) => X F (neckStretch S₀ (halfLength γ b d j F) q.1, q.2)
      let t := cylinderEndpoint hS right
      let c := 5 / 2 * Real.sqrt (referenceWaist γ b d)
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {PV : E →ₗ[ℝ] HalfNeumannC2Jet α} {QV : E →ₗ[ℝ] HalfNeumannC1Jet α}, HalfTraceMaps hS r t PV QV →
      ∀ T₀ : E →L[ℝ] HalfNeumannC1Jet α, IsHalfNeckTrace hS r t c (Z 0) T₀ →
        ∃ T : IndependentDoublingForces γ b → E →L[ℝ] HalfNeumannC1Jet α, T 0 = T₀ ∧ ContinuousOn T (closedBall 0 (d ^ 2)) ∧ ∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckTrace hS r t c (Z F) (T F) := by
  obtain ⟨δ, r, -, -, loc⟩ := doubling_neck_local_charts γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'
  filter_upwards [loc, doubling_half_cutEnds γ b χ ψ1 α K'] with d loc edges
  obtain ⟨cF, cH, lF, lH⟩ := loc
  have pre : IsPreconnected (closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) := (convex_closedBall _ _).isPreconnected
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  intro j S₀ h2 hS right str X hX Z t c E _ _ r' PV QV tr T₀ hT₀
  have ht : |t.1| ≤ S₀ := abs_le.mpr t.2
  have c0 : c ≠ 0 := by have := Real.sqrt_pos.mpr (referenceWaist_pos (γ := γ) (b := b) d); positivity
  exact exists_continuous_half_neck_trace hS ha ha1.le t tr pre (cH j) (fun F hF => edges j F (mem_closedBall_zero_iff.mp hF) (X F) (hX F hF) S₀ h2 hS right)
    (fun F₀ hF₀ φ hφ => lH j S₀ h2 F₀ hF₀ (str F₀ hF₀) X hX (t.1, φ) ht hφ) (c := fun _ => c) continuousOn_const z0 c0 hT₀


end Steklov.Realization.Analytic
