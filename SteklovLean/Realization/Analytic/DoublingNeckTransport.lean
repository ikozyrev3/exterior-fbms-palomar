module

public import SteklovLean.Realization.Analytic.DoublingNeckEnds
public import SteklovLean.Realization.Analytic.NeckOperatorTransport

@[expose] public section

/-! **lem:continuity, the necks of the doubling.** The operators of the necks for the forces `F` in the ball `‖F‖ ≤ d²`, conjugated by the identifications of the lengths `neckStretch` (`NeckLink.jetEquiv`, `NeckLink.sourceEquiv`), form continuous families of operators
between the fixed spaces of the necks of half length `S₀`; the same for the conormals at the ends. The operators are any operators that read the chart, so no operator at the force `0` is assumed separately. -/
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
local instance localInstance_4c7f6421_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The ball of forces `‖F‖ ≤ d²`. -/
abbrev ForceBall (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) : Type := closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)

theorem GoodAt.congr {X Y : ℝ × ℝ → ExteriorAmbient} {q : ℝ × ℝ} (h : GoodAt X q) (e : Y =ᶠ[𝓝 q] X) : GoodAt Y q :=
  ⟨h.1.congr_of_eventuallyEq e, e.self_of_nhds ▸ h.2.1, (chartEntries_congr_nhds e).symm ▸ h.2.2⟩

/-- A family given by local charts consists of immersions. -/
theorem IsLocalChart.goodAt {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {D : Set (ℝ × ℝ)} {Y : P → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart l L p₀ D Y q₀ 𝒳) (hl : pure p₀ ≤ l) (hD : D ∈ 𝓝 q₀) : GoodAt (Y p₀) q₀ := by
  obtain ⟨c, g, o, e⟩ := h
  have e' : Y p₀ =ᶠ[𝓝 q₀] fun q => 𝒳 (L p₀, q) := by
    rw [nhdsWithin_eq_nhds.mpr hD] at e
    have e2 := e.filter_mono (Filter.prod_mono_left _ hl)
    rw [Filter.pure_prod] at e2
    exact e2
  have g' : GoodAt (fun q => 𝒳 (L p₀, q)) q₀ :=
    ⟨(ContDiffAt.comp (g := 𝒳) q₀ c (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num), o.of_le (by norm_num), g.ne'⟩
  exact g'.congr e'

theorem endpoint_stretch {S₀ S : ℝ} (h0 : 2 < S₀) (right : Bool) (hS₀ : 0 < S₀) (hS : 0 < S) : neckStretch S₀ S (cylinderEndpoint hS₀ right).1 = (cylinderEndpoint hS right).1 ∧
    ∀ᶠ x in 𝓝 (cylinderEndpoint hS₀ right).1, neckStretch S₀ S x = x + ((if right then S else -S) - (cylinderEndpoint hS₀ right).1) := by
  refine ⟨by cases right; exacts [neckStretch_left h0 S, neckStretch_right h0 S], ?_⟩
  have := stretch_near_end (S := S) h0 right hS₀ 0
  exact ((continuous_id.prodMk continuous_const).tendsto (cylinderEndpoint hS₀ right).1).eventually this

/-- The full necks of the doubling are immersions of class `C²`. -/
theorem doubling_full_neck_good (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : ZMod γ) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (fullLength γ b d i F) x - neckStretch S₀ (fullLength γ b d i F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsFullNeckChart χ ψ α K d i F (X F)) →
      ∀ (pos : ∀ F : ForceBall γ b d, 0 < fullLength γ b d i F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (fullLength γ b d i F) (neckStretch S₀ (fullLength γ b d i F)) (k F)),
      ∀ (F : ForceBall γ b d) (q : ℝ × ℝ), |q.1| < fullLength γ b d i F → GoodAt (X F) q := by
  obtain ⟨δ, r, -, -, loc⟩ := doubling_neck_local_charts γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'
  filter_upwards [loc] with d loc
  obtain ⟨-, -, lF, -⟩ := loc
  intro i S₀ h2 hS str X hX pos k L F q hq
  have hk : |k F q.1| ≤ S₀ := abs_le.mpr ((L F).symm.change.mapsTo _ (abs_le.mp hq.le))
  have per : ∀ᶠ F' in 𝓝[closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)] F.1, ∀ q : ℝ × ℝ, (fun F (q : ℝ × ℝ) => X F (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)) F' (q + (0, 2 * Real.pi)) =
      (fun F (q : ℝ × ℝ) => X F (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)) F' q := by
    filter_upwards [self_mem_nhdsWithin] with F hF q
    have := (hX F hF).periodic (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)
    simpa using this
  obtain ⟨𝒳, h𝒳⟩ := IsLocalChart.periodic (t := k F q.1) per (fun φ hφ => lF i S₀ h2 F F.2 (str F F.2) X hX (k F q.1, φ) hk hφ) q.2
  have g := (h𝒳.goodAt (pure_le_nhdsWithin F.2) univ_mem).of_length (L F)
  rwa [(L F).right] at g

/-- The half necks of the doubling are immersions of class `C²`. -/
theorem doubling_half_neck_good (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (j : ZMod b) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (halfLength γ b d j F) x - neckStretch S₀ (halfLength γ b d j F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckChart χ ψ α K' d j F (X F)) →
      ∀ (pos : ∀ F : ForceBall γ b d, 0 < halfLength γ b d j F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (halfLength γ b d j F) (neckStretch S₀ (halfLength γ b d j F)) (k F)),
      ∀ (F : ForceBall γ b d) (q : ℝ × ℝ), |q.1| < halfLength γ b d j F → |q.2| < Real.pi / 2 → GoodAt (X F) q := by
  obtain ⟨δ, r, -, -, loc⟩ := doubling_neck_local_charts γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'
  filter_upwards [loc] with d loc
  obtain ⟨-, -, -, lH⟩ := loc
  intro j S₀ h2 hS str X hX pos k L F q hq hφ
  have hk : |k F q.1| ≤ S₀ := abs_le.mpr ((L F).symm.change.mapsTo _ (abs_le.mp hq.le))
  obtain ⟨𝒳, h𝒳⟩ := lH j S₀ h2 F F.2 (str F F.2) X hX (k F q.1, q.2) hk (abs_le.mp hφ.le)
  have hD : {q : ℝ × ℝ | q.2 ∈ HalfAngle} ∈ 𝓝 (k F q.1, q.2) := continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds (abs_lt.mp hφ).1 (abs_lt.mp hφ).2)
  have g := (h𝒳.goodAt (pure_le_nhdsWithin F.2) hD).of_length (L F)
  rwa [(L F).right] at g

/-- The operator of a full neck of half length `S`, conjugated by the change of the length to the neck of half length `S₀`. -/
def neckConj {S₀ S : ℝ} {h k : ℝ → ℝ} (L : NeckLink S₀ S h k) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hS₀ : 0 < S₀) (hS : 0 < S) (T : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α) : NeckC2HolderJet hS₀.le α →L[ℝ] AngularSource S₀ α :=
  (L.sourceEquiv hα1 (Y := AddCircle (2 * Real.pi)) : AngularSource S α →L[ℝ] AngularSource S₀ α).comp (T.comp ((L.jetEquiv hα1 hS₀ hS).symm : NeckC2HolderJet hS₀.le α →L[ℝ] NeckC2HolderJet hS.le α))

theorem IsNeckOperator.conj {S₀ S : ℝ} {k : ℝ → ℝ} (h2 : 2 < S₀) (L : NeckLink S₀ S (neckStretch S₀ S) k) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hS₀ : 0 < S₀) (hS : 0 < S) {a : ℝ} {X : ℝ × ℝ → ExteriorAmbient}
    {T : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α} (hT : IsNeckOperator hS (fun p => (a * Real.cosh p.1.1) ^ 2) X T) (good : ∀ q : ℝ × ℝ, |q.1| < S → GoodAt X q) :
    IsNeckOperator hS₀ (fun p => neckWeight S₀ a S p.1.1) (fun q => X (neckStretch S₀ S q.1, q.2)) (neckConj L hα1 hS₀ hS T) :=
  hT.transport L hα1 hS₀ hS (neckStretch_left h2 _) (neckStretch_right h2 _) good

/-- **The operators of the full necks, conjugated to the fixed length, are continuous in the force.** -/
theorem doubling_full_neck_transported (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : ZMod γ) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (fullLength γ b d i F) x - neckStretch S₀ (fullLength γ b d i F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsFullNeckChart χ ψ α K d i F (X F)) →
      ∀ (pos : ∀ F : ForceBall γ b d, 0 < fullLength γ b d i F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (fullLength γ b d i F) (neckStretch S₀ (fullLength γ b d i F)) (k F))
        (T : ∀ F : ForceBall γ b d, ↥(NeckC2HolderJet (pos F).le α) →L[ℝ] AngularSource (fullLength γ b d i F) α),
        (∀ F : ForceBall γ b d, IsNeckOperator (pos F) (fun p => (fullWaist γ b d i F * Real.cosh p.1.1) ^ 2) (X F) (T F)) →
        Continuous fun F : ForceBall γ b d => neckConj (L F) ha1.le hS (pos F) (T F) := by
  filter_upwards [doubling_full_neck_good γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K', doubling_full_neck_continuous γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d good main
  intro i S₀ h2 hS str X hX pos k L T hT
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  have tr (F : ForceBall γ b d) := (hT F).conj h2 (L F) ha1.le hS (pos F) (good i S₀ h2 hS str X hX pos k L F)
  obtain ⟨T', -, t1, t2⟩ := main i S₀ h2 hS str X hX _ (tr ⟨0, z0⟩)
  exact (continuousOn_iff_continuous_domRestrict.mp t1).congr fun F => (t2 F F.2).unique (tr F)

/-- **The operators of the half necks, conjugated to the fixed length, are continuous in the force.** The heights are any spaces with compatible maps to the heights of the full necks; for the half necks of the paper these are `halfJetEquiv` and the inclusions. -/
theorem doubling_half_neck_transported (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (j : ZMod b) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (halfLength γ b d j F) x - neckStretch S₀ (halfLength γ b d j F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckChart χ ψ α K' d j F (X F)) →
      ∀ (pos : ∀ F : ForceBall γ b d, 0 < halfLength γ b d j F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (halfLength γ b d j F) (neckStretch S₀ (halfLength γ b d j F)) (k F))
        {E : ForceBall γ b d → Type*} [∀ F : ForceBall γ b d, NormedAddCommGroup (E F)] [∀ F : ForceBall γ b d, NormedSpace ℝ (E F)] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
        (r : ∀ F : ForceBall γ b d, E F →L[ℝ] ↥(NeckC2HolderJet (pos F).le α)) (r₀ : E₀ →L[ℝ] NeckC2HolderJet hS.le α) (e : ∀ F : ForceBall γ b d, E F ≃L[ℝ] E₀) (_ : ∀ (F : ForceBall γ b d) (U : E F), r₀ (e F U) = (L F).change.jetCLM ha1.le hS.le (pos F).le (r F U))
        (_ : ‖r₀‖ ≤ 1) (T : ∀ F : ForceBall γ b d, E F →L[ℝ] HalfAngularSource (halfLength γ b d j F) α),
        (∀ F : ForceBall γ b d, IsHalfNeckOperator (pos F) (r F) (fun p => (halfWaist γ b d j F * Real.cosh p.1.1) ^ 2) (X F) (T F)) →
        Continuous fun F : ForceBall γ b d => ((L F).sourceEquiv ha1.le (Y := NeckHalfAngle) : HalfAngularSource (halfLength γ b d j F) α →L[ℝ] HalfAngularSource S₀ α).comp ((T F).comp ((e F).symm : E₀ →L[ℝ] E F)) := by
  filter_upwards [doubling_half_neck_good γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K', doubling_half_neck_continuous γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d good main
  intro j S₀ h2 hS str X hX pos k L E _ _ E₀ _ _ r r₀ e he hr T hT
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  have tr (F : ForceBall γ b d) := (hT F).transport (L F) ha1.le hS (pos F) (e F) (he F) (neckStretch_left h2 _) (neckStretch_right h2 _) (good j S₀ h2 hS str X hX pos k L F)
  obtain ⟨T', -, t1, t2⟩ := main j S₀ h2 hS str X hX r₀ hr _ (tr ⟨0, z0⟩)
  exact (continuousOn_iff_continuous_domRestrict.mp t1).congr fun F => (t2 F F.2).unique (tr F)

/-- **The conormals at the ends of the full necks, conjugated to the fixed length, are continuous in the force.** -/
theorem doubling_full_end_transported (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : ZMod γ) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (fullLength γ b d i F) x - neckStretch S₀ (fullLength γ b d i F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsFullNeckChart χ ψ α K d i F (X F)) →
      ∀ (pos : ∀ F : ForceBall γ b d, 0 < fullLength γ b d i F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (fullLength γ b d i F) (neckStretch S₀ (fullLength γ b d i F)) (k F))
        {E : ForceBall γ b d → Type*} [∀ F : ForceBall γ b d, NormedAddCommGroup (E F)] [∀ F : ForceBall γ b d, NormedSpace ℝ (E F)] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
        (r : ∀ F : ForceBall γ b d, E F →L[ℝ] ↥(NeckC2HolderJet (pos F).le α)) (r₀ : E₀ →L[ℝ] NeckC2HolderJet hS.le α) (e : ∀ F : ForceBall γ b d, E F ≃L[ℝ] E₀) (_ : ∀ (F : ForceBall γ b d) (U : E F), r₀ (e F U) = (L F).change.jetCLM ha1.le hS.le (pos F).le (r F U))
        (_ : ‖r₀‖ ≤ 1) (right : Bool) (T : ∀ F : ForceBall γ b d, E F →L[ℝ] CircleC1Jet α),
        (∀ F : ForceBall γ b d, IsNeckTrace (pos F) (r F) (cylinderEndpoint (pos F) right) (fullEndFactor γ b d i F) (X F) (T F)) → Continuous fun F : ForceBall γ b d => (T F).comp ((e F).symm : E₀ →L[ℝ] E F) := by
  filter_upwards [doubling_full_end_continuous γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro i S₀ h2 hS str X hX pos k L E _ _ E₀ _ _ r r₀ e he hr right T hT
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  have tr (F : ForceBall γ b d) := (hT F).transport (L F) ha1.le hS (pos F) (e F) (he F) (endpoint_stretch h2 right hS (pos F)).1 (endpoint_stretch h2 right hS (pos F)).2
  obtain ⟨T', -, t1, t2⟩ := main i S₀ h2 hS right str X hX r₀ hr _ (tr ⟨0, z0⟩)
  exact (continuousOn_iff_continuous_domRestrict.mp t1).congr fun F => (t2 F F.2).unique (tr F)

/-- **The conormals at the ends of the half necks, conjugated to the fixed length, are continuous in the force.** -/
theorem doubling_half_end_transported (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (j : ZMod b) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (halfLength γ b d j F) x - neckStretch S₀ (halfLength γ b d j F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckChart χ ψ α K' d j F (X F)) →
      ∀ (pos : ∀ F : ForceBall γ b d, 0 < halfLength γ b d j F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (halfLength γ b d j F) (neckStretch S₀ (halfLength γ b d j F)) (k F))
        {E : ForceBall γ b d → Type*} [∀ F : ForceBall γ b d, NormedAddCommGroup (E F)] [∀ F : ForceBall γ b d, NormedSpace ℝ (E F)] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
        (r : ∀ F : ForceBall γ b d, E F →L[ℝ] ↥(NeckC2HolderJet (pos F).le α)) (r₀ : E₀ →L[ℝ] NeckC2HolderJet hS.le α) (e : ∀ F : ForceBall γ b d, E F ≃L[ℝ] E₀) (_ : ∀ (F : ForceBall γ b d) (U : E F), r₀ (e F U) = (L F).change.jetCLM ha1.le hS.le (pos F).le (r F U))
        (right : Bool) {PV : E₀ →ₗ[ℝ] HalfNeumannC2Jet α} {QV : E₀ →ₗ[ℝ] HalfNeumannC1Jet α} (_ : HalfTraceMaps hS r₀ (cylinderEndpoint hS right) PV QV)
        (T : ∀ F : ForceBall γ b d, E F →L[ℝ] HalfNeumannC1Jet α),
        (∀ F : ForceBall γ b d, IsHalfNeckTrace (pos F) (r F) (cylinderEndpoint (pos F) right) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (X F) (T F)) → Continuous fun F : ForceBall γ b d => (T F).comp ((e F).symm : E₀ →L[ℝ] E F) := by
  filter_upwards [doubling_half_end_continuous γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro j S₀ h2 hS str X hX pos k L E _ _ E₀ _ _ r r₀ e he right PV QV maps T hT
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  have tr (F : ForceBall γ b d) := (hT F).transport (L F) ha1.le hS (pos F) (e F) (he F) (endpoint_stretch h2 right hS (pos F)).1 (endpoint_stretch h2 right hS (pos F)).2
  obtain ⟨T', -, t1, t2⟩ := main j S₀ h2 hS right str X hX maps _ (tr ⟨0, z0⟩)
  exact (continuousOn_iff_continuous_domRestrict.mp t1).congr fun F => (t2 F F.2).unique (tr F)


end Steklov.Realization.Analytic
