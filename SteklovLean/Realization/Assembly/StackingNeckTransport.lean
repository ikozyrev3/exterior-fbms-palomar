module

public import SteklovLean.Realization.Analytic.GluedNeckOperators
public import SteklovLean.Realization.Assembly.StackingNeckCharts

@[expose] public section

/-! # The operators of the half necks of the stackings, conjugated to a fixed length, are continuous

For a family of glued stackings with the parameters in a preconnected space the operators of the half necks and the conormals at their
ends, moved by `neckStretch` to the neck of one length, are continuous in the operator norm. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic Jets Collar Holder Neck Interface
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_6147f587_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {n : ℕ → ℕ} {m : ℕ}

/-- The two formulas for the length of a neck agree. -/
theorem stackingCutLength_waist (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) {τ : ℝ} (ht : 0 < τ) (ht1 : τ < 1) (z : StackingNormalizedHeightInput n m) (e : StackBridge n m) :
    stackingCutLength |Real.log τ| (bridgeWeight v q τ z e) = heightLength v q τ (e.1.val + 1) e.2 z := by
  rw [stackingCutLength_abs_log ht ht1.le]
  unfold heightLength cutLength bridgeWeight
  rw [div_mul_cancel₀ _ ht.ne']

section family
variable {W : ℝ × ℝ → ℝ × ℝ} {χ ψ : ℝ → ℝ} {κ κ' d r₀ A β q τ C : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m}
  {i : ℕ} {j : Fin (stackingHeightSourceCount n i)}

/-- The placed half necks are immersions in the interior. -/
theorem stacking_half_neck_good (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ univ z i j) {S₀ : ℝ} (h2 : 2 < S₀)
    (str : ∀ x, ∀ a b : ℝ, |neckStretch S₀ (heightLength v q τ i j (z x)) a - neckStretch S₀ (heightLength v q τ i j (z x)) b - (a - b)| ≤ 1 / 2 * |a - b|)
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x)) {k : X → ℝ → ℝ}
    (L : ∀ x, NeckLink S₀ (heightLength v q τ i j (z x)) (neckStretch S₀ (heightLength v q τ i j (z x))) (k x)) (x : X) (p : ℝ × ℝ) (hp : |p.1| < heightLength v q τ i j (z x)) (hφ : |p.2| < Real.pi / 2) : GoodAt (Y x) p := by
  have hk : |k x p.1| ≤ S₀ := abs_le.mpr ((L x).symm.change.mapsTo _ (abs_le.mp hp.le))
  obtain ⟨𝒳, h𝒳⟩ := stacking_neck_local_chart est nc h2 (mem_univ x) (str x) (fun x _ => hY x) (q₀ := (k x p.1, p.2)) hk (abs_le.mp hφ.le)
  have hD : {q : ℝ × ℝ | q.2 ∈ HalfAngle} ∈ 𝓝 (k x p.1, p.2) := continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds (abs_lt.mp hφ).1 (abs_lt.mp hφ).2)
  have g := (h𝒳.goodAt (pure_le_nhdsWithin (mem_univ x)) hD).of_length (L x)
  rwa [(L x).right] at g

variable [PreconnectedSpace X]

/-- **The operators of the half necks, conjugated to a fixed length, are continuous in the parameter.** -/
theorem stacking_half_neck_conj {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) ≤ 1) (o : X) (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ univ z i j)
    {S₀ : ℝ} (h2 : 2 < S₀) (hS : 0 < S₀) {len : X → ℝ} (hlen : ∀ x, len x = heightLength v q τ i j (z x)) (str : ∀ x, ∀ a b : ℝ, |neckStretch S₀ (len x) a - neckStretch S₀ (len x) b - (a - b)| ≤ 1 / 2 * |a - b|)
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x)) {k : X → ℝ → ℝ} (L : ∀ x, NeckLink S₀ (len x) (neckStretch S₀ (len x)) (k x)) (pos : ∀ x, 0 < len x)
    (T : ∀ x, ArticleBrokenHalfNeckHeight (pos x).le α →L[ℝ] HalfAngularSource (len x) α)
    (hT : ∀ x, IsHalfNeckOperator (pos x) (neckAngularInvariantJetSubmodule (pos x).le α).subtypeL (fun p => (stackingPhysicalWaist n m v q τ (z x) i j * Real.cosh p.1.1) ^ 2) (Y x) (T x)) :
    Continuous fun x => halfConj (L x) ha1 hS (pos x) (T x) := by
  obtain rfl : len = fun x => heightLength v q τ i j (z x) := funext hlen
  have tr (x : X) := (hT x).transport (r₀ := (neckAngularInvariantJetSubmodule hS.le α).subtypeL) (L x) ha1 hS (pos x) ((L x).halfJetEquiv ha1 hS (pos x)) (fun U => rfl) (neckStretch_left h2 _) (neckStretch_right h2 _)
    (stacking_half_neck_good est nc h2 str hY L x)
  obtain ⟨T', -, t1, t2⟩ := stacking_half_neck_continuous ha ha1 isPreconnected_univ (mem_univ o) est nc h2 hS (fun x _ => str x) (fun x _ => hY x) (neckAngularInvariantJetSubmodule hS.le α).subtypeL (Submodule.norm_subtypeL_le _) _ (tr o)
  exact (continuousOn_univ.mp t1).congr fun x => (t2 x (mem_univ _)).unique (tr x)

/-- **The conormals at the ends of the half necks, conjugated to a fixed length, are continuous in the parameter.** -/
theorem stacking_half_end_conj (ht : 0 < τ) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) ≤ 1) (o : X) (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ univ z i j)
    {S₀ : ℝ} (h2 : 2 < S₀) (hS : 0 < S₀) {len : X → ℝ} (hlen : ∀ x, len x = heightLength v q τ i j (z x)) (str : ∀ x, ∀ a b : ℝ, |neckStretch S₀ (len x) a - neckStretch S₀ (len x) b - (a - b)| ≤ 1 / 2 * |a - b|)
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x)) {k : X → ℝ → ℝ} (L : ∀ x, NeckLink S₀ (len x) (neckStretch S₀ (len x)) (k x)) (pos : ∀ x, 0 < len x) (right : Bool)
    (T : ∀ x, ArticleBrokenHalfNeckHeight (pos x).le α →L[ℝ] HalfNeumannC1Jet α)
    (hT : ∀ x, IsHalfNeckTrace (pos x) (neckAngularInvariantJetSubmodule (pos x).le α).subtypeL (cylinderEndpoint (pos x) right) (5 / 2 * Real.sqrt τ) (Y x) (T x)) :
    Continuous fun x => halfEndConj (L x) ha1 hS (pos x) (T x) := by
  obtain rfl : len = fun x => heightLength v q τ i j (z x) := funext hlen
  have tr (x : X) := (hT x).transport (r₀ := (neckAngularInvariantJetSubmodule hS.le α).subtypeL) (L x) ha1 hS (pos x) ((L x).halfJetEquiv ha1 hS (pos x)) (fun U => rfl) (endpoint_stretch h2 right hS (pos x)).1 (endpoint_stretch h2 right hS (pos x)).2
  obtain ⟨T', -, t1, t2⟩ := stacking_half_end_continuous ht ha ha1 isPreconnected_univ (mem_univ o) est nc h2 hS right (fun x _ => str x) (fun x _ => hY x) (half_trace_maps hS _) _ (tr o)
  exact (continuousOn_univ.mp t1).congr fun x => (t2 x (mem_univ _)).unique (tr x)


end family


end SteklovLean.Realization.Assembly
