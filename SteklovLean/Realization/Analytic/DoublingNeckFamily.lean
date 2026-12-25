module

public import SteklovLean.Realization.Analytic.NeckContinuity
public import SteklovLean.Realization.Analytic.NeckLocalCharts
public import SteklovLean.Realization.Analytic.NeckWeights

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:continuity: the interior operators of the necks of the doubling are continuous in the force.** After the identification of the lengths by `neckStretch`, the operators `𝔯² Ω J Ω⁻¹` of the necks act between the fixed spaces
of the neck of length `S₀`. They are continuous in the force on the ball of radius `d²`, in the operator norm. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph Collar
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_30b70f82_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {γ b : ℕ} [NeZero γ] [NeZero b]

/-- The waists of the necks as functions of the force. -/
def fullWaist (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (i : ZMod γ) (F : IndependentDoublingForces γ b) : ℝ := referenceWaist γ b d * (referenceLift γ b d F).2.2.1 i
def halfWaist (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (j : ZMod b) (F : IndependentDoublingForces γ b) : ℝ := referenceWaist γ b d * (referenceLift γ b d F).2.2.2.1 j

theorem IsFullNeckChart.waist_pos {χ ψ : ℝ → ℝ} {α K d : ℝ} {i : ZMod γ} {F : IndependentDoublingForces γ b} {X : ℝ × ℝ → ExteriorAmbient} (h : IsFullNeckChart χ ψ α K d i F X) : 0 < fullWaist γ b d i F := by
  obtain ⟨z, hz, _, _, _, S, B, gap, data, -⟩ := h
  have := data.1
  rwa [congrFun (referenceLift_isLift γ b hz).fullWeight i] at this

theorem IsHalfNeckChart.waist_pos {χ ψ : ℝ → ℝ} {α K d : ℝ} {j : ZMod b} {F : IndependentDoublingForces γ b} {X : ℝ × ℝ → ExteriorAmbient} (h : IsHalfNeckChart χ ψ α K d j F X) : 0 < halfWaist γ b d j F := by
  obtain ⟨z, hz, _, _, S, B, v, data, -⟩ := h
  have := data.1
  rwa [congrFun (referenceLift_isLift γ b hz).boundaryWeight j] at this

theorem IsFullNeckChart.periodic {χ ψ : ℝ → ℝ} {α K d : ℝ} {i : ZMod γ} {F : IndependentDoublingForces γ b} {X : ℝ × ℝ → ExteriorAmbient} (h : IsFullNeckChart χ ψ α K d i F X) (q : ℝ × ℝ) : X (q + (0, 2 * Real.pi)) = X q := by
  obtain ⟨z, hz, h0, h1, h, S, B, gap, data, -, -, rfl⟩ := h
  beta_reduce
  unfold doublingFullNeck
  beta_reduce
  rw [neckPiece_periodic]

/-- **The operators of the full necks of the doubling are continuous in the force.** `T₀` is the operator at the force `0`. -/
theorem doubling_full_neck_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : ZMod γ) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (fullLength γ b d i F) x - neckStretch S₀ (fullLength γ b d i F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsFullNeckChart χ ψ α K d i F (X F)) →
      let w := fun F (p : AngularCylinder S₀) => neckWeight S₀ (fullWaist γ b d i F) (fullLength γ b d i F) p.1
      let Z := fun F (q : ℝ × ℝ) => X F (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)
      ∀ T₀ : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S₀ α, IsNeckOperator hS (w 0) (Z 0) T₀ →
        ∃ T : IndependentDoublingForces γ b → NeckC2HolderJet hS.le α →L[ℝ] AngularSource S₀ α, T 0 = T₀ ∧ ContinuousOn T (closedBall 0 (d ^ 2)) ∧ ∀ F ∈ closedBall 0 (d ^ 2), IsNeckOperator hS (w F) (Z F) (T F) := by
  obtain ⟨δ, r, -, -, loc⟩ := doubling_neck_local_charts γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'
  have hα : 0 < α := by exact_mod_cast ha
  have hα1 : α ≤ 1 := by exact_mod_cast ha1.le
  filter_upwards [loc] with d loc
  obtain ⟨cF, cH, lF, lH⟩ := loc
  have pre : IsPreconnected (closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) := (convex_closedBall _ _).isPreconnected
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  intro i S₀ h2 hS str X hX w Z T₀ hT₀
  obtain ⟨W, cW, W1, W2⟩ := neck_weights (α := α) (X := AngularCylinder S₀) (S := S₀) (π := fun p => p.1.1) hα hα1 (fun p => p.1.2) (fun p q => le_max_left (dist p.1 q.1) (dist p.2 q.2)) S₀
  have cv : ContinuousOn (fun F => (fullWaist γ b d i F, fullLength γ b d i F)) (closedBall 0 (d ^ 2)) :=
    (continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn (continuous_fst.comp_continuousOn (cF i))))).prodMk (continuous_snd.comp_continuousOn (cF i))
  have eW (F) : values (W (fullWaist γ b d i F, fullLength γ b d i F)) = w F := funext fun p => W1 _ p
  obtain ⟨w', hw'⟩ := W2 (fullWaist γ b d i 0, fullLength γ b d i 0) (hX 0 z0).waist_pos
  obtain ⟨T, t0, t1, t2⟩ := exists_continuous_neck hS ha ha1.le pre (cF i) (X := Z) (fun F hF q => by
      have := (hX F hF).periodic (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)
      simpa [Z] using this)
    (fun F₀ hF₀ q hq => by
      obtain ⟨𝒳, h𝒳⟩ := lF i S₀ h2 F₀ hF₀ (str F₀ hF₀) X hX q (abs_le.mpr hq.1) (abs_le.mpr hq.2)
      exact ⟨𝒳, h𝒳.mono_set (subset_univ _)⟩) (cW.comp_continuousOn cv) z0 hw' (T₁ := T₀) (by
      change IsNeckOperator hS (values (W _)) _ _
      rw [eW]; exact hT₀)
  refine ⟨T, t0, t1, fun F hF => ?_⟩
  have := t2 F hF
  change IsNeckOperator hS (values (W _)) _ _ at this
  rwa [eW] at this

/-- **The operators of the half necks of the doubling are continuous in the force.** The height space is any space `E` with a contraction `r` to the heights of the full neck; for the half necks it is the space of invariant heights with
its inclusion (`half_inclusion_norm`). -/
theorem doubling_half_neck_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (j : ZMod b) (S₀ : ℝ) (_ : 2 < S₀) (hS : 0 < S₀),
      (∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ, |neckStretch S₀ (halfLength γ b d j F) x - neckStretch S₀ (halfLength γ b d j F) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckChart χ ψ α K' d j F (X F)) →
      let w := fun F (p : HalfAngularCylinder S₀) => neckWeight S₀ (halfWaist γ b d j F) (halfLength γ b d j F) p.1
      let Z := fun F (q : ℝ × ℝ) => X F (neckStretch S₀ (halfLength γ b d j F) q.1, q.2)
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E →L[ℝ] NeckC2HolderJet hS.le α), ‖r‖ ≤ 1 →
      ∀ T₀ : E →L[ℝ] HalfAngularSource S₀ α, IsHalfNeckOperator hS r (w 0) (Z 0) T₀ →
        ∃ T : IndependentDoublingForces γ b → E →L[ℝ] HalfAngularSource S₀ α, T 0 = T₀ ∧ ContinuousOn T (closedBall 0 (d ^ 2)) ∧ ∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckOperator hS r (w F) (Z F) (T F) := by
  obtain ⟨δ, r, -, -, loc⟩ := doubling_neck_local_charts γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'
  have hα : 0 < α := by exact_mod_cast ha
  have hα1 : α ≤ 1 := by exact_mod_cast ha1.le
  filter_upwards [loc] with d loc
  obtain ⟨cF, cH, lF, lH⟩ := loc
  have pre : IsPreconnected (closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) := (convex_closedBall _ _).isPreconnected
  have z0 : (0 : IndependentDoublingForces γ b) ∈ closedBall 0 (d ^ 2) := mem_closedBall_self (sq_nonneg d)
  intro j S₀ h2 hS str X hX w Z E _ _ r' hr T₀ hT₀
  obtain ⟨W, cW, W1, W2⟩ := neck_weights (α := α) (X := HalfAngularCylinder S₀) (S := S₀) (π := fun p => p.1.1) hα hα1 (fun p => p.1.2) (fun p q => le_max_left (dist p.1 q.1) (dist p.2 q.2)) S₀
  have cv : ContinuousOn (fun F => (halfWaist γ b d j F, halfLength γ b d j F)) (closedBall 0 (d ^ 2)) :=
    (continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn (continuous_fst.comp_continuousOn (cH j))))).prodMk (continuous_snd.comp_continuousOn (cH j))
  have eW (F) : values (W (halfWaist γ b d j F, halfLength γ b d j F)) = w F := funext fun p => W1 _ p
  obtain ⟨w', hw'⟩ := W2 (halfWaist γ b d j 0, halfLength γ b d j 0) (hX 0 z0).waist_pos
  obtain ⟨T, t0, t1, t2⟩ := exists_continuous_half_neck hS (r := r') hr ha ha1.le pre (cH j) (X := Z)
    (fun F₀ hF₀ q hq => by
      obtain ⟨𝒳, h𝒳⟩ := lH j S₀ h2 F₀ hF₀ (str F₀ hF₀) X hX q (abs_le.mpr hq.1) hq.2
      exact ⟨𝒳, h𝒳.mono_set fun q hq => hq.2⟩) (cW.comp_continuousOn cv) z0 hw' (T₁ := T₀) (by
      change IsHalfNeckOperator hS r' (values (W _)) _ _
      rw [eW]; exact hT₀)
  refine ⟨T, t0, t1, fun F hF => ?_⟩
  have := t2 F hF
  change IsHalfNeckOperator hS r' (values (W _)) _ _ at this
  rwa [eW] at this


end Steklov.Realization.Analytic
