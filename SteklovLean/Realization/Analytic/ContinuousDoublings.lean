module

public import SteklovLean.Realization.Analytic.DoublingPairExists
public import SteklovLean.Realization.Analytic.DoublingSolutionContinuity
public import SteklovLean.Realization.Analytic.DoublingUniqueReflection

@[expose] public section

/-! **The solutions `(u(F), z(F))` on the doublings depend continuously on the force.** `γ, b ≥ 1`, all small `d`, no hypothesis on the surfaces. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Assembly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_1876a4b0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

namespace DoublingPair
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {P : DoublingParameters} {C₂ ρh Qh C₅ ρf Qf : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {α' : ℝ≥0} {hα1' : (α' : ℝ) ≤ 1} {δ δ' K1 c0 : ℝ} {k k' : ℕ}
  (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k')


/-- **A continuous family of solutions.** `u F` solves the projected equation on the surface of the force `F` in the space of the exponent `α'`, without jumps at the cuts, with the exact free boundary, `‖u F‖ ≤ R`. `x F` is the same function in the space of the exponent `α`; moved to the
surface of the force `0` it is continuous in `F`, and so are the amplitudes `z(F)`. -/
structure IsContinuousSolution (flow : Phase × ℝ → Phase) (R : ℝ) (u : ∀ F, 𝓠.high.Heights F) (x : ∀ F, 𝓠.low.Heights F) : Prop where
  bound : ∀ F, ‖u F‖ ≤ R
  solution : ∀ F, 𝓠.high.IsSolution flow F (u F)
  jumps : ∀ F, ∃ y, 𝓠.high.IsImage F (u F) y ∧ y.2.2 = 0
  free : ∀ F, 𝓠.high.IsFree flow F (u F)
  same : ∀ F, 𝓠.Same F (x F) (u F)
  height : ∃ eX eY, 𝓠.low.IsTransport eX eY ∧ Continuous fun F => eX F (x F)
  zF : Continuous fun F => (u F).1.2.1
  zH : Continuous fun F => (u F).1.2.2.2

variable {𝓠}
/-- The continuous family from the constants: `R = g τ²`, `M`, `M'` bound the changes of variables, `I` the inclusion of the spaces, `2 s`, `2 s'` the inverse operators. -/
theorem exists_continuousSolution {τ g I M M' s s' ρ ρ' D D' ρf' η : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hg : 0 ≤ g) (hI : 0 ≤ I) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hs : 0 ≤ s) (hs' : 0 ≤ s') (hD : 0 ≤ D) (hD' : 0 ≤ D') (hη : 0 < η)
    (hαα : α < α') (hδ : 0 ≤ δ) (hδδ : δ < δ') (hc0 : 0 < c0) {εL sL εH : ForceBall γ b d → ℝ} (oL : 𝓠.low.HasOperators εL sL) (sl : ∀ F, sL F ≤ s) (rL : 𝓠.low.HasRemainders flow (ρ * τ) (D / τ)) (oH : 𝓠.high.HasOperators εH fun _ => s') (rH : 𝓠.high.HasRemainders flow (ρ' * τ) (D' / τ))
    (tL : 𝓠.low.Transport M) (tH : 𝓠.high.Transport M') (lk : 𝓠.high.HasLinks) (lim : ∀ F₀, 𝓠.high.HasCurvatureLimits flow η F₀) (ext : 𝓠.high.IsExterior) (al : 𝓠.low.AreAdmissible) (ah : 𝓠.high.AreAdmissible)
    (inc : ∀ F (u : 𝓠.high.Heights F), ∃ x : 𝓠.low.Heights F, 𝓠.Same F x u ∧ ‖x‖ ≤ I * ‖u‖) (free : ∀ F (u : 𝓠.high.Heights F), ‖u‖ ≤ ρf' * τ → 𝓠.high.IsFree flow F u) (init : 𝓠.high.HasInitial flow s' (g * τ ^ 2)) (n1 : g * τ ^ 2 ≤ ρ' * τ) (n2 : 8 * s' * (D' / τ) * (g * τ ^ 2) ≤ 1)
    (e1 : I * g * τ ≤ ρ) (e2 : M * (M * (I * g)) * τ ≤ ρ) (e3 : 4 * s * D * (M * (M * (I * g)) + I * g) * τ ≤ 1) (e4 : M' * (M' * g) * τ ≤ ρ') (e5 : M' * g * τ ≤ η / 4) (e6 : g * τ ≤ ρf') :
    ∃ u x, 𝓠.IsContinuousSolution flow (g * τ ^ 2) u x ∧ ∀ F, ‖x F‖ ≤ I * (g * τ ^ 2) ∧ 𝓠.low.IsSolution flow F (x F) ∧ ∃ y, 𝓠.low.IsImage F (x F) y ∧ y.2.2 = 0 := by
  have R0 : 0 ≤ g * τ ^ 2 := by positivity
  obtain ⟨mL, fL⟩ := DoublingOperatorFamily.exists_maps oL rL (s := 2 * s) fun F => by linarith [sl F]
  obtain ⟨mH, fH⟩ := DoublingOperatorFamily.exists_maps oH rH (s := 2 * s') fun F => le_rfl
  obtain ⟨tL⟩ := DoublingOperatorFamily.Transport.exists_transports (A := mL.𝒜) (fun F x => (mL.image F x _).mpr rfl) tL
  obtain ⟨tH⟩ := DoublingOperatorFamily.Transport.exists_transports (A := mH.𝒜) (fun F x => (mH.image F x _).mpr rfl) tH
  choose u hu solu ju using mH.exists_solution fH (by positivity) (by positivity) R0 n1 (by linarith) init rfl
  choose x same hx using fun F => inc F (u F)
  have sx (F) := (same F).solution mL mH ah (solu F) (ju F)
  have hx' (F) : ‖x F‖ ≤ I * (g * τ ^ 2) := (hx F).trans (mul_le_mul_of_nonneg_left (hu F) hI)
  have fr (F) : 𝓠.high.IsFree flow F (u F) := free F _ ((hu F).trans (by nlinarith))
  have c := continuous_solution hαα hδ hδδ hc0 (by positivity) (by positivity) hM (by positivity) hM' mL mH tL tH lk lim ext al ah (fun F u => (inc F u).imp fun _ h => h.1) same hx' hu (fun F => (sx F).1) solu (fun F => (sx F).2) fr
    (by nlinarith) (by nlinarith)
    (by
      have : 2 * (2 * s) * (D / τ) * (M * (M * (I * (g * τ ^ 2))) + I * (g * τ ^ 2)) = 4 * s * D * (M * (M * (I * g)) + I * g) * τ := by field_simp; ring
      rw [this]; exact e3) n1 (by nlinarith)
    (by
      have : M' * (g * τ ^ 2) ≤ η / 4 * 1 := by
        calc M' * (g * τ ^ 2) = M' * g * τ * τ := by ring
          _ ≤ η / 4 * 1 := mul_le_mul e5 hτ1 hτ.le (by positivity)
      linarith)
  obtain ⟨z1, z2⟩ := continuous_amplitudes tL c
  exact ⟨u, x, ⟨hu, solu, fun F => ⟨mH.𝒜 F (u F), (mH.image F _ _).mpr rfl, ju F⟩, fr, same, ⟨tL.eX, tL.eY, tL.is, c⟩, z1.congr fun F => (same F).zF, z2.congr fun F => (same F).zH⟩, fun F => ⟨hx' F, (sx F).1, mL.𝒜 F (x F), (mL.image F _ _).mpr rfl, (sx F).2⟩⟩

theorem referenceLogScale_eq (hτ1 : referenceWaist γ b d ≤ 1) (F : IndependentDoublingForces γ b) : (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).s = |Real.log (referenceWaist γ b d)| := by
  change -Real.log (referenceWaist γ b d) = _
  exact (abs_of_nonpos (Real.log_nonpos (referenceWaist_pos (γ := γ) (b := b) d).le hτ1)).symm
end DoublingPair

/-- **The solutions of the projected equation on the doublings are continuous in the force** (`γ, b ≥ 1`). There is a common family of surfaces for all forces of the ball `‖F‖ ≤ d²`, for all small `d`, with solutions `(u F, z F)` of norm at most `Cs |log τ|^N τ²`, `τ` the scale of the bridges, that have no jumps and the exact free boundary; moved to the surface of the force `0`,
the solution is continuous in `F` in the space of the exponent `α`, and `z F` is continuous. The scale functions `𝔯` of the sheets are invariant under the reflection `θ ↦ -θ`,
and every solution `u F` has a geometric reflection that is `u F` itself as soon as it solves the projected equation without jumps (`HasUniqueReflection`). In both spaces the solution is unique in a ball of radius `C |log τ|^N τ²` (`IsUniqueSolution`), in particular in the space where it is continuous. -/
theorem exists_continuous_doublings {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α α' : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hα1' : (α' : ℝ) < 1) (hαα : α < α') {δ δ' : ℝ} (hδ : 0 < δ) (hδδ : δ < δ') (hδ1' : δ' < 1) {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ P : DoublingParameters, P.Admissible ∧ ∃ (C₂ ρh Qh C₅ ρf Qf K1 Cs Cx : ℝ) (N k k' Nx : ℕ), (0 < C₂ ∧ 0 < Cs ∧ 0 < Cx) ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
      (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1.le α' hα1'.le δ δ' K1 c0 k k'),
        ∃ (sym : ∀ F r p, 𝓠.𝔯 F r (cylReflect 0 p) = 𝓠.𝔯 F r p) (u : ∀ F, 𝓠.high.Heights F) (x : ∀ F, 𝓠.low.Heights F),
          𝓠.IsContinuousSolution flow (Cs * |Real.log (referenceWaist γ b d)| ^ N * referenceWaist γ b d ^ 2) u x ∧ (∀ F, 𝓠.high.HasUniqueReflection sym flow F (u F)) ∧
            (∀ F, 𝓠.high.IsUniqueSolution flow (Cs * |Real.log (referenceWaist γ b d)| ^ N * referenceWaist γ b d ^ 2) F (u F)) ∧ ∀ F, 𝓠.low.IsUniqueSolution flow (Cx * |Real.log (referenceWaist γ b d)| ^ Nx * referenceWaist γ b d ^ 2) F (x F) := by
  have hα' : 0 < (α' : ℝ) := hα.trans (NNReal.coe_lt_coe.mpr hαα)
  have hδ1 : δ < 1 := hδδ.trans hδ1'
  have hδ' : 0 < δ' := hδ.trans hδδ
  obtain ⟨P, hP, C₂, ρh, Qh, C₅, ρf, Qf, K1, E, ρ, D, E', ρ', D', Cs, p, k, p', N, k', ⟨hC₂, hC₅⟩, hK1, ⟨hE, hρ, hD⟩, ⟨hE', hρ', hD', hCs⟩, pair⟩ := exists_doublingPair fl hflow hη hV γ b χ hψ h0 h1 hM hα hα1 hα' hα1' hαα.le hδ hδ1 hδ' hδ1' hc0
  have hCZ : 0 < max C₂ C₅ := lt_max_of_lt_left hC₂
  obtain ⟨A, m, hA, opL⟩ := doubling_glued_operator_continuous γ b χ hψ h0 h1 hM hα hα1 hδ hδ1 20 k (by norm_num : (1 : ℝ) ≤ 12) hK1 (by norm_num : (0 : ℝ) ≤ 12) hc0 (4 * P.K) (4 * P.L) P.r hCZ hC₂.le
  obtain ⟨A', m', hA', opH⟩ := doubling_glued_operator_continuous γ b χ hψ h0 h1 hM hα' hα1' hδ' hδ1' 20 k' (by norm_num : (1 : ℝ) ≤ 12) hK1 (by norm_num : (0 : ℝ) ≤ 12) hc0 P.K P.L P.r hCZ hC₂.le
  have limits := doubling_curvature_limits γ b χ hψ h0 h1 hM hα' hα1' hδ'.le hδ1'.le 20 k' 12 12 K1 c0 P.K P.L P.r C₂ hCZ
  obtain ⟨ρf', hρf', free⟩ := ChartedDoubling.exists_freeBoundary fl hflow hη hV γ b χ hψ h0 h1 hM hα' hα1' hP (C₅ := C₅) hC₂ ρh Qh ρf Qf
  have exterior := ChartedDoubling.exists_exterior γ b χ hψ h0 h1 hM flow hα' hα1' hP (C₅ := C₅) hC₂ ρh Qh ρf Qf
  -- the bounds
  have bL := LogBounded.log γ b
  have bQ := LogBounded.radius γ b
  have bg := (LogBounded.const (γ := γ) (b := b) hCs.le).mul (bL.pow N)
  have bB := ((LogBounded.const (γ := γ) (b := b) zero_le_one).add ((LogBounded.const (Nat.cast_nonneg (α := ℝ) k)).mul (bQ.pow k))).add ((LogBounded.const (Nat.cast_nonneg (α := ℝ) k')).mul (bQ.pow k'))
  have bI := (LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 26738688000 * 96)).mul (bB.pow 4)
  have bM := (LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 20 * 512 ^ 3)).add ((LogBounded.const hA).mul (((LogBounded.inv γ b).mul bQ).pow m))
  have bM' := (LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 20 * 512 ^ 3)).add ((LogBounded.const hA').mul (((LogBounded.inv γ b).mul bQ).pow m'))
  have bs := (LogBounded.const (γ := γ) (b := b) (Nat.cast_nonneg (α := ℝ) k)).mul (bL.pow k)
  have bs' := (LogBounded.const (γ := γ) (b := b) (Nat.cast_nonneg (α := ℝ) k')).mul (bL.pow k')
  have uniq := normalized_reference_unique γ b χ hα' hα1' hδ' hδ1' 20 (by norm_num : (1 : ℝ) ≤ 12) hK1 (by norm_num : (0 : ℝ) ≤ 12) hc0
  have bG := bI.mul bg
  have bMM := bM.mul (bM.mul bG)
  obtain ⟨CG, mG, hCG, boundG⟩ := id bG
  have bx := (LogBounded.const (γ := γ) (b := b) (by positivity : 0 ≤ CG + 1)).mul (bL.pow mG)
  refine ⟨P, hP, C₂, ρh, Qh, C₅, ρf, Qf, K1, Cs, CG + 1, N, k, k', mG, ⟨hC₂, hCs, by positivity⟩, ?_⟩
  filter_upwards [boundG, bx.small hρ, ((((LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 8)).mul bs).mul (LogBounded.const hD)).mul bx).small one_pos, pair, opL, opH, limits, free, exterior, waist_log_large γ b, eventually_normalized_geometry γ b (Nat.cast_nonneg (α := ℝ) k) k, eventually_matched_centres γ b, bG.small hρ, bMM.small hρ,
    ((((LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 4)).mul bs).mul (LogBounded.const hD)).mul (bMM.add bG)).small one_pos, (bM'.mul (bM'.mul bg)).small hρ', (bM'.mul bg).small (by positivity : 0 < η / 4), bg.small hρf',
    uniq, eventually_normalized_geometry γ b (Nat.cast_nonneg (α := ℝ) k') k', (((LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 8)).mul bs').mul ((LogBounded.const hE').mul (bL.pow p'))).small_sqrt one_pos,
    ((((LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 24)).mul bs').mul (LogBounded.const hD')).mul bg).small one_pos, ((LogBounded.const (γ := γ) (b := b) (by norm_num : (0 : ℝ) ≤ 3)).mul bg).small hρ']
    with d boundG x1 x2 pair opL opH limits free exterior large geo cen e1 e2 e3 e4 e5 e6 uniq geo' e7 e8 e9
  obtain ⟨hd, hd1, hc, hc1, 𝓠, sym, ⟨oL, rL⟩, ⟨oH, rH⟩, ah, init, n1, n2⟩ := pair
  obtain ⟨_, geo⟩ := geo
  obtain ⟨_, geo'⟩ := geo'
  have nF (F : ForceBall γ b d) : ‖F.1‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp F.2
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  have al : 𝓠.low.AreAdmissible := fun F => by
    choose K r1 h using fun r => 𝓠.low.admissible hα hα1 hδ.le hδ1.le hc0 (by norm_num) (by norm_num) F (geo F.1 (nF F)) (cen hd F.1 (nF F) (𝓠.low.W F).z (𝓠.low.W F).hz) r
    exact ⟨K, r1, h⟩
  obtain ⟨lk, lim⟩ := limits hd hd1 hc hc1 𝓠.high
  have q0 : 0 ≤ 1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))| := by positivity
  have i0 := inv_nonneg.mpr hd.le
  have w1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (pow_nonneg q0 k)
  have w2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k') (pow_nonneg q0 k')
  refine ⟨hd, hd1, hc, hc1, 𝓠, sym, ?_⟩
  have alH : 𝓠.high.AreLogAdmissible := DoublingOperatorFamily.areLogAdmissible hα' hα1' hδ'.le hδ1'.le hc0 (by norm_num) (by norm_num) (fun F => geo' F.1 (nF F)) fun F => cen hd F.1 (nF F) (𝓠.high.W F).z (𝓠.high.W F).hz
  have unH : 𝓠.high.ReferenceIsUnique := fun F => uniq hd hd1 F.1 (nF F) (𝓠.hF F) (𝓠.hH F) _ _ _ (cen hd F.1 (nF F) (𝓠.high.W F).z (𝓠.high.W F).hz) (𝓠.κ' F) (𝓠.G' F)
  have sL (F : ForceBall γ b d) : k * (normalizedData (branchRadius γ b) hd F.1 (referenceWaist γ b d)).s ^ k ≤ k * |Real.log (referenceWaist γ b d)| ^ k := (congrArg (fun s : ℝ => k * s ^ k) (DoublingPair.referenceLogScale_eq large.2 F.1)).le
  suffices fin : ∃ u x, 𝓠.IsContinuousSolution flow (Cs * |Real.log (referenceWaist γ b d)| ^ N * referenceWaist γ b d ^ 2) u x ∧ ∀ F, ‖x F‖ ≤ _ * (Cs * |Real.log (referenceWaist γ b d)| ^ N * referenceWaist γ b d ^ 2) ∧ 𝓠.low.IsSolution flow F (x F) ∧ ∃ y, 𝓠.low.IsImage F (x F) y ∧ y.2.2 = 0 by
    obtain ⟨u, x, h, hx⟩ := fin
    refine ⟨u, x, h, ?_, fun F => DoublingOperatorFamily.solutions_unique (by positivity) (by positivity) oH (fun _ => le_rfl) rH ah n1 n2 F (h.bound F) (h.solution F) (h.jumps F),
      fun F => DoublingOperatorFamily.solutions_unique (s := k * |Real.log (referenceWaist γ b d)| ^ k) (by positivity) (by positivity) oL sL rL al ?_ ?_ F ((hx F).1.trans ?_) (hx F).2.1 (hx F).2.2⟩
    rotate_left
    · calc _ = (CG + 1) * |Real.log (referenceWaist γ b d)| ^ mG * referenceWaist γ b d * referenceWaist γ b d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right x1 ht.le
    · refine le_trans (le_of_eq ?_) x2
      field_simp
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (boundG.2.trans ?_) (by positivity)
      gcongr
      linarith
    refine fun F => DoublingOperatorFamily.hasUniqueReflection (by positivity) (by positivity) (by positivity) oH rH alH unH sym (by positivity) ?_ ?_ ?_ init F (h.bound F) (h.solution F) (h.jumps F)
    · calc _ = 3 * (Cs * |Real.log (referenceWaist γ b d)| ^ N) * referenceWaist γ b d * referenceWaist γ b d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e9 ht.le
    · refine le_trans (le_of_eq ?_) e7
      ring
    · refine le_trans (le_of_eq ?_) e8
      field_simp
  refine DoublingPair.exists_continuousSolution (𝓠 := 𝓠) ht large.2 (by positivity) (by positivity) (M := 20 * 512 ^ 3 + A * (d⁻¹ * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|)) ^ m) (M' := 20 * 512 ^ 3 + A' * (d⁻¹ * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|)) ^ m')
    (by positivity) (by positivity) (s := k * |Real.log (referenceWaist γ b d)| ^ k) (by positivity) (by positivity) hD hD' hη hαα hδ.le hδδ hc0 oL (fun F => ?_) rL oH rH (opL hd hd1 hc hc1 𝓠.low) (opH hd hd1 hc hc1 𝓠.high) lk (lim fl hflow hV)
    (fun F => exterior hd hd1 hc hc1 F.1 (nF F) (𝓠.S F) k' (𝓠.κ' F) (𝓠.G' F) (𝓠.rad' F) (𝓠.hF F) (𝓠.hH F) δ') al ah (fun F u => ?_)
    (fun F u hu => free hd hd1 hc hc1 F.1 (nF F) (𝓠.S F) k' (𝓠.κ' F) (𝓠.G' F) (𝓠.rad' F) (𝓠.hF F) (𝓠.hH F) δ' hδ'.le hδ1'.le u hu) init n1 n2 e1 e2 e3 e4 e5 e6
  · exact sL F
  · obtain ⟨x, hx, nx⟩ := DoublingPair.exists_same hα hαα.le hδ.le hδδ.le hδ1'.le al ah (B := 1 + k * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ k + k' * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ k') (by linarith) (by linarith) (by linarith) F u
    exact ⟨x, hx, nx.trans_eq (by ring)⟩


end Steklov.Realization.Analytic
