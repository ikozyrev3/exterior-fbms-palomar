module

public import SteklovLean.Realization.Assembly.GlobalHeightOn
public import SteklovLean.Realization.Assembly.Rims
public import SteklovLean.Realization.Nonlinear.BrokenEnds
public import SteklovLean.Realization.Nonlinear.SheetSurfaceScale

@[expose] public section

/-! **An element of `X_M` on the ends of `M`.** If the chart of the sheet `i` is the parametrization `φ` of an end of `M` for `q.1 ≥ S₁`, then the height `w` of an element `x` of `X_M` is on this end `w₀ + e^{-δt} g` with `|w₀| ≤ B` and `g` of `C^{2,α}` norm at most `4 B`, for `‖x‖ < B`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_f44d2db3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


/-- Far from the centres the glued chart is the outer sheet. -/
theorem gluedChart_end {J : Type} [Finite J] {ρ : ℝ} {t θ l : J → ℝ} {O : Pl → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient} (hl : ∀ j, 0 < l j) : ∃ B : ℝ, ∀ q : Pl, B ≤ q.1 → gluedChart ρ t θ l O Z q = O q := by
  obtain ⟨B, hB⟩ := (finite_range fun j => t j + 37 / 20 * ρ / l j).bddAbove
  refine ⟨B, fun q hq => gluedChart_out fun j => ?_⟩
  have a : t j + 37 / 20 * ρ / l j ≤ q.1 := (hB ⟨j, rfl⟩).trans hq
  have b : 37 / 20 * ρ ≤ l j * (q.1 - t j) := by
    rw [← div_le_iff₀' (hl j)]; linarith
  exact b.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (centreCoord (t j) (θ j) (l j) q)))

/-- Far points lie on the closed sheet outside the holes. -/
theorem closedOutside_end (T : ReferenceSheet) (R : ℝ) : ∃ B : ℝ, ∀ q : Pl, B ≤ q.1 → q ∈ closedOutside T R := by
  obtain ⟨B, hB⟩ := (finite_range fun j => sheetTau T.tF j + sheetHole R T.tF j).bddAbove
  refine ⟨max B (filledDoublingA T.d), fun q hq => ⟨(le_max_right _ _).trans hq, fun j => ?_⟩⟩
  have a : sheetTau T.tF j + sheetHole R T.tF j ≤ q.1 := (hB ⟨j, rfl⟩).trans ((le_max_left _ _).trans hq)
  exact (by linarith : sheetHole R T.tF j ≤ q.1 - sheetTau T.tF j).trans ((le_abs_self _).trans (fst_le_holeDist _ _ q))

/-- **The ends.** The start `S₀` of the end does not depend on `x`. -/
theorem IsHeightOf.onEnd (hα : 0 < (α : ℝ)) (G : SurfaceCharts EF EH I T) (i : I) {φ : Pl → ExteriorAmbient} {S₁ : ℝ} (hφ : ∀ q : Pl, S₁ ≤ q.1 → G.X i q = φ q) :
    ∃ S₀ : ℝ, ∀ {M : Set ExteriorAmbient} {m : ℝ} {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} {x : BrokenHeights hF hH T hR α δ} {w : ExteriorAmbient → ℝ}, IsHeightOf G M m εF εH σ x w → |σ i| = 1 → ∀ {B : ℝ}, ‖x‖ < B → ∀ {S : ℝ}, S₀ < S →
      ∃ w₀, |w₀| ≤ B ∧ SteklovLean.Realization.Flux.EndDecay.endHeight α δ (4 * B) S w₀ fun q => w (φ q) := by
  obtain ⟨S₂, out⟩ := closedOutside_end (T i) R
  refine ⟨max (max S₁ S₂) (filledDoublingT (T i).d + 12), ?_⟩
  intro M m εF εH σ x w h σ1 B hB S hS
  have hx : ‖x.2 i‖ < B := ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans_lt hB
  obtain ⟨-, -, l, g, hl, e, hg⟩ := (SheetHeightData.mk (T i) R hR α δ).bound_of_lt hx
  have pb := (hg.restrict (D' := {p : Pl | max (max S₁ S₂) (filledDoublingT (T i).d + 12) ≤ p.1}) fun p (hp : _ ≤ p.1) => show _ ≤ p.1 from (le_max_right _ _).trans hp).smul (σ i)
  rw [σ1, one_mul] at pb
  refine ⟨σ i * l, by rw [abs_mul, σ1, one_mul]; exact hl, endHeight_of_patch hα pb hS fun p hp => ?_⟩
  have s1 : S₁ ≤ p.1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hp.le
  have s2 : S₂ ≤ p.1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hp.le
  rw [← hφ p s1, h.sheet i p (out p s2)]
  have k : (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) p = l + Real.exp (-δ * p.1) * g p := e p ((le_max_right _ _).trans hp.le)
  rw [k]; ring


end Steklov.Realization.Nonlinear
