module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Nonlinear.FixedPoint

@[expose] public section

/-! **The projected equation on every doubling of the family with `γ, b ≥ 1`, piece by piece.** For every small `d`, every force `‖F‖ ≤ d²` and every member of the common family there is exactly one `x = (u, z)` with `‖x‖ ≤ C |log τ|^N τ²` and
`H_F(u) = Ψ z`, `Λ u = 0`, with equal values and conormal derivatives at the cuts. The constants are chosen before `d` and `F`.

The solution is here a family of heights on the pieces of def:broken. That they are one `C²` height on the surface is a separate statement. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_0722fcb4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

section Data
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}

/-- **The initial error as one element of the data space**: the sources of the pieces with the opposite sign, zero gauges and zero jumps. -/
theorem exists_initial_data (G : SurfaceCharts EF EH I T) {flow : Phase × ℝ → Phase} {B : ℝ} (hB : 0 ≤ B)
    (sF : ∀ e, ∃ g : AngularSource (SF e) α, (∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, values g (p, (φ : AddCircle (2 * Real.pi))) = chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) (fun _ => 0) (p.1, φ)) ∧ ‖g‖ ≤ B)
    (sH : ∀ e, ∃ g : HalfAngularSource (SH e) α, (∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → values g p = chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ B)
    (sS : ∀ i, ∃ g : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space, ‖g‖ ≤ B ∧ ∀ p, filledDoublingA (T i).d < p.1 → (T i).outside R p →
      (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun g (sheetJetPoint (filledDoublingA (T i).d) p) = 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartCurvature flow (G.X i) 1 (fun _ => 0) p) :
    ∃ Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, G.ReadsInitial flow Y ∧ ‖Y‖ ≤ B := by
  choose f f1 f2 using sF
  choose h h1 h2 using sH
  choose s s2 s1 using sS
  refine ⟨((fun e => -f e, 0, fun e => -h e, 0), fun i => -s i, 0), ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p o1 o2 => ?_, rfl, rfl, rfl⟩, ?_⟩
  · rw [← f1 e p hp φ]; rfl
  · rw [← h1 e p hp hφ]; rfl
  · rw [← s1 i p o1 o2]
    exact congrFun (map_neg (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (s i)) _
  · have z {E : Type} [SeminormedAddCommGroup E] : ‖(0 : E)‖ ≤ B := norm_zero.trans_le hB
    exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hB).mpr fun e => (norm_neg (f e)).trans_le (f2 e), norm_prod_le_iff.mpr ⟨z,
      norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hB).mpr fun e => (norm_neg (h e)).trans_le (h2 e), z⟩⟩⟩, norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hB).mpr fun i => (norm_neg (s i)).trans_le (s2 i), z⟩⟩
end Data

/-- The radii of the fixed point in terms of `s = |log τ|` and `t = τ`. -/
theorem log_radii {A D E ρ : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E) (hρ : 0 < ρ) (N M : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ s t : ℝ, 1 ≤ s → 0 < t → Real.sqrt t ≤ 1 → Real.sqrt t * s ^ (N + (N + M)) ≤ ε → ∀ y : ℝ, y ≤ E * s ^ M * t ^ 2 →
      C * s ^ (N + M) * t ^ 2 ≤ ρ * t ∧ 8 * (A * s ^ N) * (D / t) * (C * s ^ (N + M) * t ^ 2) ≤ 1 ∧ 4 * (A * s ^ N) * y ≤ C * s ^ (N + M) * t ^ 2 := by
  let C := 4 * A * E + 1
  have hC : 0 < C := by positivity
  let F := 8 * A * D * C + 1
  have hF : 0 < F := by positivity
  refine ⟨C, min (ρ / C) (1 / F), hC, by positivity, fun s t hs ht s1 sm y hy => ?_⟩
  have h0 := Real.sqrt_nonneg t
  have sq := Real.mul_self_sqrt ht.le
  have x0 : 0 < s := by linarith
  have ts : t ≤ Real.sqrt t := by nlinarith
  have a1 : t * s ^ (N + (N + M)) ≤ min (ρ / C) (1 / F) := (mul_le_mul_of_nonneg_right ts (by positivity)).trans sm
  have a2 := a1.trans (min_le_left _ _)
  have a3 := a1.trans (min_le_right _ _)
  rw [le_div_iff₀ hC] at a2
  rw [le_div_iff₀ hF] at a3
  have mono : s ^ (N + M) ≤ s ^ (N + (N + M)) := pow_le_pow_right₀ hs (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc C * s ^ (N + M) * t ^ 2 = t * (t * s ^ (N + M) * C) := by ring
      _ ≤ t * (t * s ^ (N + (N + M)) * C) := by gcongr
      _ ≤ t * ρ := mul_le_mul_of_nonneg_left a2 ht.le
      _ = _ := mul_comm _ _
  · have e : 8 * (A * s ^ N) * (D / t) * (C * s ^ (N + M) * t ^ 2) = t * s ^ (N + (N + M)) * (F - 1) := by
      simp only [F]; field_simp; ring
    rw [e]
    have : 0 ≤ t * s ^ (N + (N + M)) := by positivity
    linarith
  · calc 4 * (A * s ^ N) * y ≤ 4 * (A * s ^ N) * (E * s ^ M * t ^ 2) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = (C - 1) * (s ^ (N + M) * t ^ 2) := by simp only [C]; ring
      _ ≤ _ := by have : 0 ≤ s ^ (N + M) * t ^ 2 := by positivity
                  linarith


end SteklovLean.Realization.Assembly
