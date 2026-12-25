module

public import SteklovLean.Realization.Assembly.DoublingCuts
public import SteklovLean.Realization.Assembly.ProjectedGlobal

@[expose] public section

/-! **prop:projected at fixed force for the doublings with `γ, b ≥ 1`.** For every small `d`, every force `‖F‖ ≤ d²` and every member of the common family there is exactly one global height `u ∈ X_M` with multipliers `z` such that `‖(u, z)‖ ≤ C |log τ|^N τ²`,
`H_F(u) = Ψ z` and `Λ u = 0`. The constants do not depend on `d` and `F`. -/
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_bb0f3727_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- `C s^N τ²` is much smaller than `√τ`. -/
theorem radius_small {C η c s t : ℝ} {N : ℕ} (hC : 0 < C) (ht : 0 < t) (hs : 0 ≤ s) (s1 : Real.sqrt t ≤ 1) (sm : Real.sqrt t * s ^ N ≤ min (η / 2) (c * (5 / 2)) / C) (hη : 0 < η) : C * s ^ N * t ^ 2 < η ∧ C * s ^ N * t ^ 2 ≤ c * (5 / 2 * Real.sqrt t) := by
  have h0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have t1 : t ≤ 1 := by nlinarith
  have p0 : 0 ≤ s ^ N := pow_nonneg hs N
  rw [le_div_iff₀ hC] at sm
  have a : C * s ^ N * t ^ 2 ≤ (Real.sqrt t * s ^ N * C) * Real.sqrt t := by
    calc C * s ^ N * t ^ 2 = C * s ^ N * t * t := by ring
      _ ≤ C * s ^ N * t * 1 := by gcongr
      _ = (Real.sqrt t * s ^ N * C) * Real.sqrt t := by linear_combination (-(C * s ^ N)) * sq
  have b := mul_le_mul_of_nonneg_right sm h0.le
  have b1 := mul_le_mul_of_nonneg_right (min_le_left (η / 2) (c * (5 / 2))) h0.le
  have b2 := mul_le_mul_of_nonneg_right (min_le_right (η / 2) (c * (5 / 2))) h0.le
  exact ⟨by nlinarith, by linarith⟩

/-- The cuts of one doubling are controlled, for all collar charts with the constant `CZ`. -/
def doublingCutsControlled {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : DoublingData γ b r d) (F : IndependentDoublingForces γ b) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) (CZ m e₀ R₀ : ℝ) : Prop :=
  ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2),
  let τ := referenceWaist γ b d
  let q := normalizedData (branchRadius γ b) hd F τ
  (∀ e, neckDNThreshold ≤ q.len (.inl e)) → (∀ e, neckDNThreshold ≤ q.len (.inr e)) → ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
    (∀ s j, IsFullCollarChart X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign s) CZ (ZF s j)) →
    (∀ s j, IsHalfCollarChart X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign s) CZ (ZH s j)) →
    (∀ s, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A))
      (doublingOuter d τ X.A (sideSheet (endSign s))) (Sum.elim (ZF s) (ZH s))) →
    ∀ κ G, let T : Bool → ReferenceSheet := fun s => (matchedSheets hd hd1 F X.z s).toSheet (κ s) (G s)
      (∀ s j, sheetHole q.R (T s).tF j < κ s j) → (∀ s j, κ s j ≤ 1) →
      CutsControlled (T := T) (matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ G) (fun e => q.len (.inl e)) (fun e => q.len (.inr e)) q.R (doublingEquiv γ) (doublingEquiv b) m e₀ R₀

theorem doublingFullNeck_periodic {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : fullGraphs A τ d) (χ ψ : ℝ → ℝ) (S : ℝ) (i : U) (B gap : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : doublingFullNeck hc hc1 h χ ψ S i B gap (x + (0, 2 * Real.pi)) = doublingFullNeck hc hc1 h χ ψ S i B gap x := by
  unfold doublingFullNeck
  exact neckPiece_periodic _ _ _ _ _ _ _ _ _ x

theorem doubling_cutsControlled (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) (CZ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ e₀ R₀ : ℝ, 0 < e₀ → 0 < R₀ → ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X → doublingCutsControlled X F χ ψ CZ m e₀ R₀ := by
  obtain ⟨m, hm, cuts⟩ := doubling_cuts γ b χ hψ h0 h1 hM hα hα1 hP CZ
  refine ⟨m, hm, fun e₀ R₀ he hR => ?_⟩
  refine (cuts e₀ R₀ he hR).mono fun d cuts F hF X hX hd hd1 lF lH ZF ZH z1 z2 z3 κ G k1 k2 => ?_
  have c := cuts hd hd1 F hF X hX lF lH ZF ZH z1 z2 z3 κ G k1 k2
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · intro e x
    exact doublingFullNeck_periodic X.hu X.hu1 X.h χ.χ ψ ((normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len (.inl e)) (residue γ e) (X.B (residue γ e)) (X.gap (residue γ e)) x
  · obtain ⟨a1, a2, a3⟩ := c.1 p.1 p.2
    refine ⟨a1, ⟨ZF p.2 p.1, _, X.hu, X.hu1, ?_, ?_⟩, ?_⟩
    · rfl
    · exact a2
    · exact a3
  · obtain ⟨a2, a3⟩ := c.2 p.1 p.2
    exact ⟨⟨ZH p.2 p.1, X.A.boundaryAngle (residue b p.1), halfFrame _ (X.A.boundaryAngle (residue b p.1)), rfl, a2.wide he.le⟩, a3⟩


end SteklovLean.Realization.Assembly
