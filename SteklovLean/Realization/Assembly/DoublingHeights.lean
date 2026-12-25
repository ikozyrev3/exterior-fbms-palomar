module

public import SteklovLean.Realization.Assembly.DoublingNeckUpper
public import SteklovLean.Realization.Assembly.DoublingPieces
public import SteklovLean.Realization.Assembly.DoublingSheetUpper
public import SteklovLean.Realization.Assembly.PieceSigns
public import SteklovLean.Realization.Assembly.RadiiFromCuts
public import SteklovLean.Realization.Assembly.ScaleOnSurface

@[expose] public section

/-! **The elements of `X_M` are heights on the doublings.** `doubling_heights`: every element `x` of the space `X_M` of a doubling with `γ, b ≥ 1` is one function `w` on `M`, of class `C²` up to the boundary, with the Neumann condition, and
`|w| ≤ C ‖x‖`, `|∇w| ≤ C ‖x‖ / R`, where `R` is the scale of the doubling and `C` does not depend on `d`, on the force and on `x`. -/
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
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_6e71a679_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- Every element of `X_M` of the doubling `X` is a height on the surface with the constants `m`, `C`. The radii `κ` satisfy the bounds of thm:actualinverse with the power `k`. -/
def doublingHeightElements {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : DoublingData γ b r d) (F : IndependentDoublingForces γ b) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) (α : ℝ≥0) (δ CZ m C : ℝ) (k : ℕ) : Prop :=
  ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2),
  let τ := referenceWaist γ b d
  let q := normalizedData (branchRadius γ b) hd F τ
  ∀ (hR : 0 < q.R) (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e)) (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
    (∀ s j, IsFullCollarChart X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign s) CZ (ZF s j)) →
    (∀ s j, IsHalfCollarChart X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign s) CZ (ZH s j)) →
    (∀ s, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A))
      (doublingOuter d τ X.A (sideSheet (endSign s))) (Sum.elim (ZF s) (ZH s))) →
    ∀ κ G, let T : Bool → ReferenceSheet := fun s => (matchedSheets hd hd1 F X.z s).toSheet (κ s) (G s)
      (∀ s, SheetHeightRadii (sheetTau (T s).tF) (mixAngle (T s).θF (T s).θH) (sheetHole q.R (T s).tF) (κ s) (k * (1 + |Real.log q.R|) ^ k)) →
      let c : SurfaceCharts (Fin γ) (Fin b) Bool T := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ G
      ∀ x ∈ c.globalHeights (T := T) (α := α) hF hH hR δ (doublingEquiv γ) (doublingEquiv b),
        ∃ w : ExteriorAmbient → ℝ, IsHeightOf c (X.surface χ.χ α) m (fun _ => 1) (fun _ => 1) endSign x w ∧ ∀ B : ℝ, ‖x‖ < B → SteklovLean.Realization.Flux.heightOn (X.surface χ.χ α) X.R (C * B) w

/-- **The elements of `X_M` are heights on the doublings.** -/
theorem doubling_heights (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (CZ : ℝ) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ k : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X → doublingHeightElements X F χ ψ α δ CZ m C k := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨e₀, R₀, he₀, hR₀, heights⟩ := exists_global_height
  obtain ⟨m₁, hm₁, cuts⟩ := doubling_cutsControlled γ b χ hψ h0 h1 hM hα hα1 hP CZ
  have hP' := hP
  obtain ⟨hr, hKf, hKh, hδ', -⟩ := hP'
  obtain ⟨m, hm, charts⟩ := matched_edgeCharts γ b χ hψ h0 h1 hM hα hα1 (CZ := CZ) hKf hKh hr
  obtain ⟨Λ, hΛ, sheets⟩ := doubling_sheet_upper γ b χ (ψ := ψ) hα hα1 hP CZ
  let K := Real.exp 1 * (10 * 1 + Λ)
  have hK : 0 < K := by positivity
  refine ⟨m, max 2 (4 * K / m), hm, by positivity, fun k => ?_⟩
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, 4 * (5 / 2 * Real.sqrt t) * (k * (1 + |Real.log (5 / 2 * Real.sqrt t)|) ^ k) ≤ 1 := by
    have t0 : Tendsto (fun t : ℝ => 5 / 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)⟩
      have c : Continuous fun t : ℝ => 5 / 2 * Real.sqrt t := by fun_prop
      have := c.tendsto 0
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact t0.eventually (radius_log_small k k)
  filter_upwards [cuts e₀ R₀ he₀ hR₀, charts, sheets, doubling_piecesOn γ b χ hψ h0 h1 hM hα hα1 hP CZ, doubling_half_upper γ b χ hψ h0 h1 hM hα hα1 hP, doubling_full_upper γ b χ hψ h0 h1 hM hα hα1 hP, waist_eventually gp small, (matched_doublingFamily γ b).waist]
    with d cuts charts sheets pieces half full small neg F hF X hX hd hd1 τ q hR lF lH ZF ZH yF yH cp κ G T rad c x hx
  have cut := (cuts F hF X hX hd hd1 lF lH ZF ZH yF yH cp κ G (fun s => (rad s).above) (fun s => (rad s).le_one)).placed
  have pc := pieces F hF X hX hd hd1 lF lH ZF ZH yF yH cp κ G (fun s => (rad s).above) (fun s => (rad s).le_one)
  have sh := sheets hd hd1 F hF X hX ZF ZH yF yH cp κ G
  have nF := full hd hd1 F hF X hX lF ZF ZH κ G
  have nH := half hd hd1 F hF X hX lH ZF ZH κ G
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD, hg, hq, hatt, sF, sH, hRs, apart⟩, -, top⟩ := hX
  have fam : matchedFamily γ b d X.A (doublingVarsigma (input γ b (branchRadius γ b) d 0)) := ⟨⟨F, X.z, hF, hz, rfl⟩, rfl⟩
  have sm : 4 * q.R * (k * (1 + |Real.log q.R|) ^ k) ≤ 1 := small _ (neg _ _ fam)
  have ext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.2.2.2.1.2.2.1 hY
  have edge : c.AreEdgeCharts (fun e => q.len (.inl e)) (fun e => q.len (.inr e)) q.R m (X.surface χ.χ α) := charts hd hd1 X.hu X.hu1 F hF X.z hz lF lH X.h X.a X.B X.gap X.V X.v ho dataF dataH hD hg hq hatt ext ZF ZH yF yH cp κ G
  have rd (s : Bool) := cut.radii hR s (rad s) sm
  have cs : ContinuousOn X.R (X.surface χ.χ α) := fun Y hY => by
    obtain ⟨g, sg, eg⟩ := (hRs.1 Y hY).1
    exact sg.continuousAt.continuousWithinAt.congr_of_eventuallyEq eg (eg.self_of_nhdsWithin hY)
  have input : ScaleInput c (fun e => q.len (.inl e)) (fun e => q.len (.inr e)) q.R 1 10 Λ (X.surface χ.χ α) X.R :=
    { pos := fun Y hY => (hRs.1 Y hY).2
      cont := cs
      cutF := fun e => by rw [one_mul]; exact (nF e).1.le
      cutH := fun e => by rw [one_mul]; exact (nH e).1.le
      neckF := fun e => (pc.closed_necks cs).1 e (nF e).2
      neckH := fun e => (pc.closed_necks cs).2 e (nH e).2
      lip := fun s => (sh s).1
      away := fun s p hp far => ((sh s).2 p hp fun j => ((rd s).2 j).trans (far j).le).trans (mul_le_mul_of_nonneg_right (by norm_num) (sheetScale_pos (T s) _).le) }
  have up := input.upper pc (fun s => (rd s).1) le_rfl (by norm_num) hΛ
  have aF (e : Fin γ) : 0 < c.aF e := by
    have a := (nF e).1
    exact (pos_iff_pos_of_mul_pos (a ▸ (show 0 < 5 / 2 * Real.sqrt τ from hR))).mpr (Real.cosh_pos _)
  have aH (e : Fin b) : 0 < c.aH e := by
    have a := (nH e).1
    exact (pos_iff_pos_of_mul_pos (a ▸ (show 0 < 5 / 2 * Real.sqrt τ from hR))).mpr (Real.cosh_pos _)
  obtain ⟨w, hw⟩ := heights (Fin γ) (Fin b) Bool _ _ lF lH T q.R hR α δ (doublingEquiv γ) (doublingEquiv b) c (X.surface χ.χ α) m hm hα hδ hδ1 pc top.2.1.isConnected.isPreconnected cut edge (fun s => (rd s).1) (fun _ => 1) (fun _ => 1) endSign
    (fun s => by cases s <;> simp [endSign]) (fun p => doubling_signs γ p) (fun p => doubling_signs b p) x hx
  refine ⟨w, hw, fun B hB => ?_⟩
  have B0 : 0 < B := (norm_nonneg x).trans_lt hB
  refine hw.height hB (mul_le_mul_of_nonneg_right (le_max_left _ _) B0.le) (up.compared hR hm B0.le aF aH ?_)
  calc 4 * B * K / m = 4 * K / m * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) B0.le


end SteklovLean.Realization.Assembly
