module

public import SteklovLean.Realization.Assembly.PieceSigns
public import SteklovLean.Realization.Assembly.RadiiFromCuts
public import SteklovLean.Realization.Assembly.ScaleOnSurface
public import SteklovLean.Realization.Assembly.StackingNeckUpper
public import SteklovLean.Realization.Assembly.StackingPieces
public import SteklovLean.Realization.Assembly.StackingSheetUpper

@[expose] public section

/-! **The elements of `X_M` are heights on the stackings.** `stacking_heights`: every element `x` of the space `X_M` of a stacking is one function `w` on `M`, of class `C²` up to the boundary, with the Neumann condition, and
`|w| ≤ C ‖x‖`, `|∇w| ≤ C ‖x‖ / R`, where `R` is the scale of the stacking and `C` does not depend on `τ`, on the forces and on `x`. -/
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
local instance localInstance_2b57226a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


local notation "Plane" => ℝ × ℝ

/-- Every element of `X_M` of the stacking is a height on the surface with the constants `m`, `C`. The radii `κ` satisfy the bounds of thm:actualinverse with the power `k`. -/
def stackingHeightElements (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (V : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) (R : ExteriorAmbient → ℝ)
    (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (CZ C₁ μ C : ℝ) (k : ℕ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
  ∀ (hR : 0 < stackingRadius |Real.log τ|) (hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)) (hH : ∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient),
    IsStackingChartFamily v y q τ CZ V gap O Z →
    (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
      (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
    ∀ κ G, let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ hδ1 v y τ i).toSheet (κ i) (G i)
      (∀ i, SheetHeightRadii (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF) (κ i) (k * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ k)) →
      let c : SurfaceCharts Empty (StackBridge n m) (Fin (m + 2)) T := stackingCharts hα hα1 hδ hδ1 v y q τ χ.χ ψ V gap O Z κ G
      ∀ x ∈ c.globalHeights (T := T) (α := α) hF hH hR δ (noFullEnds _) (stackEnds n m),
        ∃ w : ExteriorAmbient → ℝ, IsHeightOf c (caseSurface gamma B m v χ.χ W q τ y V O) μ (fun e => e.elim) (fun e => -(-1 : ℝ) ^ e.1.val) stackSign x w ∧
          ∀ D : ℝ, ‖x‖ < D → SteklovLean.Realization.Flux.heightOn (caseSurface gamma B m v χ.χ W q τ y V O) R (C * D) w

/-- **The elements of `X_M` are heights on the stackings.** -/
theorem stacking_heights (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {W : Plane → Plane} {δ₀ : ℝ} (hW : marksInverse W δ₀) {q Ch d A A₁ r₀ δ K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    (hA : 0 < A) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) (CZ C₁ : ℝ) (hCZ : 0 ≤ CZ) (hC₁ : 0 ≤ C₁) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧ ∀ (k : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle), ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y V O sc R, y.1 = 1 / |Real.log τ| → SteklovLean.Realization.Flux.stackCase gamma B m v χ.χ W q Ch d A A₁ r₀ α δ K τ y V O sc R → caseScaleEnds gamma B m v q δ K τ y R →
      stackingHeightElements gamma B m v W q τ y V O R χ ψ hα hα1 hδ' hδ1' CZ C₁ μ C k := by
  obtain ⟨e₀, R₀, he₀, hR₀, heights⟩ := exists_global_height
  obtain ⟨m₁, hm₁, cuts⟩ := stacking_cutsControlled gamma B m χ hψ h0 h1 hM hα hα1 hW (q := q) (Ch := Ch) (d := d) (A := A) (A₁ := A₁) (r₀ := r₀) (δ := δ) (K := K) hq hq1 hCh hd hA hr₀ hδ' hδ1' CZ C₁ hCZ hC₁
  obtain ⟨μ, hμ, charts⟩ := stacking_edgeCharts (stackingPhaseCountExcess gamma B) m χ hψ h0 h1 hM hα hα1 hδ' hδ1' hq hq1 hCh hd (A := A) (A₁ := A₁) (CZ := CZ) (C₁ := C₁) hA hr₀ hW
  obtain ⟨Λ, hΛ, sheets⟩ := stacking_sheet_upper gamma B m χ hψ h0 h1 hM hα hα1 hW (q := q) (Ch := Ch) (d := d) (A := A) (A₁ := A₁) (r₀ := r₀) (δ := δ) (K := K) hq hq1 hCh hd hA hr₀ hδ hδ1 hδ' hδ1' CZ C₁
  let L := Real.exp 1 * (10 * 1 + Λ)
  have hL : 0 < L := by positivity
  refine ⟨μ, max 2 (4 * L / μ), hμ, by positivity, fun k v => ?_⟩
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, 4 * (5 / 2 * Real.sqrt t) * (k * (1 + |Real.log (5 / 2 * Real.sqrt t)|) ^ k) ≤ 1 := by
    have t0 : Tendsto (fun t : ℝ => 5 / 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)⟩
      have c : Continuous fun t : ℝ => 5 / 2 * Real.sqrt t := by fun_prop
      have := c.tendsto 0
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact t0.eventually (radius_log_small k k)
  filter_upwards [cuts e₀ R₀ he₀ hR₀, charts, sheets, stacking_piecesOn gamma B m χ hψ h0 h1 hM hα hα1 hW (q := q) (Ch := Ch) (d := d) (A := A) (A₁ := A₁) (r₀ := r₀) (δ := δ) (K := K) hq hq1 hCh hd hA hr₀ hδ' hδ1' CZ C₁ hCZ hC₁ v,
    stacking_half_upper gamma B m χ hψ h0 h1 hM hα hα1 hW (q := q) (Ch := Ch) (d := d) (A := A) (A₁ := A₁) (r₀ := r₀) (δ := δ) (K := K) hq hq1 hCh hd hr₀ hδ' hδ1', small, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ cuts charts sheets pieces half small (ht : 0 < τ) (ht1 : τ < 1) y V O sc R hy1 hcase hends
  unfold stackingHeightElements
  intro n h gap hR hF hH Z zc zp κ G T rad c x hx
  have ext : ∀ Y ∈ caseSurface gamma B m v χ.χ W q τ y V O, 1 ≤ ‖Y‖ := fun Y hY => hcase.2.2.2.1.2.2.2.1 hY
  have conn : IsPathConnected (caseSurface gamma B m v χ.χ W q τ y V O) := hcase.2.2.2.1.2.1
  have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have cut := (cuts v y V O sc R hy1 hcase hH ext Z zc zp κ G (fun i => (rad i).above)).placed
  have pc := pieces y V O sc R hy1 hcase hH Z zc zp κ G (fun i => (rad i).above)
  have sh := sheets v y V O sc R hy1 hcase hends hH ext Z zc zp κ G
  have nH := half v y V O sc R hy1 hcase hH ext Z κ G
  obtain ⟨⟨hY, sep, data⟩, VV, TT, -, -, hRs⟩ := hcase
  have edge := charts v y hy1 hY sep data hH V O VV TT ext Z zc zp κ G
  have sm : 4 * stackingRadius |Real.log τ| * (k * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ k) ≤ 1 := by rw [hRe]; exact small
  have rd (i : Fin (m + 2)) := cut.radii hR i (rad i) sm
  have cs : ContinuousOn R (caseSurface gamma B m v χ.χ W q τ y V O) := fun Y hY => by
    obtain ⟨g, sg, eg⟩ := (hRs.1 Y hY).1
    exact sg.continuousAt.continuousWithinAt.congr_of_eventuallyEq eg (eg.self_of_nhdsWithin hY)
  have input : ScaleInput c (fun e => e.elim) (fun e => stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) (stackingRadius |Real.log τ|) 1 10 Λ (caseSurface gamma B m v χ.χ W q τ y V O) R :=
    { pos := fun Y hY => (hRs.1 Y hY).2
      cont := cs
      cutF := fun e => e.elim
      cutH := fun e => by rw [one_mul, hRe]; exact (nH e).1.le
      neckF := fun e => e.elim
      neckH := fun e => (pc.closed_necks cs).2 e (nH e).2
      lip := fun i => (sh i).1
      away := fun i p hp far => ((sh i).2 p hp fun j => ((rd i).2 j).trans (far j).le).trans (mul_le_mul_of_nonneg_right (by norm_num) (sheetScale_pos (T i) _).le) }
  have up := input.upper pc (fun i => (rd i).1) le_rfl (by norm_num) hΛ
  have aH (e : StackBridge n m) : 0 < c.aH e := by
    have a := (nH e).1
    exact (pos_iff_pos_of_mul_pos (a ▸ (show 0 < 5 / 2 * Real.sqrt τ from hRe ▸ hR))).mpr (Real.cosh_pos _)
  obtain ⟨w, hw⟩ := heights Empty (StackBridge n m) (Fin (m + 2)) _ _ hF hH T (stackingRadius |Real.log τ|) hR α δ' (noFullEnds _) (stackEnds n m) c (caseSurface gamma B m v χ.χ W q τ y V O) μ hμ hα hδ'.le hδ1'.le pc conn.isConnected.isPreconnected cut edge (fun i => (rd i).1)
    (fun e => e.elim) (fun e => -(-1 : ℝ) ^ e.1.val) stackSign (fun i => by simp [stackSign]) (fun p => p.1.elim) (fun p => stacking_signs p) x hx
  refine ⟨w, hw, fun D hD => ?_⟩
  have D0 : 0 < D := (norm_nonneg x).trans_lt hD
  refine hw.height hD (mul_le_mul_of_nonneg_right (le_max_left _ _) D0.le) (up.compared hR hμ D0.le (fun e => e.elim) aH ?_)
  calc 4 * D * L / μ = 4 * L / μ * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) D0.le


end SteklovLean.Realization.Assembly
