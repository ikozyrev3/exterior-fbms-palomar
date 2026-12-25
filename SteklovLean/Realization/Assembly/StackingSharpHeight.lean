module

public import SteklovLean.Realization.Analytic.StackingLinks
public import SteklovLean.Realization.Assembly.GlobalHeightOn
public import SteklovLean.Realization.Assembly.SheetConvergence
public import SteklovLean.Realization.Assembly.SheetLocalBound
public import SteklovLean.Realization.Flux.BridgeJump

@[expose] public section

/-! # The second derivatives of the heights on the sheets of a stacking

`stacking_sheetHeights`: the height `w` of an element `x` of `X_M` on a stacking has on the sheet `k`, at the distance `r > 128 √τ` from the marks, a `C^{2,α}` norm at most `C r⁻³ b` for `‖x‖ < b`, with a numerical constant `C`. This is the condition `sheetHeights` of thm:stacking, with a function `K(r)` that does not depend on `τ`. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Interface Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_1436992f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The distance used on the wall is at most twice the coordinate distance. -/
theorem wall_le_holeDist (c : ℝ) (q : Pl) : q.1 - T₀ + angleChord ((-c + q.2 : ℝ) : Real.Angle) ≤ 2 * holeDist T₀ c q := by
  have h1 := (le_abs_self _).trans (abs_height_le_holeDist T₀ c q)
  have h2 := angleChord_coe_le_abs (wrap (q.2 - c))
  rw [coe_wrap] at h2
  have h3 := abs_wrap_le_holeDist T₀ c q
  rw [show -c + q.2 = q.2 - c by ring]
  linarith

/-- A height is of class `C²` in every parametrization of the surface. -/
theorem heightOn_chartedAt {M : Set E3} {R w : E3 → ℝ} {μ : ℝ} (h : SteklovLean.Realization.Flux.heightOn M R μ w) {X : Pl → E3} {D : Set Pl} {x : Pl} (c : chartedAt M X D x) : ContDiffWithinAt ℝ 2 (w ∘ X) D x := by
  obtain ⟨Ψ, s, e, sc⟩ := c
  exact (h.smooth Ψ D x sc s).congr_of_eventuallyEq (e.fun_comp w) (congrArg w (e.self_of_nhdsWithin sc.mem))

/-- The constant of `stacking_sheetHeights`. -/
def sharpFactor (r : ℝ) : ℝ := 108800 / (r / 4) ^ 3

theorem stacking_sheetHeights {n : ℕ → ℕ} {m : ℕ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (y : StackingNormalizedHeightInput n m) {q τ : ℝ} (ht : 0 < τ) (ht1 : τ < 1) (χ ψ : ℝ → ℝ)
    (V : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Pl → ℝ) (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient) (κ G)
    {C₁ K : ℝ} (hR : 0 < stackingRadius |Real.log τ|) {hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)} {hH : ∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)}
    (zp : ∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
      (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) (stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|) ((Steklov.Realization.Analytic.endSheet x).val + 1)) (Z x))
    (small : 4 * stackingRadius |Real.log τ| * K ≤ 1) :
    let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ hδ1 v y τ i).toSheet (κ i) (G i)
    (∀ i, SheetHeightRadii (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF) (κ i) K) →
      let c : SurfaceCharts Empty (StackBridge n m) (Fin (m + 2)) T := stackingCharts hα hα1 hδ hδ1 v y q τ χ ψ V gap O Z κ G
      ∀ {M : Set E3} {μ₀ : ℝ} {εF εH} {σ : Fin (m + 2) → ℝ} {x : BrokenHeights hF hH T hR α δ} {w R : E3 → ℝ} {μ b : ℝ}, IsHeightOf c M μ₀ εF εH σ x w → SteklovLean.Realization.Flux.heightOn M R μ w → ‖x‖ < b → ∀ i : Fin (m + 2), |σ i| = 1 →
        let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) (stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|) (i.val + 1)
        (∀ r, 128 * Real.sqrt τ < r → ∀ p ∈ wallRegion (markAngle (ell := m + 2) (k := i.val + 1) (stackingPhysicalAngle n m v y)) r, chartedAt M (sheetMap u) (upperHalf T₀) p) →
        sheetHeights α (markAngle (ell := m + 2) (k := i.val + 1) (stackingPhysicalAngle n m v y)) (sheetMap u) w sharpFactor (Real.sqrt τ) b := by
  intro T rad c M μ₀ εF εH σ x w R μ b hw hW hx i σ1 u ch r h1 h2
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have r0 : 0 < r := lt_trans (by positivity) h1
  have b0 : 0 ≤ b := (norm_nonneg x).trans hx.le
  let a := stackingPhysicalAngle n m v y
  let H : SheetHeightData := SheetHeightData.mk (T i) (stackingRadius |Real.log τ|) hR α δ
  have nx : ‖x.2 i‖ < b := ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans_lt hx
  have hP : SheetPieces (filledDoublingA (T i).d) (filledDoublingT (T i).d + 12) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF) (T i).κ :=
    ReferenceSheet.sheetPieces hR small (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (rad i)
  have hu : IsSheetHeight α δ (filledDoublingA (T i).d) (filledDoublingT (T i).d + 12) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF) (T i).κ (H.toFun (x.2 i)) b :=
    ⟨fun p hp => ((H.isHeight (x.2 i)).regular p ⟨hp.1.le, hp.2⟩).interior hp.1, (H.isHeight (x.2 i)).periodic, H.bound_of_lt nx⟩
  have eA : filledDoublingA (T i).d = T₀ := filledDoublingA_stacking
  have hole (j : Fin (T i).γ ⊕ Fin (T i).β) : sheetHole (stackingRadius |Real.log τ|) (T i).tF j ≤ r / 4 := by
    have := SheetMarks.hole_le (stackingSheetBase τ α δ) ⟨(T i).tF, (T i).θF, (T i).θH, (T i).κ, G i⟩ j
    change sheetHole (stackingRadius |Real.log τ|) (T i).tF j ≤ 2 * stackingRadius |Real.log τ| at this
    refine this.trans ?_
    rw [hRe]
    linarith
  have hS : 0 ≤ filledDoublingT (T i).d + 12 := (filledDoublingA_nonneg (T i).le_half).trans hP.left.le
  let Zi : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient := fun k => Z (holeEnd n m i ((holeMark n m i).symm k))
  have en (k : Fin (stackHoles n m i)) : endSheet (holeEnd n m i k) = i := endSheet_stackEnds_symm (n := n) (m := m) ⟨i, k⟩
  have pc (k) : CollarPiece (1 / 20) C₁ τ (markAngle (ell := m + 2) (k := i.val + 1) a k) u (Zi k) := by
    obtain ⟨k, rfl⟩ := (holeMark n m i).surjective k
    have p := zp (holeEnd n m i k)
    rw [en k] at p
    simp only [Zi, Equiv.symm_apply_apply]
    exact p
  have eq (p : Pl) (hp : p ∈ farSheet (filledDoublingA (T i).d) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (r / 4)) : (w ∘ sheetMap u) p = σ i * H.toFun (x.2 i) p := by
    rw [← hw.sheet i p ⟨hp.1.le, fun j => (hole j).trans (hp.2 j).le⟩]
    refine congrArg w (Eq.symm (stackChart_away (Z := Zi) pc (eA ▸ hp.1.le) fun k => ?_))
    obtain ⟨k, rfl⟩ := (holeMark n m i).surjective k
    have f := hp.2 (.inr k)
    change r / 4 < holeDist (filledDoublingA (-(7 / 25))) (stackAngles v y.2.1 i k) p at f
    rw [filledDoublingA_stacking, stackAngles_holeMark] at f
    rw [norm_markCoord]
    linarith
  have main := (hu.sign σ1).heightJets hα hα1.le b0 hP hS hδ.le hδ1.le (r := r / 4) (by positivity) (by linarith) hole (f := w ∘ sheetMap u) eq
    (W := wallRegion (markAngle (ell := m + 2) (k := i.val + 1) a) r ∩ {p | p.1 ≤ T₀ + 1 / r}) (fun p hp => ⟨eA ▸ hp.1.1, fun j => ?_⟩) (fun p hp => by rw [eA]; exact heightOn_chartedAt hW (ch r h1 p hp.1)) r
  · rw [eA] at main
    have e : 108800 * b / (r / 4) ^ 3 = sharpFactor r * b := by unfold sharpFactor; ring
    rwa [e] at main
  · match j with
    | .inl j => exact Fin.elim0 (show Fin 0 from j)
    | .inr k =>
      change 2 * (r / 4) ≤ holeDist (filledDoublingA (-(7 / 25))) (stackAngles v y.2.1 i k) p
      rw [filledDoublingA_stacking, stackAngles_holeMark]
      have := (hp.1.2 (holeMark n m i k)).trans (wall_le_holeDist _ p)
      linarith


end SteklovLean.Realization.Assembly
