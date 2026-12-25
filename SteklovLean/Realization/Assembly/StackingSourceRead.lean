module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Analytic.AmplitudeSource
public import SteklovLean.Realization.Analytic.FrameOrientation
public import SteklovLean.Realization.Flux.CapSource

@[expose] public section

/-! # The source of a height on a stacking

If a height on a surface with half necks is read in the charts of a broken space by a solution `(u, z)` of the projected equation, its source is `Ψ z` on the cores of the half bridges and vanishes on their tails (`halfSources_of_reading`), in the form `halfSource` used in the pairing. The frames of the bridges of a stacking
preserve the orientation (`unitCross_stackFrame`), so the amplitude does not change its sign. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Interface Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_8aae3d6b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- A linear isometry preserves the orientation. -/
def Oriented (L : E3 ≃ₗᵢ[ℝ] E3) : Prop := ∀ D D' : Pl →L[ℝ] E3, (∀ v, D' v = L (D v)) → unitCross D' = L (unitCross D)

theorem recentering_oriented (b p : ℝ) : Oriented (articleHalfRecenteringQTransposeLinearIsometryEquiv b p).symm := by
  refine unitCross_of_axes _ ?_
  obtain ⟨i0, i1, i2⟩ := articleHalfRecenteringQTranspose_inverse_on_columns b p
  have f (Y X : E3) (h : articleHalfRecenteringQTranspose b p Y = X) : (articleHalfRecenteringQTransposeLinearIsometryEquiv b p).symm X = Y := by
    rw [LinearIsometryEquiv.symm_apply_eq]; exact h.symm
  rw [f _ _ i0, f _ _ i1, f _ _ i2]
  obtain ⟨x0, x1, x2, y0, y1, y2, z0, z1, z2⟩ := articleHalfRecenteringQColumn_coordinates b p
  have r0 : 0 < 1 + p ^ 2 := by positivity
  have r1 : Real.sqrt (1 + p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr r0).ne'
  have cs := articleHalfRecenteringCandidateCircleIdentity b
  ext i
  fin_cases i <;> simp [articleAmbientCross, crossProduct, x0, x1, x2, y0, y1, y2, z0, z1, z2] <;> field_simp <;> first | linear_combination cs | linear_combination p * cs | linear_combination -p * cs | ring

/-- **The frames of the bridges of a stacking preserve the orientation.** -/
theorem unitCross_stackFrame (θ : Real.Angle) (b p : ℝ) : Oriented (stackFrame θ b p) := by
  intro D D' hD
  have h1 := recentering_oriented b p D ((articleHalfRecenteringQTransposeLinearIsometryEquiv b p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp D) fun _ => rfl
  have h2 := unitCross_halfFrame (4 / 5) θ ((articleHalfRecenteringQTransposeLinearIsometryEquiv b p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp D) D' fun v => by
    rw [hD]
    change articleAnnulusAzimuthRotation θ _ = articleAnnulusAzimuthRotation (θ.toReal : Real.Angle) _
    rw [Real.Angle.coe_toReal]
    rfl
  rw [h2, h1]
  change articleAnnulusAzimuthRotation (θ.toReal : Real.Angle) _ = articleAnnulusAzimuthRotation θ _
  rw [Real.Angle.coe_toReal]
  rfl

/-- The source of a half bridge from the source in a chart `E` which is the placed core. -/
theorem halfSource_of_placed {ν : E3 → E3} {q r : E3 → ℝ} {T : StackHalfBridge} {ρ : ℝ} {L : E3 ≃ₗᵢ[ℝ] E3} (or : Oriented L) {S r₀ R' A : ℝ} {E : Pl → E3} (χ : ForceProfileCutoff) (hχ : T.χ = χ.χ)
    (hA : A = T.a) (a0 : 0 < T.a) (z : ℝ) (hE : ∀ v : Pl, |v.1| < S → E v = 0 + L (coreChart T v)) (sc : ∀ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 → r (0 + L (coreChart T y)) = T.a * Real.cosh y.1)
    (hs : ∀ y : Pl, |y.1| < S → |y.2| < Real.pi / 2 → ∀ s : ℝ, |s| = 1 → ν (E y) = s • unitCross (fderiv ℝ E y) → q (E y) = s * (r (E y) / (A * Real.cosh y.1)) ^ 2 * (z * (2 * forceSource χ.χ y.1 * Real.sin y.2)))
    (tl : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', q (0 + L (collarGraph T ρ d x)) = 0) : SteklovLean.Realization.Flux.halfSource ν q T ρ L S r₀ R' z := by
  refine ⟨fun y hy k hk hn => ?_, tl⟩
  have yS : |y.1| < S := abs_lt.mpr hy.1
  have yP : |y.2| < Real.pi / 2 := abs_lt.mpr hy.2
  have ev : E =ᶠ[𝓝 y] fun v => 0 + L (coreChart T v) := Filter.mem_of_superset ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds yS) fun v hv => hE v hv
  have nr : unitCross (fderiv ℝ E y) = L (unitCross (fderiv ℝ (coreChart T) y)) := by
    refine or _ _ fun v => ?_
    rw [ev.fderiv_eq, fderiv_const_add]
    exact congrArg (fun D : Pl →L[ℝ] E3 => D v) (L.toContinuousLinearEquiv.comp_fderiv (f := coreChart T) (x := y))
  have k1 := hs y yS yP k hk (by rw [nr, hE y yS]; exact hn)
  rw [hE y yS] at k1
  rw [k1, hχ]
  by_cases o : |y.1| ≤ 1
  · rw [sc y yP.le o, hA, div_self (mul_pos a0 (Real.cosh_pos _)).ne']
    ring
  · rw [forceSource_outside χ (not_le.mp o).le]
    ring

/-- The radii of the tails in the pairing are outside the cores. -/
theorem halfTail_radius {A ε : ℝ} (hA : 0 < A) (e : 0 < ε ∧ ε ≤ 1 / 16) : A * (Real.cosh 1 + 1) ≤ 2 * (A / ε) := by
  have c1 : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have := Real.exp_one_lt_d9
    have := Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  have k : A * 16 ≤ A / ε := by
    rw [le_div_iff₀ e.1]
    nlinarith [e.2]
  nlinarith

variable {EH I : Type} {SH : EH → ℝ} {hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {M : Set E3} {ν : E3 → E3} {β : Phase × ℝ → Phase} {w r : E3 → ℝ}
  {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {G : SurfaceCharts Empty EH I T} {x : BrokenHeights hF hH T hR α δ}

/-- The half bridge `T'`, placed by `L`, is the chart of the neck for `|σ| < S`; the scale function is `a cosh σ` on its core and its tails outside the core do not meet the set `cores`. -/
structure IsNeckCore (r : E3 → ℝ) (cores : Set E3) (χ : ℝ → ℝ) (ρ S : ℝ) (A : ℝ) (E : Pl → E3) (T' : StackHalfBridge) (L : E3 ≃ₗᵢ[ℝ] E3) : Prop where
  profile : T'.χ = χ
  waist : A = T'.a
  pos : 0 < T'.a
  oriented : Oriented L
  core : ∀ v : Pl, |v.1| < S → E v = 0 + L (coreChart T' v)
  scale : ∀ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 → r (0 + L (coreChart T' y)) = T'.a * Real.cosh y.1
  tail : ∀ (s : ℝ) (x : Pl), |s| = 1 → 0 ≤ x.1 → T'.a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * ρ → 0 + L (collarGraph T' ρ s x) ∉ cores

/-- **The source of a height read by a solution of the projected equation** on the half bridges of a surface without full necks. -/
theorem halfSources_of_reading (h : G.ReadsGraph M ν β w x) (hν : unitNormalOn M ν) (ext : ∀ Y ∈ M, 1 ≤ ‖Y‖)
    (hG : ∀ E D y, surfaceChart M E D y → y ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) y) {q : E3 → ℝ}
    (hq : ∀ Y E y s, IsSignedChart M ν Y E y s → q Y = graphTrace β ν w E y s * (Ω Y * r Y ^ 2)) (h0 : ∀ Y, (¬∃ E y s, IsSignedChart M ν Y E y s) → q Y = 0)
    (pj : G.Projected β hF hH hR δ χ hα1 𝔯 x) (r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) (hr : ∀ Y ∈ M, 0 < r Y)
    {S ε ρ : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 16) {T' : EH → StackHalfBridge} {L : EH → E3 ≃ₗᵢ[ℝ] E3} {cores : Set E3} (nH : ∀ e, IsNeckCore r cores χ.χ ρ S (G.aH e) (fun v => 0 + G.qH e (G.YH e v)) (T' e) (L e))
    (lH : ∀ e, S ≤ SH e) (cc : G.closedCores = cores) (cl : IsClosed cores) :
    (∀ Y, Y ∉ cores → q Y = 0) ∧ ∀ e, SteklovLean.Realization.Flux.halfSource ν q (T' e) ρ (L e) S (2 * ((T' e).a / ε)) (4 * ρ) (x.1.2.2.2 e) := by
  have aH (e) : 0 < G.aH e := (nH e).waist ▸ (nH e).pos
  have off (Y : E3) (hY : Y ∉ cores) : q Y = 0 := by
    by_cases m : Y ∈ M
    · exact h.source_off_cores hν ext hG hq pj (fun e => e.elim) aH r0 hr h0 (cc ▸ cl) m (cc ▸ hY)
    · refine h0 Y fun ⟨E, y, s, ⟨D, c, _⟩, e, _⟩ => m ?_
      rw [← e]; exact chart_point c
  refine ⟨off, fun e => ?_⟩
  have k := nH e
  refine halfSource_of_placed k.oriented χ k.profile k.waist k.pos (x.1.2.2.2 e) k.core k.scale (fun y yS yP s hs hn => h.source_half hν ext hG hq pj aH e (p := y) (yS.trans_le (lH e)) yP hs hn) fun s hs z hz => ?_
  exact off _ (k.tail s z (by rcases hs with rfl | rfl <;> simp) hz.1 ((halfTail_radius k.pos hε).trans_lt hz.2.1) hz.2.2.le)


end SteklovLean.Realization.Assembly
