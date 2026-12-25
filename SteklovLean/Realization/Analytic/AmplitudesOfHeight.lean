module

public import SteklovLean.Realization.Analytic.DoublingCoreClosed
public import SteklovLean.Realization.Analytic.FrameOrientation

@[expose] public section

/-! **The amplitudes of a height.** If the height `w` on a doubling is read in the charts of a broken space by a solution `(u, z)` of the projected equation, its source is `Ψ z` on the cores of the bridges and zero on their tails, in the form `fullSource`, `halfSource` used in the pairing and in the balancing of the forces (`amplitudes_of_reading`). -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace Steklov.Realization.Analytic
open Steklov.Realization.Nonlinear Holder Neck Interface Jets
open SteklovLean.Realization.Flux SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local instance localInstance_52c5d317_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The unit normal of a chart which is a placed core near `y`. -/
theorem placed_normal {E f : Pl → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} (or : ∀ D D' : Pl →L[ℝ] E3, (∀ v, D' v = L (D v)) → unitCross D' = L (unitCross D)) {y : Pl} (e : E =ᶠ[𝓝 y] fun z => p + L (f z)) : unitCross (fderiv ℝ E y) = L (unitCross (fderiv ℝ f y)) := by
  refine or _ _ fun v => ?_
  rw [e.fderiv_eq, fderiv_const_add]
  exact congrArg (fun D : Pl →L[ℝ] E3 => D v) (L.toContinuousLinearEquiv.comp_fderiv (f := f) (x := y))

/-- The reading of the source of a full bridge from the source in a chart `E` which is the placed core. -/
theorem fullSource_of_chart {ν : E3 → E3} {q r : E3 → ℝ} {T : FullBridge} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} (or : ∀ D D' : Pl →L[ℝ] E3, (∀ v, D' v = L (D v)) → unitCross D' = L (unitCross D)) {S r₀ R' A : ℝ} {E : Pl → E3} (χ : ForceProfileCutoff) (hχ : T.χ = χ.χ)
    (hA : A = T.a) (a0 : 0 < T.a) (z : ℝ × ℝ) (hE : ∀ v : Pl, |v.1| < S → E v = p + L (T.core v)) (sc : ∀ y : Pl, |y.1| ≤ 1 → r (p + L (T.core y)) = T.a * Real.cosh y.1)
    (hs : ∀ y : Pl, |y.1| < S → ∀ s : ℝ, |s| = 1 → ν (E y) = s • unitCross (fderiv ℝ E y) → q (E y) = s * (r (E y) / (A * Real.cosh y.1)) ^ 2 * (z.1 * (forceSource χ.χ y.1 * Real.cos y.2) + z.2 * (forceSource χ.χ y.1 * Real.sin y.2)))
    (tl : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ SteklovLean.Realization.Flux.ring r₀ R', q (p + L (flatGraph (T.f d) x)) = 0) : fullSource ν q T p L S r₀ R' ![z.1, z.2] := by
  refine ⟨fun y hy k hk hn => ?_, tl⟩
  have yS : |y.1| < S := abs_lt.mpr hy.1
  have ev : E =ᶠ[𝓝 y] fun v => p + L (T.core v) := Filter.mem_of_superset ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds yS) fun v hv => hE v hv
  have k1 := hs y yS k hk (by rw [placed_normal or ev, hE y yS]; exact hn)
  rw [hE y yS] at k1
  rw [k1, Fin.sum_univ_two, hχ]
  by_cases o : |y.1| ≤ 1
  · rw [sc y o, hA, div_self (mul_pos a0 (Real.cosh_pos _)).ne']
    simp [mode]
  · rw [forceSource_outside χ (not_le.mp o).le]
    ring

/-- The same for a half bridge. -/
theorem halfSource_of_chart {ν : E3 → E3} {q r : E3 → ℝ} {T : StackHalfBridge} {ρ : ℝ} {L : E3 ≃ₗᵢ[ℝ] E3} (or : ∀ D D' : Pl →L[ℝ] E3, (∀ v, D' v = L (D v)) → unitCross D' = L (unitCross D)) {S r₀ R' A : ℝ} {E : Pl → E3} (χ : ForceProfileCutoff) (hχ : T.χ = χ.χ)
    (hA : A = T.a) (a0 : 0 < T.a) (z : ℝ) (hE : ∀ v : Pl, |v.1| < S → E v = 0 + L (coreChart T v)) (sc : ∀ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 → r (0 + L (coreChart T y)) = T.a * Real.cosh y.1)
    (hs : ∀ y : Pl, |y.1| < S → |y.2| < Real.pi / 2 → ∀ s : ℝ, |s| = 1 → ν (E y) = s • unitCross (fderiv ℝ E y) → q (E y) = s * (r (E y) / (A * Real.cosh y.1)) ^ 2 * (z * (2 * forceSource χ.χ y.1 * Real.sin y.2)))
    (tl : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ SteklovLean.Realization.Flux.ring r₀ R', q (0 + L (collarGraph T ρ d x)) = 0) : SteklovLean.Realization.Flux.halfSource ν q T ρ L S r₀ R' z := by
  refine ⟨fun y hy k hk hn => ?_, tl⟩
  have yS : |y.1| < S := abs_lt.mpr hy.1
  have yP : |y.2| < Real.pi / 2 := abs_lt.mpr hy.2
  have ev : E =ᶠ[𝓝 y] fun v => 0 + L (coreChart T v) := Filter.mem_of_superset ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds yS) fun v hv => hE v hv
  have k1 := hs y yS yP k hk (by rw [placed_normal or ev, hE y yS]; exact hn)
  rw [hE y yS] at k1
  rw [k1, hχ]
  by_cases o : |y.1| ≤ 1
  · rw [sc y yP.le o, hA, div_self (mul_pos a0 (Real.cosh_pos _)).ne']
    ring
  · rw [forceSource_outside χ (not_le.mp o).le]
    ring

/-- The radii of the tails in the pairing are outside the cores. -/
theorem tail_radius {A ε : ℝ} (hA : 0 < A) (e : 0 < ε ∧ ε ≤ 1 / 16) : A * (Real.cosh 1 + 1) ≤ 2 * (A / ε) := by
  have c1 : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have := Real.exp_one_lt_d9
    have := Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  have k : A * 16 ≤ A / ε := by
    rw [le_div_iff₀ e.1]
    nlinarith [e.2]
  nlinarith

variable {γ b : ℕ} [NeZero γ] [NeZero b] {rr d : ℝ} {X : SteklovLean.Realization.Assembly.DoublingData γ b rr d} {a : ℝ}
  {I : Type} [Fintype I] {SF : Fin γ → ℝ} {SH : Fin b → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {ν : E3 → E3} {β : Phase × ℝ → Phase} {w : E3 → ℝ}
  {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {G : SurfaceCharts (Fin γ) (Fin b) I T} {x : BrokenHeights hF hH T hR α δ}

/-- **The source of a height read by a solution of the projected equation** on the bridges of a doubling. -/
theorem amplitudes_of_reading (h : G.ReadsGraph (X.surface χ.χ a) ν β w x) (hν : unitNormalOn (X.surface χ.χ a) ν) (ext : ∀ Y ∈ X.surface χ.χ a, 1 ≤ ‖Y‖)
    (hG : ∀ E D y, surfaceChart (X.surface χ.χ a) E D y → y ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) y) {q : E3 → ℝ}
    (hq : ∀ Y E y s, IsSignedChart (X.surface χ.χ a) ν Y E y s → q Y = graphTrace β ν w E y s * (Ω Y * X.R Y ^ 2)) (h0 : ∀ Y, (¬∃ E y s, IsSignedChart (X.surface χ.χ a) ν Y E y s) → q Y = 0)
    (pj : G.Projected β hF hH hR δ χ hα1 𝔯 x) (r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) (hr : ∀ Y ∈ X.surface χ.χ a, 0 < X.R Y)
    {S S' ε ε' : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 16) (hε' : 0 < ε' ∧ ε' ≤ 1 / 16)
    (nF : ∀ j, G.aF j = (fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ.χ).a ∧ ∀ v : Pl, |v.1| < S →
      G.pF j + G.qF j (G.YF j v) = centrePoint X.A (.inl (residue γ j)) + fullAxesAt X.A X.hu X.hu1 (residue γ j) ((fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ.χ).core v))
    (nH : ∀ j, G.aH j = ((X.D χ.χ a).chartBridge X.a (residue b j)).a ∧ ∀ v : Pl, |v.1| < S' →
      0 + G.qH j (G.YH j v) = 0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle (residue b j)) (coreChart ((X.D χ.χ a).chartBridge X.a (residue b j)) v))
    (lF : ∀ j, S ≤ SF j) (lH : ∀ j, S' ≤ SH j) (cc : G.closedCores = bridgeCores X χ.χ a) (cl : IsClosed (bridgeCores X χ.χ a))
    (cF : ∀ i, let T := fullModel X.h X.hu X.hu1 i (X.B i) (X.gap i) χ.χ
      0 < T.a ∧ (∀ y : Pl, |y.1| ≤ 1 → X.R (centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (T.core y)) = T.a * Real.cosh y.1) ∧
        ∀ (s : ℝ) (x : Pl), |s| = 1 → T.a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * Real.sqrt (referenceWaist γ b d) → centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (flatGraph (T.f s) x) ∉ bridgeCores X χ.χ a)
    (cH : ∀ j, let T := (X.D χ.χ a).chartBridge X.a j
      0 < T.a ∧ (∀ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 → X.R (0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (coreChart T y)) = T.a * Real.cosh y.1) ∧
        ∀ (s : ℝ) (x : Pl), |s| = 1 → 0 ≤ x.1 → T.a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * Real.sqrt (referenceWaist γ b d) →
          0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (collarGraph T (Real.sqrt (referenceWaist γ b d)) s x) ∉ bridgeCores X χ.χ a) :
    (∀ j, let T := fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ.χ
      fullSource ν q T (centrePoint X.A (.inl (residue γ j))) (fullAxesAt X.A X.hu X.hu1 (residue γ j)) S (2 * (T.a / ε)) (4 * Real.sqrt (referenceWaist γ b d)) ![(x.1.2.1 j).1, (x.1.2.1 j).2]) ∧
    ∀ j, let T := (X.D χ.χ a).chartBridge X.a (residue b j)
      SteklovLean.Realization.Flux.halfSource ν q T (Real.sqrt (referenceWaist γ b d)) (halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle (residue b j))) S' (2 * (T.a / ε')) (4 * Real.sqrt (referenceWaist γ b d)) (x.1.2.2.2 j) := by
  have aF (j) : 0 < G.aF j := (nF j).1 ▸ (cF (residue γ j)).1
  have aH (j) : 0 < G.aH j := (nH j).1 ▸ (cH (residue b j)).1
  have off (Y : E3) (hY : Y ∉ bridgeCores X χ.χ a) : q Y = 0 := by
    by_cases m : Y ∈ X.surface χ.χ a
    · exact h.source_off_cores hν ext hG hq pj aF aH r0 hr h0 (cc ▸ cl) m (cc ▸ hY)
    · refine h0 Y fun ⟨E, y, s, ⟨D, c, _⟩, e, _⟩ => m ?_
      rw [← e]; exact chart_point c
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨a0, sc, tl⟩ := cF (residue γ j)
    refine fullSource_of_chart (unitCross_fullFrame X.hu X.hu1 _ _) χ rfl (nF j).1 a0 (x.1.2.1 j) (nF j).2 sc (fun y yS s hs hn => h.source_full hν ext hG hq pj aF j (p := y) (yS.trans_le (lF j)) hs hn) fun s hs z hz => ?_
    exact off _ (tl s z (by rcases hs with rfl | rfl <;> simp) ((tail_radius a0 hε).trans_lt hz.1) hz.2.le)
  · obtain ⟨a0, sc, tl⟩ := cH (residue b j)
    refine halfSource_of_chart (unitCross_halfFrame _ _) χ rfl (nH j).1 a0 (x.1.2.2.2 j) (nH j).2 sc (fun y yS yP s hs hn => h.source_half hν ext hG hq pj aH j (p := y) (yS.trans_le (lH j)) yP hs hn) fun s hs z hz => ?_
    exact off _ (tl s z (by rcases hs with rfl | rfl <;> simp) hz.1 ((tail_radius a0 hε').trans_lt hz.2.1) hz.2.2.le)


end Steklov.Realization.Analytic
