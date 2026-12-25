module

public import SteklovLean.Realization.Analytic.ProjectedSource
public import SteklovLean.Realization.Analytic.SourceLimit

@[expose] public section

/-! **The source on the whole surface.** `SurfaceCharts.ReadsGraph`: in the inner parts of the charts of a broken space the auxiliary graph of a function `w` on the surface is the graph of the broken height `x`, and these parts are dense in the surface. If `x = (u, z)` solves the projected equation, the source of `w` is
`Ψ z` on the necks (`SurfaceCharts.ReadsGraph.source_full`, `source_half`) and vanishes at all points of the surface outside the closed cores `|σ| ≤ 1` (`source_off_cores`), the cuts and the free boundary included. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open Steklov.Realization.Nonlinear Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_af216eef_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- At the inner point `p` of the chart `E` of the surface the graph of `w` is the graph of `u` over the normal of the chart. -/
def ReadsGraphAt (M : Set ExteriorAmbient) (ν : ExteriorAmbient → ExteriorAmbient) (β : Phase × ℝ → Phase) (w : ExteriorAmbient → ℝ) (E : Pl → ExteriorAmbient) (u : Pl → ℝ) (p : Pl) : Prop :=
  (∃ D, surfaceChart M E D p ∧ p ∈ interior D) ∧ graphOver β ν w ∘ E =ᶠ[𝓝 p] auxiliaryChartGraph β E (chartNormal E) u

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ}

/-- **The graph of `w` is read by the broken height `x`** in the inner parts of all charts; the inner parts are dense in the surface. -/
structure SurfaceCharts.ReadsGraph (G : SurfaceCharts EF EH I T) (M : Set ExteriorAmbient) (ν : ExteriorAmbient → ExteriorAmbient) (β : Phase × ℝ → Phase) (w : ExteriorAmbient → ℝ) (x : BrokenHeights hF hH T hR α δ) : Prop where
  full : ∀ e (p : Pl), |p.1| < SF e → ReadsGraphAt M ν β w (fun q => G.pF e + G.qF e (G.YF e q)) (heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0) p
  half : ∀ e (p : Pl), |p.1| < SH e → |p.2| < Real.pi / 2 → ReadsGraphAt M ν β w (fun q => 0 + G.qH e (G.YH e q)) (heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0) p
  sheet : ∀ i (p : Pl), filledDoublingA (T i).d < p.1 → (T i).outside R p → ReadsGraphAt M ν β w (G.X i) ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)) p
  dense : ∀ X ∈ M, ∃ᶠ Y in 𝓝[M] X, (∃ e, ∃ p : Pl, |p.1| < SF e ∧ Y = G.pF e + G.qF e (G.YF e p)) ∨ (∃ e, ∃ p : Pl, |p.1| < SH e ∧ |p.2| < Real.pi / 2 ∧ Y = 0 + G.qH e (G.YH e p)) ∨ ∃ i, ∃ p : Pl, filledDoublingA (T i).d < p.1 ∧ (T i).outside R p ∧ Y = G.X i p

/-- The closed cores `|σ| ≤ 1` of the necks. -/
def SurfaceCharts.closedCores (G : SurfaceCharts EF EH I T) : Set ExteriorAmbient :=
  {Y | (∃ e, ∃ p : Pl, |p.1| ≤ 1 ∧ Y = G.pF e + G.qF e (G.YF e p)) ∨ ∃ e, ∃ p : Pl, |p.1| ≤ 1 ∧ |p.2| ≤ Real.pi / 2 ∧ Y = 0 + G.qH e (G.YH e p)}

variable {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {G : SurfaceCharts EF EH I T}
  {x : BrokenHeights hF hH T hR α δ}

theorem ReadsGraphAt.signed {E : Pl → ExteriorAmbient} {u : Pl → ℝ} {p : Pl} (h : ReadsGraphAt M ν β w E u p) (hν : unitNormalOn M ν) : (∃ s, IsSignedChart M ν (E p) E p s) ∧ E p ∈ M := by
  obtain ⟨⟨D, c, hp⟩, -⟩ := h
  obtain ⟨s, hs, ev⟩ := SteklovLean.Realization.Flux.EndDecay.sign_near hν c
  exact ⟨⟨s, ⟨D, c, hp⟩, rfl, hs, ev.self_of_nhdsWithin c.mem⟩, chart_point c⟩

namespace SurfaceCharts.ReadsGraph
variable (h : G.ReadsGraph M ν β w x) (hν : unitNormalOn M ν) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) {q : ExteriorAmbient → ℝ}
  (hq : ∀ X E x s, IsSignedChart M ν X E x s → q X = graphTrace β ν w E x s * (Ω X * r X ^ 2)) (pj : G.Projected β hF hH hR δ χ hα1 𝔯 x)
include h hν ext hG hq pj
omit [Fintype EF] [Fintype EH] [Fintype I]

/-- The source on a full neck for a sign `s` of the normal. -/
theorem source_full (aF : ∀ e, 0 < G.aF e) (e : EF) {p : Pl} (hp : |p.1| < SF e) {s : ℝ} (hs : |s| = 1) (hn : ν (G.pF e + G.qF e (G.YF e p)) = s • unitCross (fderiv ℝ (fun p => G.pF e + G.qF e (G.YF e p)) p)) :
    q (G.pF e + G.qF e (G.YF e p)) = s * (r (G.pF e + G.qF e (G.YF e p)) / (G.aF e * Real.cosh p.1)) ^ 2 * ((x.1.2.1 e).1 * (forceSource χ.χ p.1 * Real.cos p.2) + (x.1.2.1 e).2 * (forceSource χ.χ p.1 * Real.sin p.2)) := by
  have k := h.full e p hp
  exact projected_source_full hG hq pj e (v := p.1) (φ := p.2) hp ⟨k.1, rfl, hs, hn⟩ k.2 (ext _ (k.signed hν).2) (aF e)

/-- The source on a half neck for a sign `s` of the normal. -/
theorem source_half (aH : ∀ e, 0 < G.aH e) (e : EH) {p : Pl} (hp : |p.1| < SH e) (hφ : |p.2| < Real.pi / 2) {s : ℝ} (hs : |s| = 1) (hn : ν (0 + G.qH e (G.YH e p)) = s • unitCross (fderiv ℝ (fun p => 0 + G.qH e (G.YH e p)) p)) :
    q (0 + G.qH e (G.YH e p)) = s * (r (0 + G.qH e (G.YH e p)) / (G.aH e * Real.cosh p.1)) ^ 2 * (x.1.2.2.2 e * (2 * forceSource χ.χ p.1 * Real.sin p.2)) := by
  have k := h.half e p hp hφ
  exact projected_source_half hG hq pj e (v := p.1) (φ := p.2) hp hφ ⟨k.1, rfl, hs, hn⟩ k.2 (ext _ (k.signed hν).2) (aH e)

/-- **The source vanishes outside the closed cores.** -/
theorem source_off_cores (aF : ∀ e, 0 < G.aF e) (aH : ∀ e, 0 < G.aH e) (r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) (hr : ∀ X ∈ M, 0 < r X)
    (h0 : ∀ X, (¬∃ E x s, IsSignedChart M ν X E x s) → q X = 0) (cl : IsClosed G.closedCores) {X : ExteriorAmbient} (hX : X ∈ M) (off : X ∉ G.closedCores) : q X = 0 := by
  refine source_limit hν hG hr hq h0 (((h.dense X hX).and_eventually (mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds off))).mono fun Y hY => ?_)
  obtain ⟨⟨e, p, hp, rfl⟩ | ⟨e, p, hp, hφ, rfl⟩ | ⟨i, p, h1, h2, rfl⟩, no⟩ := hY
  · have k := h.full e p hp
    obtain ⟨s, sc⟩ := (k.signed hν).1
    have o : 1 ≤ |p.1| := le_of_not_ge fun l => no (.inl ⟨e, p, l, rfl⟩)
    rw [source_full h hν ext hG hq pj aF e hp sc.2.2.1 sc.2.2.2, forceSource_outside χ o]
    ring
  · have k := h.half e p hp hφ
    obtain ⟨s, sc⟩ := (k.signed hν).1
    have o : 1 ≤ |p.1| := le_of_not_ge fun l => no (.inr ⟨e, p, l, hφ.le, rfl⟩)
    rw [source_half h hν ext hG hq pj aH e hp hφ sc.2.2.1 sc.2.2.2, forceSource_outside χ o]
    ring
  · have k := h.sheet i p h1 h2
    obtain ⟨⟨s, sc⟩, m⟩ := k.signed hν
    exact projected_source_sheet hG hq pj i h1 h2 (r0 i p h1 h2) sc k.2 (ext _ m)
end SurfaceCharts.ReadsGraph


end Steklov.Realization.Analytic
