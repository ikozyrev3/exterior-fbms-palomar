module

public import SteklovLean.Realization.Analytic.AmplitudeSource
public import SteklovLean.Realization.Nonlinear.HeightReading

@[expose] public section

/-! **A height read by a solution of the projected equation.** `heightOn.contDiffAt`: a height is of class `C²` in every chart of a surface with `C³` charts. `heightOn.graph_contDiffAt`: its graph is `C²`.
`ReadsGraph.source_zero`: if the coefficients `z` vanish, the mean curvature of the graph vanishes on the whole surface. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open Holder Neck Interface Jets Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_feac9751_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

variable {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ} {μ : ℝ}

theorem height_contDiffAt (h : heightOn M r μ w) (sm : ∀ X ∈ M, smoothAt M X) {E : Pl → ExteriorAmbient} {D : Set Pl} {x : Pl} (c : surfaceChart M E D x) (hx : x ∈ interior D) : ContDiffAt ℝ 2 (w ∘ E) x := by
  obtain ⟨Ψ, D', y, c', e, c3⟩ := sm _ (chart_point c)
  obtain ⟨J, cJ, J0, tJ, eq, -⟩ := SteklovLean.Realization.Flux.EndDecay.chart_change c c' e.symm
  have nh : 𝓝[D] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)
  rw [nh] at eq tJ
  have k := h.smooth Ψ D' y c' c3
  rw [← J0] at k
  have m : ∀ᶠ z in 𝓝 x, J z ∈ D' := tJ.eventually self_mem_nhdsWithin
  have k2 : ContDiffAt ℝ 2 ((w ∘ Ψ) ∘ J) x := by
    have k1 := ContDiffWithinAt.comp (s := J ⁻¹' D') x k cJ.contDiffWithinAt (mapsTo_preimage J D')
    exact k1.contDiffAt m
  exact k2.congr_of_eventuallyEq (eq.mono fun z hz => congrArg w hz)

theorem height_graph_contDiffAt {η : ℝ} {V : Set Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hν : unitNormalOn M ν)
    (h : heightOn M r μ w) (hμ : μ < η) (sm : ∀ X ∈ M, smoothAt M X) (E : Pl → ExteriorAmbient) (D : Set Pl) (x : Pl) (c : surfaceChart M E D x) (hx : x ∈ interior D) : ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x :=
  graph_contDiffAt fl hβ hV ext hν c hx (sm _ (chart_point c)) (height_contDiffAt h sm c hx) ((h.bound _ (chart_point c)).trans_lt hμ)

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {G : SurfaceCharts EF EH I T} {x : BrokenHeights hF hH T hR α δ}

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **Without forces the graph is minimal.** -/
theorem SurfaceCharts.ReadsGraph.source_zero (h : G.ReadsGraph M ν β w x) (hν : unitNormalOn M ν) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) {q : ExteriorAmbient → ℝ}
    (hq : ∀ X E x s, IsSignedChart M ν X E x s → q X = graphTrace β ν w E x s * (Ω X * r X ^ 2)) (pj : G.Projected β hF hH hR δ χ hα1 𝔯 x) (aF : ∀ e, 0 < G.aF e) (aH : ∀ e, 0 < G.aH e)
    (r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) (hr : ∀ X ∈ M, 0 < r X) (h0 : ∀ X, (¬∃ E x s, IsSignedChart M ν X E x s) → q X = 0)
    (zF : x.1.2.1 = 0) (zH : x.1.2.2.2 = 0) (X : ExteriorAmbient) (hX : X ∈ M) : q X = 0 := by
  refine source_limit hν hG hr hq h0 ((h.dense X hX).mono fun Y hY => ?_)
  obtain ⟨e, p, hp, rfl⟩ | ⟨e, p, hp, hφ, rfl⟩ | ⟨i, p, h1, h2, rfl⟩ := hY
  · obtain ⟨s, sc⟩ := ((h.full e p hp).signed hν).1
    have z : x.1.2.1 e = 0 := congrFun zF e
    rw [source_full h hν ext hG hq pj aF e hp sc.2.2.1 sc.2.2.2, z]
    simp
  · obtain ⟨s, sc⟩ := ((h.half e p hp hφ).signed hν).1
    have z : x.1.2.2.2 e = 0 := congrFun zH e
    rw [source_half h hν ext hG hq pj aH e hp hφ sc.2.2.1 sc.2.2.2, z]
    simp
  · have k := h.sheet i p h1 h2
    obtain ⟨⟨s, sc⟩, m⟩ := k.signed hν
    exact projected_source_sheet hG hq pj i h1 h2 (r0 i p h1 h2) sc k.2 (ext _ m)


end Steklov.Realization.Analytic
