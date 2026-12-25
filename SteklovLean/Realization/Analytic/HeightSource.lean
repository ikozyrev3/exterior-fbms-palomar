module

public import SteklovLean.Realization.Flux.CapForce
public import SteklovLean.Realization.Flux.TotalCurvature
public import SteklovLean.Realization.Nonlinear.CurvatureReading
public import SteklovLean.Realization.Nonlinear.GraphTransfer

@[expose] public section

/-! **The source of a height.** The normalized mean curvature of the auxiliary graph of a height over a surface is a function on the surface: it does not depend on the chart (`exists_source`). In a chart in which the graph is written over the normal of the chart, it is
the curvature function `chartCurvature` of the chart up to the sign of the normal and the ratio of the scales (`source_reading`). -/
noncomputable section
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

variable {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ}

theorem unitCross_comp_sign (A : Pl →L[ℝ] ExteriorAmbient) (T : Pl →L[ℝ] Pl) : unitCross (A.comp T) = (|Nonlinear.planeDet T|⁻¹ * Nonlinear.planeDet T) • unitCross A := by
  simp only [unitCross]
  rw [crossOf_comp_linear, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]
  congr 1
  ring

/-- The trace of the graph in the chart `E` at `x` with the sign `s` of the normal. -/
def graphTrace (β : Phase × ℝ → Phase) (ν : ExteriorAmbient → ExteriorAmbient) (w : ExteriorAmbient → ℝ) (E : Pl → ExteriorAmbient) (x : Pl) (s : ℝ) : ℝ :=
  secondTrace (s • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)) (graphOver β ν w ∘ E) x

/-- `E`, `x`, `s` is an inner chart at `X` with the sign `s` of the normal. -/
def IsSignedChart (M : Set ExteriorAmbient) (ν : ExteriorAmbient → ExteriorAmbient) (X : ExteriorAmbient) (E : Pl → ExteriorAmbient) (x : Pl) (s : ℝ) : Prop :=
  (∃ D, surfaceChart M E D x ∧ x ∈ interior D) ∧ E x = X ∧ |s| = 1 ∧ ν X = s • unitCross (fderiv ℝ E x)

/-- **The trace does not depend on the chart.** -/
theorem graphTrace_unique (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) {X : ExteriorAmbient} {Φ E : Pl → ExteriorAmbient} {y x : Pl} {s t : ℝ} (h : IsSignedChart M ν X Φ y s) (h' : IsSignedChart M ν X E x t) :
    graphTrace β ν w Φ y s = graphTrace β ν w E x t := by
  obtain ⟨⟨D, c, hy⟩, e, hs, hν⟩ := h
  obtain ⟨⟨D', c', hx⟩, e', ht, hν'⟩ := h'
  obtain ⟨J, cJ, J0, -, eq, dJ⟩ := chart_change c c' (e.trans e'.symm)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hy)] at eq
  have cG := hG E D' x c' hx
  have cG' : ContDiffAt ℝ 2 (graphOver β ν w ∘ E) (J y) := by rw [J0]; exact cG
  have eG : graphOver β ν w ∘ Φ =ᶠ[𝓝 y] (graphOver β ν w ∘ E) ∘ J := eq.mono fun q hq => congrArg (graphOver β ν w) hq
  have dG : fderiv ℝ (graphOver β ν w ∘ Φ) y = (fderiv ℝ (graphOver β ν w ∘ E) x).comp (fderiv ℝ J y) := by
    rw [Filter.EventuallyEq.fderiv_eq eG, fderiv_comp y (cG'.differentiableAt (by norm_num)) (cJ.differentiableAt (by norm_num)), J0]
  have dd : Nonlinear.planeDet (fderiv ℝ J y) ≠ 0 := fun d0 => by
    have k := crossOf_ne_zero c.inj
    rw [dJ, crossOf_comp_linear, d0, zero_smul] at k
    exact k rfl
  let g := |Nonlinear.planeDet (fderiv ℝ J y)|⁻¹ * Nonlinear.planeDet (fderiv ℝ J y)
  have st : s * g = t := by
    have u0 : unitCross (fderiv ℝ E x) ≠ 0 := fun z => by have := unitCross_norm c'.inj; rw [z, norm_zero] at this; norm_num at this
    refine smul_left_injective ℝ u0 ?_
    change (s * g) • _ = t • _
    rw [← hν', hν, dJ, unitCross_comp_sign, smul_smul]
  have nn : s • unitCross (fderiv ℝ (graphOver β ν w ∘ Φ) y) = t • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x) := by rw [dG, unitCross_comp_sign, smul_smul, st]
  unfold graphTrace
  rw [nn, trace_germ eG]
  by_cases inj : Injective (fderiv ℝ (graphOver β ν w ∘ E) x)
  · have k := SteklovLean.Realization.Flux.secondTrace_comp (N := t • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)) cG' cJ (by rw [J0]; exact inj) dd fun v => by
      have q : ⟪fderiv ℝ (graphOver β ν w ∘ E) x v, unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)⟫ = 0 := unitCross_orthogonal _ v
      rw [J0, real_inner_smul_left, real_inner_comm, q, mul_zero]
    rw [k, J0]
  · have z : unitCross (fderiv ℝ (graphOver β ν w ∘ E) x) = 0 := by
      by_contra ne
      refine inj (injective_of_cross fun z => ne ?_)
      rw [unitCross, z, smul_zero]
    rw [z, smul_zero, ← zero_smul ℝ (0 : ExteriorAmbient), trace_smul, trace_smul, zero_mul, zero_mul]

/-- **Every height has a source**: a function `q` on the surface with `sourceEq`. In every inner chart `q` is the trace of the graph times the weight, and `q = 0` at the points without inner charts. -/
theorem exists_source (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) :
    ∃ q : ExteriorAmbient → ℝ, sourceEq M β ν r w q ∧ (∀ X E x s, IsSignedChart M ν X E x s → q X = graphTrace β ν w E x s * (Ω X * r X ^ 2)) ∧ ∀ X, (¬∃ E x s, IsSignedChart M ν X E x s) → q X = 0 := by
  classical
  let q : ExteriorAmbient → ℝ := fun X => if h : ∃ p : (Pl → ExteriorAmbient) × Pl × ℝ, IsSignedChart M ν X p.1 p.2.1 p.2.2 then graphTrace β ν w h.choose.1 h.choose.2.1 h.choose.2.2 * (Ω X * r X ^ 2) else 0
  have main (X E x s) (h : IsSignedChart M ν X E x s) : q X = graphTrace β ν w E x s * (Ω X * r X ^ 2) := by
    have k : ∃ p : (Pl → ExteriorAmbient) × Pl × ℝ, IsSignedChart M ν X p.1 p.2.1 p.2.2 := ⟨(E, x, s), h⟩
    change (if h : _ then _ else _) = _
    rw [dite_eq_left k, graphTrace_unique hG k.choose_spec h]
  refine ⟨q, fun Φ D y c _ hy s hs hν => (main _ Φ y s ⟨⟨D, c, hy⟩, rfl, hs, hν⟩).symm, main, fun X h => ?_⟩
  exact dite_eq_right fun ⟨p, hp⟩ => h ⟨_, _, _, hp⟩

/-- The mean curvature function of a chart is the trace, also at the points where the chart is singular. -/
theorem mean_eq_trace {Γ : Pl → ExteriorAmbient} {x : Pl} (hΓ : ContDiffAt ℝ 2 Γ x) : mean (surfaceEntries Γ x) = secondTrace (unitCross (fderiv ℝ Γ x)) Γ x := by
  by_cases inj : Injective (fderiv ℝ Γ x)
  · exact mean_eq_secondTrace hΓ inj
  · have c0 : crossOf (fderiv ℝ Γ x) = 0 := by_contra fun ne => inj (injective_of_cross ne)
    have g0 : gdet (surfaceEntries Γ x) = 0 := by rw [gdet_chart, c0, norm_zero]; norm_num
    have z : unitCross (fderiv ℝ Γ x) = 0 := by rw [unitCross, c0, smul_zero]
    rw [z, ← zero_smul ℝ (0 : ExteriorAmbient), trace_smul, zero_mul]
    simp [mean, i11, i12, i22, g0]

/-- The two forms of the conformal factor agree in the exterior of the ball. -/
theorem auxiliaryOmega_exterior {X : ExteriorAmbient} (h : 1 ≤ ‖X‖) : Ω X = articleAuxiliaryRadialOmegaAmbient X := by
  change Real.exp _ = Real.exp _
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * ‖X‖ - 1)]
  congr 1
  ring

/-- **The source in a chart.** If near `x` the graph of `w` is the graph of `u` over the normal of the chart `E`, the source at `E x` is `s (r / ρ)²` times the curvature function of the chart with the scale `ρ`, where `ν = s N`. -/
theorem source_reading (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) {q : ExteriorAmbient → ℝ} (hq : ∀ X E x s, IsSignedChart M ν X E x s → q X = graphTrace β ν w E x s * (Ω X * r X ^ 2)) {E : Pl → ExteriorAmbient} {x : Pl} {s : ℝ}
    (h : IsSignedChart M ν (E x) E x s) {u : Pl → ℝ} (gr : graphOver β ν w ∘ E =ᶠ[𝓝 x] auxiliaryChartGraph β E (chartNormal E) u) (ext : 1 ≤ ‖E x‖) {ρ : ℝ} (hρ : ρ ≠ 0) : q (E x) = s * (r (E x) / ρ) ^ 2 * chartCurvature β E ρ u x := by
  obtain ⟨⟨D, c, hx⟩, -, -, -⟩ := id h
  have cG := (hG E D x c hx).congr_of_eventuallyEq gr.symm
  rw [hq _ E x s h, graphTrace, trace_smul, trace_germ gr, Filter.EventuallyEq.fderiv_eq gr, ← mean_eq_trace cG, chartCurvature, auxiliaryOmega_exterior ext]
  field_simp


end Steklov.Realization.Analytic
