module

public import SteklovLean.Realization.Analytic.HeightSource
public import SteklovLean.Realization.Nonlinear.FixedPoint

@[expose] public section

/-! **The source of a solution of the projected equation.** If a height on the surface is, in the charts of the broken space, the solution `x = (u, z)` of the projected equation, its source is `Ψ z` on the necks and zero on the sheets. The statements are at one point; that the graph of the height is the
graph of `u` in the chart is a hypothesis (`gr`). The profile `p(σ)` of the broken spaces is `forceSource`, the profile in lem:pairing (`fullCoreSource_eq`). -/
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
local instance localInstance_ad35e549_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem coreMass_eq (χ : ForceProfileCutoff) : coreMass χ = forceMass χ.χ := by
  refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
  simp [coreDensity, firstField, div_eq_mul_inv]

/-- The profile of the source in the broken spaces is the profile in lem:pairing. -/
theorem fullCoreSource_eq (χ : ForceProfileCutoff) (t : ℝ) : fullCoreSource χ t = forceSource χ.χ t := by
  rw [fullCoreSource, forceSource, coreMass_eq, firstField, div_eq_mul_inv (χ.χ t)]

theorem circleCosine_one_coe (φ : ℝ) : circleCosine (2 * Real.pi) 1 (φ : AddCircle (2 * Real.pi)) = Real.cos φ := by
  have e : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * φ / ((2 * Real.pi : ℝ) : ℂ)) = φ * Complex.I := by push_cast; field_simp
  rw [circleCosine, fourier_coe_apply, e, Complex.exp_ofReal_mul_I_re]
theorem circleSine_one_coe (φ : ℝ) : circleSine (2 * Real.pi) 1 (φ : AddCircle (2 * Real.pi)) = Real.sin φ := by
  have e : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * φ / ((2 * Real.pi : ℝ) : ℂ)) = φ * Complex.I := by push_cast; field_simp
  rw [circleSine, fourier_coe_apply, e, Complex.exp_ofReal_mul_I_im]

/-- The profile vanishes outside the core. -/
theorem forceSource_outside (χ : ForceProfileCutoff) {t : ℝ} (h : 1 ≤ |t|) : forceSource χ.χ t = 0 := by
  have z : χ.χ t = 0 := image_eq_zero_of_notMem_tsupport fun m => absurd (abs_lt.mpr (χ.tsupport_subset m)) (not_lt.mpr h)
  rw [forceSource, z, zero_div, zero_div]

theorem fullProfile_value (χ : ForceProfileCutoff) {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ × ℝ) (p : Icc (-S) S) (φ : ℝ) :
    values (articleBrokenFullCoreProfileCLM (S := S) χ α hα1 z) (p, (φ : AddCircle (2 * Real.pi))) = z.1 * (forceSource χ.χ p.1 * Real.cos φ) + z.2 * (forceSource χ.χ p.1 * Real.sin φ) := by
  rw [articleBrokenFullCoreProfileCLM_values, fullCoreSource_eq, realCirclePair]
  simp only [Nat.cast_one, circleCosine_one_coe, circleSine_one_coe]
  ring

theorem halfProfile_value (χ : ForceProfileCutoff) {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ) (p : HalfAngularCylinder S) :
    values (articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z) p = z * (2 * forceSource χ.χ p.1.1 * Real.sin p.2.1) := by
  rw [articleBrokenHalfCoreProfileCLM_values, halfCoreSource, fullCoreSource_eq, circleSine_one_coe]
  ring

/-- `source_reading` with the value `c` of the curvature function. -/
theorem source_value {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ} (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) {q : ExteriorAmbient → ℝ}
    (hq : ∀ X E x s, IsSignedChart M ν X E x s → q X = graphTrace β ν w E x s * (Ω X * r X ^ 2)) (E : Pl → ExteriorAmbient) (x : Pl) (u : Pl → ℝ) (ρ c : ℝ) {s : ℝ} (h : IsSignedChart M ν (E x) E x s) (gr : graphOver β ν w ∘ E =ᶠ[𝓝 x] auxiliaryChartGraph β E (chartNormal E) u)
    (ext : 1 ≤ ‖E x‖) (hρ : ρ ≠ 0) (hc : chartCurvature β E ρ u x = c) : q (E x) = s * (r (E x) / ρ) ^ 2 * c := by
  rw [source_reading hG hq h gr ext hρ, hc]

variable {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ}
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {G : SurfaceCharts EF EH I T} {x : BrokenHeights hF hH T hR α δ}
  (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) {q : ExteriorAmbient → ℝ} (hq : ∀ X E x s, IsSignedChart M ν X E x s → q X = graphTrace β ν w E x s * (Ω X * r X ^ 2))
  (pj : G.Projected β hF hH hR δ χ hα1 𝔯 x) {s : ℝ}
include hG hq pj
omit [Fintype EF] [Fintype EH] [Fintype I]

/-- **The source on a full neck** is `Ψ z`, up to the sign of the normal and the ratio of the scales. -/
theorem projected_source_full (e : EF) {v φ : ℝ} (hv : |v| < SF e) (h : IsSignedChart M ν (G.pF e + G.qF e (G.YF e (v, φ))) (fun p => G.pF e + G.qF e (G.YF e p)) (v, φ) s)
    (gr : graphOver β ν w ∘ (fun p => G.pF e + G.qF e (G.YF e p)) =ᶠ[𝓝 (v, φ)] auxiliaryChartGraph β (fun p => G.pF e + G.qF e (G.YF e p)) (chartNormal fun p => G.pF e + G.qF e (G.YF e p)) (heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0))
    (ext : 1 ≤ ‖G.pF e + G.qF e (G.YF e (v, φ))‖) (ha : 0 < G.aF e) :
    q (G.pF e + G.qF e (G.YF e (v, φ))) = s * (r (G.pF e + G.qF e (G.YF e (v, φ))) / (G.aF e * Real.cosh v)) ^ 2 * ((x.1.2.1 e).1 * (forceSource χ.χ v * Real.cos φ) + (x.1.2.1 e).2 * (forceSource χ.χ v * Real.sin φ)) := by
  exact source_value hG hq (fun p => G.pF e + G.qF e (G.YF e p)) (v, φ) _ (G.aF e * Real.cosh v) _ h gr ext (mul_pos ha (Real.cosh_pos v)).ne' ((pj.neckF e ⟨v, abs_le.mp hv.le⟩ hv φ).trans (fullProfile_value χ α hα1 (x.1.2.1 e) ⟨v, abs_le.mp hv.le⟩ φ))

/-- **The source on a half neck.** -/
theorem projected_source_half (e : EH) {v φ : ℝ} (hv : |v| < SH e) (hφ : |φ| < Real.pi / 2) (h : IsSignedChart M ν (0 + G.qH e (G.YH e (v, φ))) (fun p => 0 + G.qH e (G.YH e p)) (v, φ) s)
    (gr : graphOver β ν w ∘ (fun p => 0 + G.qH e (G.YH e p)) =ᶠ[𝓝 (v, φ)] auxiliaryChartGraph β (fun p => 0 + G.qH e (G.YH e p)) (chartNormal fun p => 0 + G.qH e (G.YH e p)) (heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0))
    (ext : 1 ≤ ‖0 + G.qH e (G.YH e (v, φ))‖) (ha : 0 < G.aH e) :
    q (0 + G.qH e (G.YH e (v, φ))) = s * (r (0 + G.qH e (G.YH e (v, φ))) / (G.aH e * Real.cosh v)) ^ 2 * (x.1.2.2.2 e * (2 * forceSource χ.χ v * Real.sin φ)) := by
  exact source_value hG hq (fun p => 0 + G.qH e (G.YH e p)) (v, φ) _ (G.aH e * Real.cosh v) _ h gr ext (mul_pos ha (Real.cosh_pos v)).ne' ((pj.neckH e (⟨v, abs_le.mp hv.le⟩, ⟨φ, abs_le.mp hφ.le⟩) hv hφ).trans (halfProfile_value χ α hα1 (x.1.2.2.2 e) (⟨v, abs_le.mp hv.le⟩, ⟨φ, abs_le.mp hφ.le⟩)))

/-- **The source vanishes on the sheets.** -/
theorem projected_source_sheet (i : I) {p : Pl} (h1 : filledDoublingA (T i).d < p.1) (h2 : (T i).outside R p) (r0 : 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) (h : IsSignedChart M ν (G.X i p) (G.X i) p s)
    (gr : graphOver β ν w ∘ G.X i =ᶠ[𝓝 p] auxiliaryChartGraph β (G.X i) (chartNormal (G.X i)) ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i))) (ext : 1 ≤ ‖G.X i p‖) : q (G.X i p) = 0 := by
  rw [source_reading hG hq h gr ext one_ne_zero, (mul_eq_zero.mp (pj.sheet i p h1 h2)).resolve_left (pow_ne_zero 2 r0), mul_zero]

omit hG hq pj


end Steklov.Realization.Analytic
