module

public import SteklovLean.Realization.Finite.UniformAuxiliaryChart
public import SteklovLean.Realization.Nonlinear.FlowExpansion
public import SteklovLean.Realization.Nonlinear.JetVelocity
public import SteklovLean.Realization.Nonlinear.NormalJet

@[expose] public section

/-! **The normalized Jacobi operator is the derivative of the mean curvature of the auxiliary normal graphs**, for lem:nonlinear: for a chart `X` of class `C³` in the exterior and a height `u` of
class `C²`, the mean curvature of the auxiliary normal graph of `s u` has at `s = 0` the derivative `(Δ_g + |A|²)(u/Ω)`; multiplied by `Ω` this is `conjJacobi` of the chart, the operator of
`𝒜_M`. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

theorem IsJet.mono {D D' : Set (ℝ × ℝ)} (h : D' ⊆ D) {u : Fin 6 → ℝ × ℝ → ℝ} (hu : IsJet D u) : IsJet D' u :=
  ⟨fun p hp => (hu.d1 p (h hp)).mono fun _ ht => h ht, fun p hp => (hu.d2 p (h hp)).mono fun _ ht => h ht, fun p hp => (hu.d11 p (h hp)).mono fun _ ht => h ht,
    fun p hp => (hu.d12 p (h hp)).mono fun _ ht => h ht, fun p hp => (hu.d21 p (h hp)).mono fun _ ht => h ht, fun p hp => (hu.d22 p (h hp)).mono fun _ ht => h ht⟩

theorem jetOf_congr {f g : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) (k : Fin 3) (m : Fin 6) : jetOf f k m p = jetOf g k m p := by
  fin_cases m <;> simp [jetOf, h.self_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]

/-- The two conformal factors agree near the closed exterior. -/
theorem omega_eventuallyEq {x : ExteriorAmbient} (hx : 1 ≤ ‖x‖) : Ω =ᶠ[𝓝 x] articleAuxiliaryRadialOmegaAmbient := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith : (1 / 2 : ℝ) < ‖x‖))] with y hy
  exact (articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_sectionTwo_of_half_le hy.le).trans (articleSectionTwoAuxiliaryOmegaProfile_eq_articleRadialOmegaProfile _)

theorem scalarJet_value (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : scalarJet f 0 q = f q := by simp [scalarJet, jetOf, scalarEmb]

/-- The jet of the normal speed `(u/Ω) ν`. -/
theorem jetOf_normalSpeed {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX2 : ContDiffAt ℝ 2 X p) (hν : ContDiffAt ℝ 2 (chartNormal X) p) (hω : ContDiffAt ℝ 2 (fun q => W (X q)) p)
    (pos : ∀ᶠ q in 𝓝 p, W (X q) ≠ 0) {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u p) {D₀ : Set (ℝ × ℝ)} (hD₀ : D₀ ∈ 𝓝 p) {U : Fin 6 → ℝ × ℝ → ℝ} (hU : IsJet D₀ U)
    (hU0 : ∀ q ∈ D₀, U 0 q = u q) (k : Fin 3) (m : Fin 6) : jetOf (fun q => ((W (X q))⁻¹ * u q) • chartNormal X q) k m p =
      prodJet (prodJet (recip (surfaceEntries X p)) fun m => U m p) (fun j => jetOf (chartNormal X) k j p) m := by
  obtain ⟨D, hDs, hD, hpD⟩ := _root_.mem_nhds_iff.mp (((hX2.eventually (by simp)).and ((hν.eventually (by simp)).and ((hω.eventually (by simp)).and ((hu.eventually (by simp)).and
    (pos.and hD₀))))))
  have hw : IsJet D (scalarJet fun v => W (X v)) :=
    isJet_jetOf hD (fun q hq => (scalarEmb.toContinuousLinearMap.contDiff.contDiffAt.comp q (hDs hq).2.2.1).contDiffWithinAt) 0
  have dv := isJet_div (X := jetOf X) hw (fun q hq => by rw [scalarJet_value]; exact (hDs hq).2.2.2.2.1) (IsJet.mono (fun q hq => (hDs hq).2.2.2.2.2) hU)
  refine jetOf_smul hD (fun q hq => (hDs hq).2.1.contDiffWithinAt)
    (fun q hq => (((hDs hq).2.2.1.inv (hDs hq).2.2.2.2.1).mul (hDs hq).2.2.2.1).contDiffWithinAt) dv.1 (fun q hq => ?_) k m hpD
  rw [dv.2 q, scalarJet_value, hU0 q (hDs hq).2.2.2.2.2]
  rfl

/-- The mean curvature depends only on the derivatives of the chart. -/
theorem mean_congr {a b : Entry → ℝ} (h : ∀ i, a (.inl i) = b (.inl i)) : mean a = mean b := by
  simp only [mean, i11, i12, i22, sff, trip, gdet, dot, h]

/-- The conformal factor along a chart in the exterior. -/
theorem omega_chart {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX2 : ContDiffAt ℝ 2 X p) (h1 : 1 ≤ ‖X p‖) :
    ContDiffAt ℝ 2 (fun q => W (X q)) p ∧ (∀ᶠ q in 𝓝 p, Ω (X q) = W (X q)) ∧ ∀ᶠ q in 𝓝 p, W (X q) ≠ 0 := by
  have ne0 : X p ≠ 0 := norm_pos_iff.mp (by linarith)
  have e : ∀ᶠ q in 𝓝 p, Ω (X q) = W (X q) := hX2.continuousAt.eventually (omega_eventuallyEq h1)
  exact ⟨((articleAuxiliaryRadialOmegaAmbient_contDiffAt _ ne0).of_le (by simp)).comp p hX2, e, e.mono fun q hq => hq ▸ (articleSectionTwoAuxiliaryAmbientOmega_pos _).ne'⟩

/-- **The auxiliary normal graph of `s u` is `X + s (u/Ω) ν + s² Z(s, ·)`** with `Z` of class `C²`. -/
theorem exists_graph_expansion {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX2 : ContDiffAt ℝ 2 X p) (hν : ContDiffAt ℝ 2 (chartNormal X) p) (h1 : 1 ≤ ‖X p‖) (hV : (X p, (Ω (X p))⁻¹ • chartNormal X p) ∈ V)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u p) : ∃ Z : ℝ × (ℝ × ℝ) → ExteriorAmbient, ContDiffAt ℝ 2 Z (0, p) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), auxiliaryChartGraph β X (chartNormal X) (fun q => s * u q) =ᶠ[𝓝 p] fun q => X q + s • ((W (X q))⁻¹ * u q) • chartNormal X q + s ^ 2 • Z (s, q) := by
  obtain ⟨B, hB, eB⟩ := exists_flow_expansion fl hβ
  have eΩ := (omega_chart hX2 h1).2.1
  let z : ℝ × ℝ → Phase := fun q => (X q, (Ω (X q))⁻¹ • chartNormal X q)
  have hz : ContDiffAt ℝ 2 z p := hX2.prodMk (((inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp p hX2).smul hν)
  have hsnd : ContDiffAt ℝ 2 (fun y : ℝ × (ℝ × ℝ) => y.2) (0, p) := contDiffAt_snd
  have u' : ContDiffAt ℝ 2 (fun y : ℝ × (ℝ × ℝ) => u y.2) (0, p) := ContDiffAt.comp (0, p) (g := u) hu hsnd
  have z' : ContDiffAt ℝ 2 (fun y : ℝ × (ℝ × ℝ) => z y.2) (0, p) := ContDiffAt.comp (0, p) (g := z) hz hsnd
  have arg : ContDiffAt ℝ 2 (fun y : ℝ × (ℝ × ℝ) => (z y.2, y.1 * u y.2)) (0, p) := z'.prodMk (contDiffAt_fst.mul u')
  have mem0 : (z p, (0 : ℝ) * u p) ∈ V ×ˢ ball (0 : ℝ) η := ⟨hV, by rw [zero_mul]; exact mem_ball_self fl.1⟩
  have op : IsOpen (V ×ˢ ball (0 : ℝ) η) := fl.2.1.prod isOpen_ball
  refine ⟨fun y => u y.2 ^ 2 • B (z y.2, y.1 * u y.2), (u'.pow 2).smul (ContDiffAt.comp (0, p) (g := B) ((hB.contDiffAt (op.mem_nhds mem0)).of_le (by simp)) arg), ?_⟩
  have e1 : ∀ᶠ y in 𝓝 ((0 : ℝ), p), (z y.2, y.1 * u y.2) ∈ V ×ˢ ball (0 : ℝ) η := arg.continuousAt.eventually (op.mem_nhds mem0)
  have e2 : ∀ᶠ y : ℝ × (ℝ × ℝ) in 𝓝 ((0 : ℝ), p), Ω (X y.2) = W (X y.2) := (continuousAt_snd (p := ((0 : ℝ), p))).eventually eΩ
  filter_upwards [(e1.and e2).curry_nhds] with s hs
  filter_upwards [hs] with q hq
  have e := eB (z q) hq.1.1 (s * u q) hq.1.2
  change (β (z q, s * u q)).1 = _
  rw [e]
  simp only [z, hq.2, smul_smul, mul_pow]
  rw [show s * u q * (W (X q))⁻¹ = s * ((W (X q))⁻¹ * u q) by ring]

/-- **The derivative of the mean curvature of the auxiliary normal graphs at the zero height.** `U` is the jet of `u`. -/
theorem hasDerivAt_mean_auxiliaryGraph {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X p) (inj : Function.Injective (fderiv ℝ X p)) (h1 : 1 ≤ ‖X p‖) (hV : (X p, (Ω (X p))⁻¹ • chartNormal X p) ∈ V)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u p) {D₀ : Set (ℝ × ℝ)} (hD₀ : D₀ ∈ 𝓝 p) {U : Fin 6 → ℝ × ℝ → ℝ} (hU : IsJet D₀ U) (hU0 : ∀ q ∈ D₀, U 0 q = u q) :
    HasDerivAt (fun s : ℝ => mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) p))
      (jacobi (surfaceEntries X p) (prodJet (recip (surfaceEntries X p)) fun m => U m p)) 0 := by
  have hX2 : ContDiffAt ℝ 2 X p := hX.of_le (by norm_num)
  have hν : ContDiffAt ℝ 2 (chartNormal X) p := chartNormal_contDiffAt hX inj
  obtain ⟨hω, -, pos⟩ := omega_chart hX2 h1
  obtain ⟨Z, hZ, graph⟩ := exists_graph_expansion fl hβ hX2 hν h1 hV hu
  have hY : ContDiffAt ℝ 2 (fun q => ((W (X q))⁻¹ * u q) • chartNormal X q) p := ((hω.inv pos.self_of_nhds).mul hu).smul hν
  have vel (k : Fin 3) (m : Fin 6) := ((hasDerivAt_jetOf hX2 hY hZ k m).congr_of_eventuallyEq (graph.mono fun s hs => jetOf_congr hs k m)).congr_deriv
    (jetOf_normalSpeed hX2 hν hω pos hu hD₀ hU hU0 k m)
  have g0 : auxiliaryChartGraph β X (chartNormal X) (fun q => 0 * u q) =ᶠ[𝓝 p] X := graph.self_of_nhds.trans (Eventually.of_forall fun q => by simp)
  have a0 (k : Fin 3) (j : Fin 5) : jetOf (auxiliaryChartGraph β X (chartNormal X) fun q => 0 * u q) k j.succ p = surfaceEntries X p (.inl (k, j)) := jetOf_congr g0 k j.succ
  generalize hJ : (fun (s : ℝ) (k : Fin 3) (m : Fin 6) => jetOf (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) k m p) = J
  have eJ (s k m) : jetOf (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) k m p = J s k m := by rw [← hJ]
  simp only [eJ] at vel a0
  have em : (fun s : ℝ => mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) p)) =
      fun s => mean (Sum.elim (fun kj => J s kj.1 kj.2.succ) fun j => surfaceEntries X p (.inr j)) := funext fun s => mean_congr fun i => eJ s i.1 i.2.succ
  rw [em]
  have e0 : (Sum.elim (fun kj : Fin 3 × Fin 5 => J 0 kj.1 kj.2.succ) fun j => surfaceEntries X p (.inr j)) = surfaceEntries X p := by
    funext i
    rcases i with ⟨k, j⟩ | j
    · exact a0 k j
    · rfl
  have main := hasDerivAt_mean (a := fun s => Sum.elim (fun kj => J s kj.1 kj.2.succ) fun j => surfaceEntries X p (.inr j)) (t := 0)
    (w := prodJet (recip (surfaceEntries X p)) fun m => U m p) (n := fun k m => jetOf (chartNormal X) k m p)
    (by rw [e0]; exact gdet_chart_pos inj) (by rw [e0]; exact isNormalJet_chart hX inj) fun k i => vel k i.succ
  rwa [e0] at main

/-- **The operator of `𝒜_M` is the derivative of the normalized curvature at the zero height.** The factor `Ω(X p)` is fixed on the initial surface. -/
theorem hasDerivAt_normalized_mean {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X p) (inj : Function.Injective (fderiv ℝ X p)) (h1 : 1 ≤ ‖X p‖) (hV : (X p, (Ω (X p))⁻¹ • chartNormal X p) ∈ V)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u p) {D₀ : Set (ℝ × ℝ)} (hD₀ : D₀ ∈ 𝓝 p) {U : Fin 6 → ℝ × ℝ → ℝ} (hU : IsJet D₀ U) (hU0 : ∀ q ∈ D₀, U 0 q = u q) :
    HasDerivAt (fun s : ℝ => articleAuxiliaryRadialOmegaAmbient (X p) * mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) p))
      (conjJacobi (surfaceEntries X p) fun m => U m p) 0 := by
  refine ((hasDerivAt_mean_auxiliaryGraph fl hβ hX inj h1 hV hu hD₀ hU hU0).const_mul _).congr_deriv ?_
  simp [conjJacobi, surfaceEntries, entries, scalarJet, jetOf, scalarEmb]


end Steklov.Realization.Nonlinear
