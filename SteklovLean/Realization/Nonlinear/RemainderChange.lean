module

public import SteklovLean.Realization.Nonlinear.ChartChange
public import SteklovLean.Realization.Nonlinear.ChartEstimate

@[expose] public section

/-! **The operator and the nonlinear remainder do not depend on the chart**, for lem:nonlinear. The operator is the derivative of the normalized mean curvature of the auxiliary graphs, which does not
depend on the chart. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- The derivative of the normalized mean curvature, with the jet `vjet u`. -/
theorem hasDerivAt_mean_vjet {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X p) (inj : Function.Injective (fderiv ℝ X p)) (h1 : 1 ≤ ‖X p‖) (hV : (X p, (Ω (X p))⁻¹ • chartNormal X p) ∈ V)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u p) :
    HasDerivAt (fun s : ℝ => W (X p) * mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) p)) (conjJacobi (surfaceEntries X p) (vjet u p)) 0 := by
  obtain ⟨O, hO, hOu⟩ := hu.contDiffOn le_rfl (by simp)
  have hO' : interior O ∈ 𝓝 p := interior_mem_nhds.mpr hO
  have cu : ContDiffOn ℝ 2 u (interior O) := hOu.mono interior_subset
  refine (hasDerivAt_normalized_mean fl hβ hX inj h1 hV hu hO' (isJet_jetOf isOpen_interior (scalarEmb.contDiff.comp_contDiffOn cu) 0) fun q _ => scalarJet_value u q).congr_deriv ?_
  exact congrArg _ (funext fun m => scalarJet_eq_vjet hu m)

/-- At small heights the area element of the auxiliary graph is positive. -/
theorem graph_area_eventually {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X p) (inj : Function.Injective (fderiv ℝ X p)) (hV : (X p, (Ω (X p))⁻¹ • chartNormal X p) ∈ V)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u p) :
    ∀ᶠ s : ℝ in 𝓝 0, s * u p ∈ ball (0 : ℝ) η ∧ 0 < gdet (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) p) := by
  obtain ⟨E, hE, h0, e⟩ := exists_expansion_zero fl hβ
  have hS := scaledDomain_isOpen (η := η) fl.2.1
  have hX2 : ContDiffAt ℝ 2 X p := hX.of_le (by norm_num)
  have ex (q : ℝ × ℝ) : (0 : ExteriorAmbient) + (1 : ℝ) • X q = X q := by rw [one_smul, zero_add]
  have hN : ContDiffAt ℝ 2 (fun q => (Ω (X q))⁻¹ • chartNormal X q) p := ((inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp p hX2).smul (chartNormal_contDiffAt hX inj)
  let n : Fin 6 → Phase := fun m => (vjet X p m, vjet (fun q => (Ω (X q))⁻¹ • chartNormal X q) p m)
  let a : PatchParam := ((1, 0), n)
  obtain ⟨o, -⟩ := patchCurvature_smooth hS hE
  have mem : ((1, 0), (n 0, (0 : ℝ))) ∈ scaledDomain η V := ⟨by change ((0 : ExteriorAmbient) + (1 : ℝ) • X p, _) ∈ V; rw [ex]; exact hV, by simpa using fl.1⟩
  have dom : (a, (0 : ℝ) • vjet u p) ∈ patchDomain E (scaledDomain η V) := by
    rw [zero_smul]
    refine ⟨mem, ?_⟩
    have := compJet_zero (π := ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient) h0 (n := n) ((hE.contDiffAt (hS.mem_nhds mem)).of_le (by simp))
    change 0 < gdet (vecEntries (compJet E (1, 0) fun m => (n m, 0)))
    rw [this]
    exact gdet_chart_pos inj
  have c : ContinuousAt (fun s : ℝ => (a, s • vjet u p)) 0 := by fun_prop
  filter_upwards [c.eventually (o.mem_nhds dom)] with s hs
  have hs2 : s * u p ∈ ball (0 : ℝ) η := by
    have : (1 : ℝ) * (s * u p) ∈ ball (0 : ℝ) η := hs.1.2
    rwa [one_mul] at this
  refine ⟨hs2, ?_⟩
  have hsu : ContDiffAt ℝ 2 (fun q => s * u q) p := contDiffAt_const.mul hu
  have near : ∀ᶠ q in 𝓝 p, ((X q, (Ω (X q))⁻¹ • chartNormal X q) ∈ V ∧ s * u q ∈ ball (0 : ℝ) η) :=
    ((hX2.continuousAt.prodMk hN.continuousAt).eventually (fl.2.1.mem_nhds hV)).and (hsu.continuousAt.eventually (isOpen_ball.mem_nhds hs2))
  have g : auxiliaryChartGraph β X (chartNormal X) (fun q => s * u q) =ᶠ[𝓝 p] fun q => E ((1, 0), ((X q, (Ω (X q))⁻¹ • chartNormal X q), s * u q)) := by
    filter_upwards [near] with q hq
    have := e 1 0 (X q) ((Ω (X q))⁻¹ • chartNormal X q) (s * u q) (by rw [ex]; exact hq.1) (by rw [one_mul]; exact hq.2)
    rw [ex, one_mul, one_smul, zero_add] at this
    exact this
  have jc : vjet (fun q => ((X q, (Ω (X q))⁻¹ • chartNormal X q), s * u q)) p = fun m => (n m, (s • vjet u p) m) := by
    funext m
    rw [vjet_prodMk (hX2.prodMk hN) hsu m, vjet_prodMk hX2 hN m, vjet_const_mul hu]
  have mem' : ((1, 0), ((X p, (Ω (X p))⁻¹ • chartNormal X p), s * u p)) ∈ scaledDomain η V := ⟨by change ((0 : ExteriorAmbient) + (1 : ℝ) • X p, _) ∈ V; rw [ex]; exact hV, by simpa using hs2⟩
  have j := vjet_comp ((hE.contDiffAt (hS.mem_nhds mem')).of_le (by simp)) ((hX2.prodMk hN).prodMk hsu)
  rw [← vjet_congr g, jc] at j
  have k := hs.2
  change 0 < gdet (vecEntries (compJet E (1, 0) fun m => (n m, (s • vjet u p) m))) at k
  rw [← j] at k
  exact k

/-- **The operator does not depend on the chart.** -/
theorem conjJacobi_comp {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {X : ℝ × ℝ → ExteriorAmbient}
    {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X (ψ v)) (inj : Function.Injective (fderiv ℝ X (ψ v))) (hψ : ContDiffAt ℝ 3 ψ v) (hJ : 0 < planeJac ψ v) (h1 : 1 ≤ ‖X (ψ v)‖)
    (hV : (X (ψ v), (Ω (X (ψ v)))⁻¹ • chartNormal X (ψ v)) ∈ V) {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u (ψ v)) :
    conjJacobi (surfaceEntries (fun v => X (ψ v)) v) (vjet (fun v => u (ψ v)) v) = conjJacobi (surfaceEntries X (ψ v)) (vjet u (ψ v)) := by
  have dX := hX.differentiableAt (by norm_num)
  have dψ := hψ.differentiableAt (by norm_num)
  have inj' : Function.Injective (fderiv ℝ (fun v => X (ψ v)) v) :=
    injective_of_cross (by rw [crossOf_comp dX dψ]; exact smul_ne_zero hJ.ne' (crossOf_ne_zero inj))
  have hX' : ContDiffAt ℝ 3 (fun v => X (ψ v)) v := ContDiffAt.comp v (g := X) hX hψ
  have hu' : ContDiffAt ℝ 2 (fun v => u (ψ v)) v := ContDiffAt.comp v (g := u) hu (hψ.of_le (by norm_num))
  have hV' : (X (ψ v), (Ω (X (ψ v)))⁻¹ • chartNormal (fun v => X (ψ v)) v) ∈ V := by rw [chartNormal_comp dX dψ hJ]; exact hV
  have d1 := hasDerivAt_mean_vjet fl hβ hX' inj' h1 hV' hu'
  have d2 := hasDerivAt_mean_vjet fl hβ hX inj h1 hV hu
  have ev : ∀ᶠ s : ℝ in 𝓝 0, mean (surfaceEntries (auxiliaryChartGraph β (fun v => X (ψ v)) (chartNormal fun v => X (ψ v)) fun v => s * u (ψ v)) v) =
      mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun q => s * u q) (ψ v)) := by
    filter_upwards [graph_area_eventually fl hβ hX inj hV hu] with s hs
    exact mean_graph_comp fl hβ hX inj hψ hJ hV (u := fun q => s * u q) (contDiffAt_const.mul hu) hs.1 hs.2
  generalize conjJacobi (surfaceEntries (fun v => X (ψ v)) v) (vjet (fun v => u (ψ v)) v) = A at d1 ⊢
  generalize conjJacobi (surfaceEntries X (ψ v)) (vjet u (ψ v)) = B at d2 ⊢
  have d3 := d2.congr_of_eventuallyEq (ev.mono fun s hs => congrArg (W (X (ψ v)) * ·) hs)
  exact d1.unique d3

/-- **The nonlinear remainder does not depend on the chart.** -/
theorem chartRemainder_comp {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {X : ℝ × ℝ → ExteriorAmbient}
    {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X (ψ v)) (inj : Function.Injective (fderiv ℝ X (ψ v))) (hψ : ContDiffAt ℝ 3 ψ v) (hJ : 0 < planeJac ψ v) (h1 : 1 ≤ ‖X (ψ v)‖)
    (hV : (X (ψ v), (Ω (X (ψ v)))⁻¹ • chartNormal X (ψ v)) ∈ V) {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u (ψ v)) (hs : u (ψ v) ∈ ball (0 : ℝ) η)
    (hg : 0 < gdet (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) (ψ v))) (r : ℝ) :
    chartRemainder β (fun v => X (ψ v)) r (fun v => u (ψ v)) v = chartRemainder β X r u (ψ v) := by
  have g0 : 0 < gdet (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun _ => 0) (ψ v)) := by
    have := (graph_area_eventually fl hβ hX inj hV hu).self_of_nhds.2
    simpa only [zero_mul] using this
  have z := mean_graph_comp fl hβ hX inj hψ hJ hV (u := fun _ => 0) contDiffAt_const (mem_ball_self fl.1) g0
  rw [chartRemainder, chartRemainder, mean_graph_comp fl hβ hX inj hψ hJ hV hu hs hg, z, conjJacobi_comp fl hβ hX inj hψ hJ h1 hV hu]


end Steklov.Realization.Nonlinear
