module

public import SteklovLean.Realization.Analytic.CurvatureContinuity

@[expose] public section

/-! **The first jet of a graph is continuous in the parameter**, for charts that depend smoothly on a parameter, at moving points and for heights that converge with their first derivatives. `IsLocalChart.graph_jet_tendsto`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The first jet of the graph converges.** `Y j` are the charts, `m j` the heights, `q j` the points. The charts are represented on a set `S`, and the points are inner points of `S`; the limit point may lie on the boundary of `S`. -/
theorem IsLocalChart.graph_jet_tendsto {J : Type*} {l : Filter J} {L : J → V} {j₀ : J} {S : Set (ℝ × ℝ)} {Y : J → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient} (h : IsLocalChart l L j₀ S Y q₀ 𝒳) (hL : Tendsto L l (𝓝 (L j₀)))
    {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η U β) (hβ : ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η)) (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (ext : 1 ≤ ‖𝒳 (L j₀, q₀)‖)
    {m : J → ℝ × ℝ → ℝ} {m₀ : ℝ} {dm₀ : ℝ × ℝ →L[ℝ] ℝ} {q : J → ℝ × ℝ} (hq : Tendsto q l (𝓝 q₀)) (hS : ∀ᶠ j in l, S ∈ 𝓝 (q j)) (dm : ∀ᶠ j in l, DifferentiableAt ℝ (m j) (q j)) (h0 : Tendsto (fun j => m j (q j)) l (𝓝 m₀)) (h1 : Tendsto (fun j => fderiv ℝ (m j) (q j)) l (𝓝 dm₀)) (hs : |m₀| < η) :
    ∃ (G : ExteriorAmbient) (D : ℝ × ℝ →L[ℝ] ExteriorAmbient), Tendsto (fun j => auxiliaryChartGraph β (Y j) (chartNormal (Y j)) (m j) (q j)) l (𝓝 G) ∧ Tendsto (fun j => fderiv ℝ (auxiliaryChartGraph β (Y j) (chartNormal (Y j)) (m j)) (q j)) l (𝓝 D) ∧
      ∀ᶠ j in l, DifferentiableAt ℝ (auxiliaryChartGraph β (Y j) (chartNormal (Y j)) (m j)) (q j) := by
  obtain ⟨h3, gd, -, loc⟩ := h
  let D : V × ℝ × ℝ → ℝ × ℝ →L[ℝ] ExteriorAmbient := fun y => (fderiv ℝ 𝒳 y).comp (ContinuousLinearMap.inr ℝ V (ℝ × ℝ))
  let n : V × ℝ × ℝ → ExteriorAmbient := fun y => unitCross (D y)
  let Z : (V × ℝ × ℝ) × ℝ → ExteriorAmbient := fun y => (β ((𝒳 y.1, (Ω (𝒳 y.1))⁻¹ • n y.1), y.2)).1
  have hd : ∀ᶠ y in 𝓝 (L j₀, q₀), DifferentiableAt ℝ 𝒳 y := (h3.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have e₀ : fderiv ℝ (fun q => 𝒳 (L j₀, q)) q₀ = D (L j₀, q₀) := slice_fderiv hd.self_of_nhds
  have inj : Injective (fderiv ℝ (fun q => 𝒳 (L j₀, q)) q₀) := by
    have a : gdet (surfaceEntries (fun q => 𝒳 (L j₀, q)) q₀) = gdet (entries (jetOf fun q => 𝒳 (L j₀, q)) 0 q₀) := rfl
    rw [← a, gdet_chart] at gd
    exact injective_of_cross (norm_ne_zero_iff.mp (pow_ne_zero_iff two_ne_zero |>.mp gd.ne'))
  have cD : ContDiffAt ℝ 2 D (L j₀, q₀) := (h3.fderiv_right (by norm_num)).clm_comp contDiffAt_const
  have cr : ContDiffAt ℝ 2 (fun y => crossOf (D y)) (L j₀, q₀) := (crossOf_contDiff.contDiffAt.of_le (by simp)).comp _ cD
  have ne : crossOf (D (L j₀, q₀)) ≠ 0 := crossOf_ne_zero (e₀ ▸ inj)
  have cn : ContDiffAt ℝ 2 n (L j₀, q₀) := ((cr.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul cr
  have cX : ContDiffAt ℝ 2 𝒳 (L j₀, q₀) := h3.of_le (by norm_num)
  have ci : ContDiffAt ℝ 2 (fun y => (Ω (𝒳 y))⁻¹) (L j₀, q₀) := (inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp _ cX
  have n1 : ‖n (L j₀, q₀)‖ = 1 := by
    change ‖unitCross _‖ = 1
    unfold unitCross
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have ph := hU _ _ ext n1
  have cβ : ContDiffAt ℝ 2 β ((𝒳 (L j₀, q₀), (Ω (𝒳 (L j₀, q₀)))⁻¹ • n (L j₀, q₀)), m₀) := (hβ.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨ph, by rwa [mem_ball_zero_iff]⟩)).of_le (by simp)
  have csn : ContDiffAt ℝ 2 (fun y => (Ω (𝒳 y))⁻¹ • n y) (L j₀, q₀) := ci.smul cn
  have c1 {f : V × ℝ × ℝ → ExteriorAmbient} (hf : ContDiffAt ℝ 2 f (L j₀, q₀)) : ContDiffAt ℝ 2 (fun y : (V × ℝ × ℝ) × ℝ => f y.1) ((L j₀, q₀), m₀) := ContDiffAt.comp ((L j₀, q₀), m₀) (g := f) (f := fun y : (V × ℝ × ℝ) × ℝ => y.1) hf contDiffAt_fst
  have c2 : ContDiffAt ℝ 2 (fun y : (V × ℝ × ℝ) × ℝ => y.2) ((L j₀, q₀), m₀) := contDiffAt_snd
  have c3 : ContDiffAt ℝ 2 (fun y : (V × ℝ × ℝ) × ℝ => ((𝒳 y.1, (Ω (𝒳 y.1))⁻¹ • n y.1), y.2)) ((L j₀, q₀), m₀) := ((c1 cX).prodMk (c1 csn)).prodMk c2
  have cZ : ContDiffAt ℝ 2 Z ((L j₀, q₀), m₀) := contDiffAt_fst.comp _ (ContDiffAt.comp ((L j₀, q₀), m₀) (g := β) (f := fun y : (V × ℝ × ℝ) × ℝ => ((𝒳 y.1, (Ω (𝒳 y.1))⁻¹ • n y.1), y.2)) cβ c3)
  -- the points
  have tq : Tendsto (fun j => (L j, q j)) l (𝓝 (L j₀, q₀)) := hL.prodMk_nhds hq
  have tz : Tendsto (fun j => ((L j, q j), m j (q j))) l (𝓝 ((L j₀, q₀), m₀)) := tq.prodMk_nhds h0
  have ev : ∀ᶠ j in l, auxiliaryChartGraph β (Y j) (chartNormal (Y j)) (m j) =ᶠ[𝓝 (q j)] fun p => Z ((L j, p), m j p) := by
    have a1 : ∀ᶠ j in l, ∀ᶠ p in 𝓝 (q j), Y j p = 𝒳 (L j, p) := by
      obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp loc
      obtain ⟨O, oO, qO, hO⟩ := mem_nhdsWithin.mp hB
      filter_upwards [hA, hq (oO.mem_nhds qO), hS] with j ja jq js
      exact mem_of_superset (inter_mem (oO.mem_nhds jq) js) fun p hp => sub (mk_mem_prod ja (hO hp))
    have a2 : ∀ᶠ j in l, ∀ᶠ p in 𝓝 (q j), DifferentiableAt ℝ 𝒳 (L j, p) := by
      filter_upwards [tq.eventually hd.eventually_nhds] with j hj
      exact ((Continuous.prodMk_right (L j)).tendsto (q j)).eventually hj
    filter_upwards [a1, a2] with j j1 j2
    filter_upwards [j1.eventually_nhds, j2] with p p1 p2
    have e : chartNormal (Y j) p = n (L j, p) := by
      change unitCross (fderiv ℝ (Y j) p) = _
      rw [Filter.EventuallyEq.fderiv_eq p1]
      exact congrArg unitCross (slice_fderiv (y := (L j, p)) p2)
    simp only [auxiliaryChartGraph, e, p1.self_of_nhds]
    rfl
  have dZ : ∀ᶠ y in 𝓝 ((L j₀, q₀), m₀), DifferentiableAt ℝ Z y := (cZ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have ch : ∀ᶠ j in l, HasFDerivAt (fun p => Z ((L j, p), m j p)) ((fderiv ℝ Z ((L j, q j), m j (q j))).comp ((ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod (fderiv ℝ (m j) (q j)))) (q j) := by
    filter_upwards [tz.eventually dZ, dm] with j j1 j2
    exact HasFDerivAt.comp (q j) (g := Z) (f := fun p => ((L j, p), m j p)) j1.hasFDerivAt ((hasFDerivAt_prodMk_right (L j) (q j)).prodMk j2.hasFDerivAt)
  have cd : ContinuousAt (fderiv ℝ Z) ((L j₀, q₀), m₀) := (cZ.fderiv_right (m := 1) (by norm_num)).continuousAt
  refine ⟨Z ((L j₀, q₀), m₀), (fderiv ℝ Z ((L j₀, q₀), m₀)).comp ((ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod dm₀), ?_, ?_, ?_⟩
  · exact (cZ.continuousAt.tendsto.comp tz).congr' (ev.mono fun j hj => hj.self_of_nhds.symm)
  · have t : Tendsto (fun j => (fderiv ℝ Z ((L j, q j), m j (q j))).comp ((ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod (fderiv ℝ (m j) (q j)))) l (𝓝 ((fderiv ℝ Z ((L j₀, q₀), m₀)).comp ((ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod dm₀))) := by
      have t1 : Tendsto (fun j => (ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod (fderiv ℝ (m j) (q j))) l (𝓝 ((ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod dm₀)) := by
        have pe (B : ℝ × ℝ →L[ℝ] ℝ) : (ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod B = (ContinuousLinearMap.inl ℝ (V × ℝ × ℝ) ℝ).comp (ContinuousLinearMap.inr ℝ V (ℝ × ℝ)) + (ContinuousLinearMap.inr ℝ (V × ℝ × ℝ) ℝ).comp B := by
          ext <;> simp
        have c : Continuous fun B : ℝ × ℝ →L[ℝ] ℝ => (ContinuousLinearMap.inl ℝ (V × ℝ × ℝ) ℝ).comp (ContinuousLinearMap.inr ℝ V (ℝ × ℝ)) + (ContinuousLinearMap.inr ℝ (V × ℝ × ℝ) ℝ).comp B := continuous_const.add (continuous_const.clm_comp continuous_id)
        simp only [pe]
        exact (c.tendsto dm₀).comp h1
      have t2 : Tendsto (fun j => fderiv ℝ Z ((L j, q j), m j (q j))) l (𝓝 (fderiv ℝ Z ((L j₀, q₀), m₀))) := cd.tendsto.comp tz
      have bc : Continuous fun p : ((V × ℝ × ℝ) × ℝ →L[ℝ] ExteriorAmbient) × (ℝ × ℝ →L[ℝ] (V × ℝ × ℝ) × ℝ) => p.1.comp p.2 := isBoundedBilinearMap_comp.continuous
      exact (bc.tendsto (fderiv ℝ Z ((L j₀, q₀), m₀), (ContinuousLinearMap.inr ℝ V (ℝ × ℝ)).prod dm₀)).comp (t2.prodMk_nhds t1)
    exact t.congr' ((ev.and ch).mono fun j hj => (hj.1.fderiv_eq.trans hj.2.fderiv).symm)
  · exact (ev.and ch).mono fun j hj => hj.2.differentiableAt.congr_of_eventuallyEq hj.1


end Steklov.Realization.Analytic
