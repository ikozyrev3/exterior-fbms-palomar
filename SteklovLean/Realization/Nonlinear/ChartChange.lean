module

public import SteklovLean.Realization.Analytic.ReparametrizedPatch
public import SteklovLean.Realization.Nonlinear.PatchCurvature

@[expose] public section

/-! **The mean curvature, the operator and the nonlinear remainder do not depend on the chart**, for lem:nonlinear. For a change of coordinates `ψ` of positive Jacobian the mean curvature of `Y ∘ ψ` is that of
`Y` (`mean_comp`). The operator is the derivative of the mean curvature of the auxiliary graphs, so it has the same property (`conjJacobi_comp`). -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The change of the jet of a chart under a change of coordinates with the differential `(p, q; s, t)` leaves `mean` unchanged. -/
theorem mean_change {a b : Entry → ℝ} {p q s t : ℝ} {c c' : Fin 3 → ℝ} (h0 : ∀ k, b (.inl (k, 0)) = p * a (.inl (k, 0)) + q * a (.inl (k, 1)))
    (h1 : ∀ k, b (.inl (k, 1)) = s * a (.inl (k, 0)) + t * a (.inl (k, 1)))
    (h2 : ∀ k, b (.inl (k, 2)) = p ^ 2 * a (.inl (k, 2)) + 2 * (p * q) * a (.inl (k, 3)) + q ^ 2 * a (.inl (k, 4)) + (c 0 * a (.inl (k, 0)) + c' 0 * a (.inl (k, 1))))
    (h3 : ∀ k, b (.inl (k, 3)) = p * s * a (.inl (k, 2)) + (p * t + q * s) * a (.inl (k, 3)) + q * t * a (.inl (k, 4)) + (c 1 * a (.inl (k, 0)) + c' 1 * a (.inl (k, 1))))
    (h4 : ∀ k, b (.inl (k, 4)) = s ^ 2 * a (.inl (k, 2)) + 2 * (s * t) * a (.inl (k, 3)) + t ^ 2 * a (.inl (k, 4)) + (c 2 * a (.inl (k, 0)) + c' 2 * a (.inl (k, 1))))
    (hJ : 0 < p * t - q * s) (hg : 0 < gdet a) : mean b = mean a := by
  have t2 : trip b 2 = (p * t - q * s) * (p ^ 2 * trip a 2 + 2 * (p * q) * trip a 3 + q ^ 2 * trip a 4) := by simp only [trip, h0, h1, h2]; ring
  have t3 : trip b 3 = (p * t - q * s) * (p * s * trip a 2 + (p * t + q * s) * trip a 3 + q * t * trip a 4) := by simp only [trip, h0, h1, h3]; ring
  have t4 : trip b 4 = (p * t - q * s) * (s ^ 2 * trip a 2 + 2 * (s * t) * trip a 3 + t ^ 2 * trip a 4) := by simp only [trip, h0, h1, h4]; ring
  have d00 : dot b 0 0 = p ^ 2 * dot a 0 0 + 2 * (p * q) * dot a 0 1 + q ^ 2 * dot a 1 1 := by simp only [dot, h0]; ring
  have d01 : dot b 0 1 = p * s * dot a 0 0 + (p * t + q * s) * dot a 0 1 + q * t * dot a 1 1 := by simp only [dot, h0, h1]; ring
  have d11 : dot b 1 1 = s ^ 2 * dot a 0 0 + 2 * (s * t) * dot a 0 1 + t ^ 2 * dot a 1 1 := by simp only [dot, h1]; ring
  have g : gdet b = (p * t - q * s) ^ 2 * gdet a := by simp only [gdet, d00, d01, d11]; ring
  have r : √(gdet b) = (p * t - q * s) * √(gdet a) := by rw [g, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ.le]
  have sq := Real.sqrt_pos.mpr hg
  have m (a : Entry → ℝ) : mean a = (dot a 1 1 * trip a 2 - 2 * (dot a 0 1 * trip a 3) + dot a 0 0 * trip a 4) * ((gdet a)⁻¹ * (√(gdet a))⁻¹) := by
    simp only [mean, i11, i12, i22, sff]; ring
  have n : dot b 1 1 * trip b 2 - 2 * (dot b 0 1 * trip b 3) + dot b 0 0 * trip b 4 =
      (p * t - q * s) ^ 3 * (dot a 1 1 * trip a 2 - 2 * (dot a 0 1 * trip a 3) + dot a 0 0 * trip a 4) := by
    simp only [t2, t3, t4, d00, d01, d11]; ring
  rw [m b, m a, n, r, g]
  have J0 := hJ.ne'
  generalize p * t - q * s = J at J0
  field_simp

/-- **The mean curvature does not depend on the chart.** -/
theorem mean_comp {Y : ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hY : ContDiffAt ℝ 2 Y (ψ v)) (hψ : ContDiffAt ℝ 2 ψ v) (hJ : 0 < planeJac ψ v)
    (hg : 0 < gdet (surfaceEntries Y (ψ v))) : mean (surfaceEntries (fun v => Y (ψ v)) v) = mean (surfaceEntries Y (ψ v)) := by
  have hE : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) := ContDiffAt.comp (0, ψ v) (g := Y) hY contDiffAt_snd
  have j := vjet_comp (E := fun q : ℝ × (ℝ × ℝ) => Y q.2) (κ := 0) hE hψ
  have d1 : ∀ᶠ y in 𝓝 (0, ψ v), fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Y q.2) y = (fderiv ℝ Y y.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
    have := (continuousAt_snd (p := ((0 : ℝ), ψ v))).eventually (eventually_hasFDerivAt hY)
    exact this.mono fun y hy => (hy.comp y hasFDerivAt_snd).fderiv
  have L (w : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, w) = fderiv ℝ Y (ψ v) w := by rw [d1.self_of_nhds]; rfl
  have Q (w z : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, w) (0, z) = fderiv ℝ (fderiv ℝ Y) (ψ v) w z := by
    have h0 := ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h1 := h0.clm_apply (hasFDerivAt_const ((0 : ℝ), z) ((0 : ℝ), ψ v))
    have h2 := ((second_hasFDerivAt hY).clm_apply (hasFDerivAt_const z (ψ v))).comp (0, ψ v) (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), ψ v)))
    have h3 := h1.unique (h2.congr_of_eventuallyEq (d1.mono fun y hy => congrArg (fun T : ℝ × (ℝ × ℝ) →L[ℝ] ExteriorAmbient => T (0, z)) hy))
    simpa using congrArg (fun T : ℝ × (ℝ × ℝ) →L[ℝ] ExteriorAmbient => T (0, w)) h3
  have sy : fderiv ℝ (fderiv ℝ Y) (ψ v) (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ Y) (ψ v) (0, 1) (1, 0) := (hY.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have b (w : ℝ × ℝ) : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have L' (w : ℝ × ℝ) : fderiv ℝ Y (ψ v) w = w.1 • fderiv ℝ Y (ψ v) (1, 0) + w.2 • fderiv ℝ Y (ψ v) (0, 1) := by
    conv_lhs => rw [b w]
    rw [map_add, map_smul, map_smul]
  have Q' (w z : ℝ × ℝ) : fderiv ℝ (fderiv ℝ Y) (ψ v) w z = (w.1 * z.1) • fderiv ℝ (fderiv ℝ Y) (ψ v) (1, 0) (1, 0) + (w.1 * z.2 + w.2 * z.1) • fderiv ℝ (fderiv ℝ Y) (ψ v) (0, 1) (1, 0) +
      (w.2 * z.2) • fderiv ℝ (fderiv ℝ Y) (ψ v) (0, 1) (0, 1) := by
    conv_lhs => rw [b w, b z]
    simp only [map_add, map_smul, add_apply, smul_apply, sy]
    module
  have e (k : Fin 3) (m : Fin 6) : jetOf (fun v => Y (ψ v)) k m v = compJet (fun q : ℝ × (ℝ × ℝ) => Y q.2) 0 (vjet ψ v) m k := by rw [jetOf_eq_vjet, j]
  have a0 (k) : surfaceEntries Y (ψ v) (.inl (k, 0)) = fderiv ℝ Y (ψ v) (1, 0) k := rfl
  have a1 (k) : surfaceEntries Y (ψ v) (.inl (k, 1)) = fderiv ℝ Y (ψ v) (0, 1) k := rfl
  have a2 (k) : surfaceEntries Y (ψ v) (.inl (k, 2)) = fderiv ℝ (fderiv ℝ Y) (ψ v) (1, 0) (1, 0) k := rfl
  have a3 (k) : surfaceEntries Y (ψ v) (.inl (k, 3)) = fderiv ℝ (fderiv ℝ Y) (ψ v) (0, 1) (1, 0) k := rfl
  have a4 (k) : surfaceEntries Y (ψ v) (.inl (k, 4)) = fderiv ℝ (fderiv ℝ Y) (ψ v) (0, 1) (0, 1) k := rfl
  refine mean_change (p := (fderiv ℝ ψ v (1, 0)).1) (q := (fderiv ℝ ψ v (1, 0)).2) (s := (fderiv ℝ ψ v (0, 1)).1) (t := (fderiv ℝ ψ v (0, 1)).2)
    (c := ![(vjet ψ v 3).1, (vjet ψ v 4).1, (vjet ψ v 5).1]) (c' := ![(vjet ψ v 3).2, (vjet ψ v 4).2, (vjet ψ v 5).2])
    (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) hJ hg
  · refine (e k 1).trans ?_
    change (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, fderiv ℝ ψ v (1, 0))) k = _
    rw [L, L']; rfl
  · refine (e k 2).trans ?_
    change (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, fderiv ℝ ψ v (0, 1))) k = _
    rw [L, L']; rfl
  · refine (e k 3).trans ?_
    change (fderiv ℝ (fderiv ℝ fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, fderiv ℝ ψ v (1, 0)) (0, fderiv ℝ ψ v (1, 0)) + fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, vjet ψ v 3)) k = _
    rw [L, Q, L', Q', a0, a1, a2, a3, a4]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring
  · refine (e k 4).trans ?_
    change (fderiv ℝ (fderiv ℝ fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, fderiv ℝ ψ v (0, 1)) (0, fderiv ℝ ψ v (1, 0)) + fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, vjet ψ v 4)) k = _
    rw [L, Q, L', Q', a0, a1, a2, a3, a4]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring
  · refine (e k 5).trans ?_
    change (fderiv ℝ (fderiv ℝ fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, fderiv ℝ ψ v (0, 1)) (0, fderiv ℝ ψ v (0, 1)) + fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Y q.2) (0, ψ v) (0, vjet ψ v 5)) k = _
    rw [L, Q, L', Q', a0, a1, a2, a3, a4]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring

/-- The vector product of the partial derivatives in new coordinates. -/
theorem crossOf_comp {X : ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : DifferentiableAt ℝ X (ψ v)) (hψ : DifferentiableAt ℝ ψ v) :
    crossOf (fderiv ℝ (fun v => X (ψ v)) v) = planeJac ψ v • crossOf (fderiv ℝ X (ψ v)) := by
  have h : fderiv ℝ (fun v => X (ψ v)) v = (fderiv ℝ X (ψ v)).comp (fderiv ℝ ψ v) := (hX.hasFDerivAt.comp v hψ.hasFDerivAt).fderiv
  have e (x : ℝ × ℝ) : fderiv ℝ (fun v => X (ψ v)) v x = (fderiv ℝ ψ v x).1 • fderiv ℝ X (ψ v) (1, 0) + (fderiv ℝ ψ v x).2 • fderiv ℝ X (ψ v) (0, 1) := by
    rw [h, ContinuousLinearMap.comp_apply, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  ext i
  fin_cases i <;> simp [crossOf, articleAmbientCross, cross_apply, e, planeJac] <;> ring

/-- The unit normal in new coordinates. -/
theorem chartNormal_comp {X : ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : DifferentiableAt ℝ X (ψ v)) (hψ : DifferentiableAt ℝ ψ v) (hJ : 0 < planeJac ψ v) :
    chartNormal (fun v => X (ψ v)) v = chartNormal X (ψ v) := by
  rw [chartNormal, chartNormal, unitCross, unitCross, crossOf_comp hX hψ, norm_smul, Real.norm_of_nonneg hJ.le, smul_smul]
  congr 1
  field_simp

/-- **The mean curvature of the auxiliary graphs does not depend on the chart.** -/
theorem mean_graph_comp {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {X : ℝ × ℝ → ExteriorAmbient}
    {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X (ψ v)) (inj : Function.Injective (fderiv ℝ X (ψ v))) (hψ : ContDiffAt ℝ 3 ψ v) (hJ : 0 < planeJac ψ v)
    (hV : (X (ψ v), (Ω (X (ψ v)))⁻¹ • chartNormal X (ψ v)) ∈ V) {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 u (ψ v)) (hs : u (ψ v) ∈ ball (0 : ℝ) η)
    (hg : 0 < gdet (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) (ψ v))) :
    mean (surfaceEntries (auxiliaryChartGraph β (fun v => X (ψ v)) (chartNormal fun v => X (ψ v)) fun v => u (ψ v)) v) = mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) (ψ v)) := by
  have hψ2 : ContDiffAt ℝ 2 ψ v := hψ.of_le (by norm_num)
  have hX2 : ContDiffAt ℝ 2 X (ψ v) := hX.of_le (by norm_num)
  have cJ : ContinuousAt (planeJac ψ) v := by
    have c := (hψ.fderiv_right (m := 2) (by norm_num)).continuousAt
    have c1 (w : ℝ × ℝ) : ContinuousAt (fun q => fderiv ℝ ψ q w) v := c.clm_apply continuousAt_const
    exact ((c1 _).fst.mul (c1 _).snd).sub ((c1 _).snd.mul (c1 _).fst)
  have g : auxiliaryChartGraph β (fun v => X (ψ v)) (chartNormal fun v => X (ψ v)) (fun v => u (ψ v)) =ᶠ[𝓝 v] fun v => auxiliaryChartGraph β X (chartNormal X) u (ψ v) := by
    filter_upwards [cJ.eventually (lt_mem_nhds hJ), eventually_hasFDerivAt hψ2, hψ.continuousAt.eventually (eventually_hasFDerivAt hX2)] with q q1 q2 q3
    simp only [auxiliaryChartGraph, chartNormal_comp q3.differentiableAt q2.differentiableAt q1]
  have hG : ContDiffAt ℝ 2 (auxiliaryChartGraph β X (chartNormal X) u) (ψ v) := by
    have hN := ((inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp (ψ v) hX2).smul (chartNormal_contDiffAt hX inj)
    have b : ContDiffAt ℝ 2 (fun q => (β q).1) ((X (ψ v), (Ω (X (ψ v)))⁻¹ • chartNormal X (ψ v)), u (ψ v)) :=
      contDiff_fst.contDiffAt.comp _ ((hβ.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨hV, hs⟩)).of_le (by simp))
    exact ContDiffAt.comp (ψ v) (g := fun q => (β q).1) b ((hX2.prodMk hN).prodMk hu)
  rw [← mean_comp hG hψ2 hJ hg]
  exact mean_congr fun i => jetOf_congr g i.1 i.2.succ


end Steklov.Realization.Nonlinear
