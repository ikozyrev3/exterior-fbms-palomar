module

public import SteklovLean.Realization.Analytic.BrokenDataConvergence
public import SteklovLean.Realization.Analytic.BrokenExponent
public import SteklovLean.Realization.Analytic.ProjectedReading

@[expose] public section

/-! **Data of two exponents that agree at the inner points are the same functions.** `ReadsCurvature.sub_projected`: the difference of the curvature maps at a height and at a solution reads the projected equation. `SameHeights.sameSources`: for one height in two exponents these data are the same functions on all pieces. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets Filter Nonlinear Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
local instance localInstance_2a89718c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

/-- **A source is continuous up to the boundary of the sheet.** -/
theorem SheetOperatorData.Admissible.source_tendsto {O : SheetOperatorData} {C Λ0 K r1 Kκ : ℝ} (h : O.Admissible C Λ0 K r1 Kκ) (q : O.src.Space) {p : ℝ × ℝ} (hp : filledDoublingA O.T.d ≤ p.1)
    (hp' : ∀ j, sheetHole O.R O.T.tF j ≤ holeDist (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) p) :
    Tendsto (fun p' => O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p')) (𝓝[openSheet (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF)] p) (𝓝 (O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p))) := by
  have hP : sheetJetPoint (filledDoublingA O.T.d) p ∈ sheetClosedDomain O.src.τ O.src.c O.src.Sh := fun j => (hp' j).trans_eq (centreDist_sheetJetPoint _ _ hp).symm
  have hρ : 0 < O.src.ρ (sheetJetPoint (filledDoublingA O.T.d) p) :=
    div_pos (h.scale_pos hP) (filledDoublingScale_pos_all O.T.pole.le O.T.le_half _)
  set P := sheetJetPoint (filledDoublingA O.T.d) p
  have hd : Tendsto (fun p' => dist P (sheetJetPoint (filledDoublingA O.T.d) p')) (𝓝 p) (𝓝 0) := by
    have := (continuous_const.dist (continuous_sheetJetPoint (filledDoublingA O.T.d)) (f := fun _ => P)).tendsto p
    rwa [dist_self] at this
  have hlim : Tendsto (fun p' => ‖q‖ * Real.exp (-O.src.δ * P.1.val) *
      (dist P (sheetJetPoint (filledDoublingA O.T.d) p') / O.src.ρ P) ^ (O.α : ℝ)) (𝓝 p) (𝓝 0) := by
    have h1 := ((hd.div_const (O.src.ρ P)).rpow_const (p := (O.α : ℝ)) (Or.inr h.α_pos.le)).const_mul (‖q‖ * Real.exp (-O.src.δ * P.1.val))
    rwa [zero_div, Real.zero_rpow h.α_pos.ne', mul_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hd.eventually (gt_mem_nhds (mul_pos h.c0_pos hρ)))] with p' h1 h2
  rw [norm_sub_rev]
  exact (O.src.bound_norm q).holder P (sheetJetPoint (filledDoublingA O.T.d) p') hP (SheetOperatorData.mem_domain (O := O) ⟨h1.1.le, fun j => (h1.2 j).le⟩) h2.le

section
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ} {G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)}
  {R : ℝ} {hR : 0 < R} {α β : ℝ≥0} {δ δ' c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {hβ1 : (β : ℝ) ≤ 1}
  {flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient}

/-- Data that agree at the inner points of all pieces are the same functions. -/
theorem sameSources_of_points {C Λ0 C' Λ0' : ℝ} {K r1 Kκ K' r1' Kκ' : I → ℝ} (adm : ∀ i, (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i))
    (adm' : ∀ i, (sheetOperatorData T hR β δ' c0 𝔯 h𝔯 i).Admissible C' Λ0' (K' i) (r1' i) (Kκ' i)) (hSF : ∀ e, 0 < SF e) (hSH : ∀ e, 0 < SH e) {y : BrokenData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 SF SH} {v : BrokenData T hR β δ' c0 𝔯 h𝔯 SF SH}
    (nF : ∀ e, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, values (y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) = values (v.1.1 e) (p, (φ : AddCircle (2 * Real.pi))))
    (nH : ∀ e, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → values (y.1.2.2.1 e) p = values (v.1.2.2.1 e) p)
    (sh : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) =
      (sheetOperatorData T hR β δ' c0 𝔯 h𝔯 i).src.toFun (v.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p)) : SameSources y v := by
  refine ⟨fun e => ?_, fun e => ?_, fun i P hP => ?_⟩
  · refine congrFun ((values (y.1.1 e)).continuous.ext_on (dense_full_points hSF e) (values (v.1.1 e)).continuous ?_)
    rintro ⟨p, φ⟩ hp
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φ
    exact nF e p hp φ
  · exact congrFun ((values (y.1.2.2.1 e)).continuous.ext_on (dense_half_points hSH e) (values (v.1.2.2.1 e)).continuous fun p hp => nH e p hp.1 hp.2)
  · obtain ⟨p, -, hp, -, rfl, -⟩ := exists_lifts P P
    have hp' (j) : sheetHole R (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p := by
      rw [← centreDist_sheetJetPoint _ _ hp]
      exact hP j
    have : (𝓝[openSheet (filledDoublingA (T i).d) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF)] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_openSheet (adm' i).pieces hp hp')
    have a := (adm i).source_tendsto (y.2.1 i) hp hp'
    have b := (adm' i).source_tendsto (v.2.1 i) hp hp'
    refine tendsto_nhds_unique (a.congr' ?_) b
    filter_upwards [self_mem_nhdsWithin] with p' h1
    exact sh i p' h1.1 ⟨h1.1.le, h1.2⟩

/-- **The difference of the curvature maps at `u` and at a solution `x`** reads the projected equation at `u`. -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.ReadsCurvature.sub_projected {G : SurfaceCharts EF EH I T} {u x : BrokenHeights hF hH T hR α δ} {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow u y)
    (h' : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x y') (sol : G.Projected flow hF hH hR δ χ hα1 𝔯 x) : G.ReadsEquation flow hF hH χ hα1 u (y - y') := by
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p h1 h2 => ?_, ?_, ?_⟩
  · have a : values (y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) + values (articleBrokenFullCoreProfileCLM χ α hα1 (u.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) = _ := h.neckF e p hp φ
    have b : values (y'.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) + values (articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) = _ := h'.neckF e p hp φ
    have c := sol.neckF e p hp φ
    change values (y.1.1 e) _ - values (y'.1.1 e) _ = _
    linarith
  · have a : values (y.1.2.2.1 e) p + values (articleBrokenHalfCoreProfileCLM χ α hα1 (u.1.2.2.2 e)) p = _ := h.neckH e p hp hφ
    have b : values (y'.1.2.2.1 e) p + values (articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p = _ := h'.neckH e p hp hφ
    have c := sol.neckH e p hp hφ
    change values (y.1.2.2.1 e) _ - values (y'.1.2.2.1 e) _ = _
    linarith
  · have a := h.sheet i p h1 h2
    have b := h'.sheet i p h1 h2
    have c := sol.sheet i p h1 h2
    have e : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i - y'.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) = (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) - (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y'.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) := by
      simp [map_sub]
    refine e.trans ?_
    rw [a, b]
    change 𝔯 i _ ^ 2 * (chartCurvature flow (G.X i) 1 ((SheetHeightData.mk (T i) R hR α δ).toFun (u.2 i)) p - _) - 𝔯 i _ ^ 2 * (chartCurvature flow (G.X i) 1 ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)) p - _) = _
    linear_combination -c
  · exact (congrArg₂ (· - ·) h.gaugeF (h'.gaugeF.trans (funext sol.gaugeF))).trans (sub_zero _)
  · exact (congrArg₂ (· - ·) h.gaugeH (h'.gaugeH.trans (funext sol.gaugeH))).trans (sub_zero _)

/-- **One height in two exponents gives the same data.** -/
theorem SameHeights.sameSources {C Λ0 C' Λ0' : ℝ} {K r1 Kκ K' r1' Kκ' : I → ℝ} (adm : ∀ i, (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i))
    (adm' : ∀ i, (sheetOperatorData T hR β δ' c0 𝔯 h𝔯 i).Admissible C' Λ0' (K' i) (r1' i) (Kκ' i)) {G : SurfaceCharts EF EH I T} {x : BrokenHeights hF hH (reradius T κ' G') hR α δ} {u : BrokenHeights hF hH T hR β δ'} (h : SameHeights x u)
    {r : BrokenData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 SF SH} {r' : BrokenData T hR β δ' c0 𝔯 h𝔯 SF SH} (hr : (G.reradius κ' G').ReadsEquation flow hF hH χ hα1 x r) (hr' : G.ReadsEquation flow hF hH χ hβ1 u r') : SameSources r r' := by
  refine sameSources_of_points adm adm' (fun e => neckDN_pos (hF e)) (fun e => neckDN_pos (hH e)) (fun e p hp φ => ?_) (fun e p hp hφ => ?_) fun i p h1 h2 => ?_
  · have a := hr.neckF e p hp φ
    have b := hr'.neckF e p hp φ
    have d : values (articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) = values (articleBrokenFullCoreProfileCLM χ β hβ1 (u.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) := by
      rw [articleBrokenFullCoreProfileCLM_values, articleBrokenFullCoreProfileCLM_values, h.zF]
    have c := congrArg (fun w => chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) w (p.1, φ)) (congrFun (h.neckF e) 0)
    exact a.trans ((congrArg₂ (· - ·) c d).trans b.symm)
  · have a := hr.neckH e p hp hφ
    have b := hr'.neckH e p hp hφ
    have d : values (articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p = values (articleBrokenHalfCoreProfileCLM χ β hβ1 (u.1.2.2.2 e)) p :=
      (halfProfile_eq (congrFun h.zH e) p).symm
    have c := congrArg (fun w => chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) w (p.1.1, p.2.1)) (congrFun (h.neckH e) 0)
    exact a.trans ((congrArg₂ (· - ·) c d).trans b.symm)
  · have a := hr.sheet i p h1 h2
    have b := hr'.sheet i p h1 h2
    have c := congrArg (fun w => 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartCurvature flow (G.X i) 1 w p) (h.sheet i)
    exact a.trans (c.trans b.symm)
end


end Steklov.Realization.Analytic
