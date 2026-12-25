module

public import SteklovLean.Realization.Analytic.GluedSurface
public import SteklovLean.Realization.Nonlinear.BrokenRemainder
public import SteklovLean.Realization.Nonlinear.PlacedChart
public import SteklovLean.Realization.Nonlinear.SheetRemainder

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear, the expansion `H_F(u) = H_F(0) + 𝒜_M u + R(u)`.** `𝒜` is the operator of `SurfaceCharts.HasGluedOperator` and `R` the map of `SurfaceCharts.HasRemainder`. `SurfaceCharts.exists_curvature_map`: the sources of
`N x = 𝒜 x + R x` on the necks and on the sheets are the differences `𝔯² Ω H(M_x) - 𝔯² Ω H(M)` minus the source `Ψ z` in the waist cores, and `𝒜` is the derivative of `N` at zero. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
set_option maxHeartbeats 1600000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "⟪" x ", " y "⟫" => inner ℝ x y
local notation "W" => articleAuxiliaryRadialOmegaAmbient
local instance localInstance_72416393_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `conjJacobi_placed` without regularity of the chart: a rigid motion commutes with `fderiv`. -/
theorem conjJacobi_placed_all (Y : ℝ × ℝ → ExteriorAmbient) (p : ℝ × ℝ) (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (u : Fin 6 → ℝ) :
    conjJacobi (surfaceEntries (fun q => P + Q (Y q)) p) u = conjJacobi (entries (jetOf Y) (neckFactor P Q Y) p) u := by
  let L : ExteriorAmbient ≃L[ℝ] ExteriorAmbient := Q.toContinuousLinearEquiv
  let A : (ℝ × ℝ →L[ℝ] ExteriorAmbient) ≃L[ℝ] (ℝ × ℝ →L[ℝ] ExteriorAmbient) := (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).arrowCongr L
  have q1 : fderiv ℝ (fun q => P + Q (Y q)) = fun q => A (fderiv ℝ Y q) := by
    funext q
    rw [fderiv_const_add]
    refine (L.comp_fderiv (f := Y) (x := q)).trans ?_
    exact ContinuousLinearMap.ext fun v => rfl
  have q2 (v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q => P + Q (Y q)) p v w = Q (fderiv ℝ (fderiv ℝ Y) p v w) := by
    rw [q1]
    have := A.comp_fderiv (f := fderiv ℝ Y) (x := p)
    refine (congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ExteriorAmbient => T v w) this).trans ?_
    simp [A, L]
  have q1' (v : ℝ × ℝ) : fderiv ℝ (fun q => P + Q (Y q)) p v = Q (fderiv ℝ Y p v) := by
    rw [q1]
    simp [A, L]
  have j (m : Fin 5) : vjet (fun q => P + Q (Y q)) p m.succ = Q (vjet Y p m.succ) := by
    fin_cases m
    exacts [q1' _, q1' _, q2 _ _, q2 _ _, q2 _ _]
  have d (Z : ℝ × ℝ → ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ) (i k : Fin 5) : dot (entries (jetOf Z) w p) i k = ⟪vjet Z p i.succ, vjet Z p k.succ⟫ := by
    rw [inner_eq_sp]
    simp only [dot, entries, Sum.elim_inl, jetOf_eq_vjet, sp]
  refine conjJacobi_of_dot (a := surfaceEntries (fun q => P + Q (Y q)) p) (b := entries (jetOf Y) (neckFactor P Q Y) p) (fun i k => ?_) (fun m => ?_) u
  swap
  · simp only [surfaceEntries, entries, Sum.elim_inr]
  rw [surfaceEntries, d, d, j, j, Q.inner_map_map]

/-- **`Ω r² H(X_u)`** at the point `p` of the chart `X`: the normalized mean curvature of the auxiliary graph of `u`, `Ω` and `r` taken on the initial surface. -/
def chartCurvature (β : Phase × ℝ → Phase) (X : ℝ × ℝ → ExteriorAmbient) (r : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  W (X p) * r ^ 2 * mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) p)

theorem neckRemainder_curvature (β : Phase × ℝ → Phase) (a : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) {x : ℝ × ℝ}
    (hx : |x.1| < S) : (a * Real.cosh x.1) ^ 2 * conjJacobi (entries (jetOf Y) (neckFactor P Q Y) x) (fun m => heightJet hS U m x) + neckRemainder β a (fun q => P + Q (Y q)) hS U x =
      chartCurvature β (fun q => P + Q (Y q)) (a * Real.cosh x.1) (heightJet hS U 0) x - chartCurvature β (fun q => P + Q (Y q)) (a * Real.cosh x.1) (fun _ => 0) x := by
  have e : vjet (heightJet hS U 0) x = fun m => heightJet hS U m x := funext fun m => (heightJet_vjet hS U).2 x hx m
  rw [neckRemainder, Nonlinear.chartRemainder, conjJacobi_placed_all Y x P Q, e]
  simp only [chartCurvature]
  ring

theorem sheetRemainder_curvature (β : Phase × ℝ → Phase) (X : ℝ × ℝ → ExteriorAmbient) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    chartJacobi X u p + Nonlinear.chartRemainder β X 1 u p = chartCurvature β X 1 u p - chartCurvature β X 1 (fun _ => 0) p := by
  have e : vjet u p = fun m => smoothJet u m p := funext fun m => vjet_eq_smoothJet hu m
  rw [Nonlinear.chartRemainder, e]
  simp only [chartCurvature, chartJacobi, surfaceEntries]
  ring

/-- A map with a quadratic estimate on a ball that vanishes at zero has derivative zero there. -/
theorem QuadraticMap.hasFDerivAt_zero {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {r K : ℝ} (hr : 0 < r) {f : A → B} (h : QuadraticMap r K f) (h0 : f 0 = 0) :
    HasFDerivAt f (0 : A →L[ℝ] B) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have k : 0 < min r (c / (|K| + 1)) := lt_min hr (by positivity)
  filter_upwards [ball_mem_nhds (0 : A) k] with x hx
  rw [mem_ball_zero_iff, lt_min_iff] at hx
  have q := h x 0 hx.1.le (by rw [norm_zero]; exact hr.le)
  rw [h0, sub_zero, sub_zero, norm_zero, add_zero] at q
  rw [zero_add, h0, sub_zero, zero_apply, sub_zero]
  have b : K * ‖x‖ ≤ c := by
    calc K * ‖x‖ ≤ (|K| + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (norm_nonneg _)
      _ ≤ (|K| + 1) * (c / (|K| + 1)) := mul_le_mul_of_nonneg_left hx.2.le (by positivity)
      _ = c := mul_div_cancel₀ _ (by positivity)
  calc ‖f x‖ ≤ K * ‖x‖ * ‖x‖ := by rw [mul_assoc]; exact q
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right b (norm_nonneg _)

/-- The sum of an isomorphism and such a map has the isomorphism as derivative at zero. -/
theorem QuadraticMap.hasFDerivAt_add {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {r K : ℝ} (hr : 0 < r) {f : A → B} (h : QuadraticMap r K f) (h0 : f 0 = 0) (L : A ≃L[ℝ] B) :
    HasFDerivAt (fun x => L x + f x) (L : A →L[ℝ] B) 0 := by
  have := (L : A →L[ℝ] B).hasFDerivAt (x := 0) |>.add (h.hasFDerivAt_zero hr h0)
  rw [add_zero] at this
  exact this

theorem piece_algebra {B : Type*} [AddCommGroup B] {J P y D z : B} (h : J - P = y - D) : y + z + P = J + D + z := by
  rw [sub_eq_sub_iff_add_eq_add] at h
  calc y + z + P = y + P + z := by abel
    _ = J + D + z := by rw [h]

theorem piece_algebra' {B : Type*} [AddCommGroup B] {y D z : B} : y + z = (y - D) - -D + z := by abel

theorem snd_add_of_eq_zero {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {x y : A × B × C} (h : y.2.2 = 0) : (x + y).2.2 = x.2.2 := by
  change x.2.2 + y.2.2 = _
  rw [h, add_zero]

section
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  {T : I → ReferenceSheet} {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1)

/-- **`y` is `H_F(u) - H_F(0) - Ψ z` for `x = (u, z)`**, piece by piece on the open pieces, `H_F(u) = Ω 𝔯² H(M_u)`; on a neck `𝔯 = a cosh σ`. The remaining components of `y` on the necks are the gauges of `u`. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.ReadsCurvature (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (x : BrokenHeights hF hH T hR α δ) (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) : Prop where
  neckF : ∀ e, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ,
    values (y.1.1 e + articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) =
      chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) (heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0) (p.1, φ) -
        chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) (fun _ => 0) (p.1, φ)
  neckH : ∀ e, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 →
    values (y.1.2.2.1 e + articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p =
      chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0) (p.1.1, p.2.1) -
        chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)
  sheet : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) =
    𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * (chartCurvature flow (G.X i) 1 ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).toFun (x.2 i)) p - chartCurvature flow (G.X i) 1 (fun _ => 0) p)
  gaugeF : y.1.2.1 = fun e => fullGaugeCLM (neckDN_pos (hF e)) (x.1.1 e)
  gaugeH : y.1.2.2.2 = fun e => halfGaugeCLM (neckDN_pos (hH e)) (x.1.2.2.1 e)

variable {hF hH hR δ c0 𝔯 h𝔯 χ hα1} [Fintype EF] [Fintype EH] [Fintype I] {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- **The operator of the glued surface plus the remainder is the difference of the curvatures.** -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.readsCurvature (G : SurfaceCharts EF EH I T) {flow : Phase × ℝ → Phase} {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} (hD : D.Reads hα1 G) {x : BrokenHeights hF hH T hR α δ}
    {y z : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hy : D.IsGluedImage eF eH χ hα1 x y) (hz : G.ReadsRemainder hF hH hR δ c0 𝔯 h𝔯 flow x z) : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x (y + z) := by
  have hn := hy.neck
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p h1 h2 => ?_, ?_, ?_⟩
  · have e1 : neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 (x.1.1 e) - articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e) = y.1.1 e - D.neckF e (x.1.1 e) := congrFun (congrArg Prod.fst hn) e
    have e2 : (y + z).1.1 e + articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e) = (neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 + D.neckF e) (x.1.1 e) + z.1.1 e := piece_algebra (z := z.1.1 e) e1
    refine (congrArg (fun q => values q (p, (φ : AddCircle (2 * Real.pi)))) e2).trans ?_
    refine (congrArg₂ (· + ·) (hD.neckF e (x.1.1 e) p hp φ) (hz.neckF e p hp φ)).trans ?_
    exact neckRemainder_curvature flow (G.aF e) (G.YF e) (G.pF e) (G.qF e) _ (x.1.1 e) (x := (p.1, φ)) hp
  · have e1 : articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) α hα1 (x.1.2.2.1 e) - articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e) = y.1.2.2.1 e - D.neckH e (x.1.2.2.1 e) :=
      congrFun (congrArg (fun q => q.2.2.1) hn) e
    have e2 : (y + z).1.2.2.1 e + articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e) = (articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) α hα1 + D.neckH e) (x.1.2.2.1 e) + z.1.2.2.1 e := piece_algebra (z := z.1.2.2.1 e) e1
    refine (congrArg (fun q => values q p) e2).trans ?_
    refine (congrArg₂ (· + ·) (hD.neckH e (x.1.2.2.1 e) p hp hφ) (hz.neckH e p hp hφ)).trans ?_
    exact neckRemainder_curvature flow (G.aH e) (G.YH e) 0 (G.qH e) _ (x.1.2.2.1 e).val (x := (p.1.1, p.2.1)) hp
  · let O := sheetOperatorData T hR α δ c0 𝔯 h𝔯 i
    have cu : ContDiffAt ℝ 2 (O.toFun (x.2 i)) p := ((O.isHeight (x.2 i)).regular p h2).interior h1
    have e1 : O.src.toFun (y.2.1 i - D.sheet i (x.2 i)) (sheetJetPoint (filledDoublingA (T i).d) p) = _ := (hy.sheet i).equation p h1 h2
    have e2 := hD.sheet i (x.2 i) p h1 h2
    have e3 := hz.sheet i p h1 h2
    have e4 : (y + z).2.1 i = (y.2.1 i - D.sheet i (x.2 i)) - (-D.sheet i) (x.2 i) + z.2.1 i := piece_algebra'
    have e5 : O.src.toFun ((y + z).2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) = O.src.toFun (y.2.1 i - D.sheet i (x.2 i)) (sheetJetPoint (filledDoublingA (T i).d) p) -
        O.src.toFun ((-D.sheet i) (x.2 i)) (sheetJetPoint (filledDoublingA (T i).d) p) + O.src.toFun (z.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) := by
      rw [congrArg O.src.toFun e4, map_add, map_sub]
      rfl
    refine e5.trans ((congrArg₂ (· + ·) (congrArg₂ (· - ·) e1 e2) e3).trans ?_)
    rw [← sheetRemainder_curvature flow (G.X i) cu]
    change 𝔯 i _ ^ 2 * _ - 𝔯 i _ ^ 2 * _ + 𝔯 i _ ^ 2 * _ = _
    ring
  · have e1 : (fun e => fullGaugeCLM (neckDN_pos (hF e)) (x.1.1 e)) = y.1.2.1 - 0 := congrArg (fun q => q.2.1) hn
    exact (congrArg (y.1.2.1 + ·) hz.gaugeF).trans ((add_zero _).trans ((sub_zero _).symm.trans e1.symm))
  · have e1 : (fun e => halfGaugeCLM (neckDN_pos (hH e)) (x.1.2.2.1 e)) = y.1.2.2.2 - 0 := congrArg (fun q => q.2.2.2) hn
    exact (congrArg (y.1.2.2.2 + ·) hz.gaugeH).trans ((add_zero _).trans ((sub_zero _).symm.trans e1.symm))

variable (hF hH hR δ c0 𝔯 h𝔯 χ hα1 eF eH) in
/-- **The nonlinear problem of the surface**: the normalized operator `𝒜` (the relation `IsGluedImage` with differences `D` that are those of the surface), the remainder `f`, and the curvature map `N = 𝒜 + f`. -/
def _root_.Steklov.Realization.Analytic.SurfaceCharts.HasCurvatureMap (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (ε b r K : ℝ) : Prop :=
  ∃ (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (𝒜 : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) (N f : BrokenHeights hF hH T hR α δ → BrokenData T hR α δ c0 𝔯 h𝔯 SF SH),
    D.Small ε ∧ D.Reads hα1 G ∧ (∀ x y, D.IsGluedImage eF eH χ hα1 x y ↔ 𝒜 x = y) ∧ (∀ y, ‖𝒜.symm y‖ ≤ 2 * b * ‖y‖) ∧
    (∀ x, ‖x‖ ≤ r → G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x (N x)) ∧ (∀ x, ‖x‖ ≤ r → (N x).2.2 = (𝒜 x).2.2) ∧
    (∀ x, N x = 𝒜 x + f x) ∧ f 0 = 0 ∧ QuadraticMap r K f ∧ HasFDerivAt N (𝒜 : BrokenHeights hF hH T hR α δ →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) 0

/-- **lem:nonlinear, the expansion.** -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.exists_curvature_map (G : SurfaceCharts EF EH I T) {flow : Phase × ℝ → Phase} {ε b r K : ℝ} (hr : 0 < r) (h1 : G.HasGluedOperator hF hH hR δ c0 𝔯 h𝔯 χ hα1 eF eH ε b)
    (h2 : G.HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow r K) : G.HasCurvatureMap hF hH hR δ c0 𝔯 h𝔯 χ hα1 eF eH flow ε b r K := by
  obtain ⟨D, -, 𝒜, -, s, rd, -, im, -, -, inv⟩ := h1
  obtain ⟨f, f0, f1, f2⟩ := h2
  exact ⟨D, 𝒜, fun x => 𝒜 x + f x, f, s, rd, im, inv, fun x hx => G.readsCurvature rd ((im x _).mpr rfl) (f1 x hx), fun x hx => snd_add_of_eq_zero (f1 x hx).jumps, fun _ => rfl, f0, f2, f2.hasFDerivAt_add hr f0 𝒜⟩
end


end Steklov.Realization.Nonlinear
