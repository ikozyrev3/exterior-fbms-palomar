module

public import SteklovLean.Realization.Nonlinear.CurvatureMap

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:projected, the fixed point.** `quadratic_solve`: an isomorphism plus a quadratic remainder takes a small value exactly once in the ball. `SurfaceCharts.solve_curvature`: the same for the curvature map of a glued surface. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_e3ef3f68_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **Existence and uniqueness for `L x + f x = Y`** in the ball of radius `ρ`. -/
theorem quadratic_solve {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃L[ℝ] B) {k K r ρ : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) (hL : ∀ y, ‖L.symm y‖ ≤ k * ‖y‖)
    {f : A → B} (f0 : f 0 = 0) (hf : QuadraticMap r K f) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) (sm : 4 * k * K * ρ ≤ 1) {Y : B} (hY : 2 * k * ‖Y‖ ≤ ρ) : ∃! x, ‖x‖ ≤ ρ ∧ L x + f x = Y := by
  let G : A → A := fun x => L.symm (Y - f x)
  have fix (x : A) : G x = x ↔ L x + f x = Y := by
    change L.symm (Y - f x) = x ↔ _
    rw [ContinuousLinearEquiv.symm_apply_eq, sub_eq_iff_eq_add, eq_comm]
  have lip {x y : A} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : ‖G x - G y‖ ≤ 1 / 2 * ‖x - y‖ := by
    have e : G x - G y = L.symm (f y - f x) := by change L.symm _ - L.symm _ = _; rw [← map_sub]; congr 1; abel
    rw [e]
    have q := hf y x (hy.trans hr) (hx.trans hr)
    rw [norm_sub_rev y x] at q
    have q2 : K * (‖y‖ + ‖x‖) * ‖x - y‖ ≤ K * (2 * ρ) * ‖x - y‖ := by gcongr; linarith
    have q3 : ‖f y - f x‖ ≤ K * (2 * ρ) * ‖x - y‖ := le_trans (q.trans_eq (by ring)) q2
    calc _ ≤ k * (K * (2 * ρ) * ‖x - y‖) := (hL _).trans (mul_le_mul_of_nonneg_left q3 hk)
      _ = (4 * k * K * ρ) / 2 * ‖x - y‖ := by ring
      _ ≤ _ := by gcongr
  have maps {x : A} (hx : ‖x‖ ≤ ρ) : ‖G x‖ ≤ ρ := by
    have a : ‖G 0‖ ≤ ρ / 2 := by change ‖L.symm (Y - f 0)‖ ≤ _; rw [f0, sub_zero]; linarith [hL Y]
    have b := lip hx (show ‖(0 : A)‖ ≤ ρ by rwa [norm_zero])
    rw [sub_zero] at b
    have c := norm_add_le (G x - G 0) (G 0)
    rw [sub_add_cancel] at c
    linarith
  let S : Set A := closedBall 0 ρ
  have mS : MapsTo G S S := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢; exact maps hx
  have con : ContractingWith (1 / 2 : ℝ≥0) (mS.restrict G S S) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := lip (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp y.2)
    simpa [Subtype.dist_eq, dist_eq_norm] using this
  obtain ⟨x, hx, h1, -⟩ := con.exists_fixedPoint' (isClosed_closedBall.isComplete) mS (mem_closedBall_self hρ) (edist_ne_top _ _)
  have nx : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  refine ⟨x, ⟨nx, (fix x).mp h1⟩, fun y ⟨hy, ey⟩ => ?_⟩
  have h2 := (fix y).mpr ey
  have l := lip hy nx
  rw [h2, show G x = x from h1] at l
  have : ‖y - x‖ = 0 := le_antisymm (by linarith [norm_nonneg (y - x)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- `Y` is `-H_F(0)`, the initial error with the opposite sign, piece by piece; its gauges and jumps vanish. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.ReadsInitial (G : SurfaceCharts EF EH I T) (flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient) (Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) : Prop where
  neckF : ∀ e, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, values (Y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) = -chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) (fun _ => 0) (p.1, φ)
  neckH : ∀ e, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → values (Y.1.2.2.1 e) p = -chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)
  sheet : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p →
    (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (Y.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) = -(𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartCurvature flow (G.X i) 1 (fun _ => 0) p)
  gaugeF : Y.1.2.1 = 0
  gaugeH : Y.1.2.2.2 = 0
  jumps : Y.2.2 = 0

/-- **`x = (u, z)` solves the projected equation**: `H_F(u) = Ψ z` piece by piece, `Λ u = 0`, and the values and the conormal derivatives of `u` agree at the cuts. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.Projected (G : SurfaceCharts EF EH I T) (flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient)
    (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (hR : 0 < R) (δ : ℝ) (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ) (x : BrokenHeights hF hH T hR α δ) : Prop where
  neckF : ∀ e, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) (heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0) (p.1, φ) =
    values (articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi)))
  neckH : ∀ e, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0) (p.1.1, p.2.1) =
    values (articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p
  sheet : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartCurvature flow (G.X i) 1 ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)) p = 0
  gaugeF : ∀ e, fullGaugeCLM (neckDN_pos (hF e)) (x.1.1 e) = 0
  gaugeH : ∀ e, halfGaugeCLM (neckDN_pos (hH e)) (x.1.2.2.1 e) = 0

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem projected_of_reads (G : SurfaceCharts EF EH I T) {flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient} {x : BrokenHeights hF hH T hR α δ} {Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (h : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x Y) (hY : G.ReadsInitial flow Y) : G.Projected flow hF hH hR δ χ hα1 𝔯 x := by
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p h1 h2 => ?_, fun e => ?_, fun e => ?_⟩
  · have a : values (Y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) + values (articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) = _ := h.neckF e p hp φ
    have b := hY.neckF e p hp φ
    linarith
  · have a : values (Y.1.2.2.1 e) p + values (articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p = _ := h.neckH e p hp hφ
    have b := hY.neckH e p hp hφ
    linarith
  · have a := (hY.sheet i p h1 h2).symm.trans (h.sheet i p h1 h2)
    rw [mul_sub] at a
    change 𝔯 i _ ^ 2 * chartCurvature flow (G.X i) 1 ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).toFun (x.2 i)) p = 0
    linarith
  · exact (congrFun h.gaugeF e).symm.trans (congrFun hY.gaugeF e)
  · exact (congrFun h.gaugeH e).symm.trans (congrFun hY.gaugeH e)

theorem dense_open_interval {a b : ℝ} (h : a < b) : Dense {t : Icc a b | t.val ∈ Ioo a b} := by
  intro t
  rw [closure_subtype]
  have e : ((↑) : Icc a b → ℝ) '' {t : Icc a b | t.val ∈ Ioo a b} = Ioo a b := by
    ext s
    exact ⟨fun ⟨t, h, e⟩ => e ▸ h, fun h => ⟨⟨s, Ioo_subset_Icc_self h⟩, h, rfl⟩⟩
  rw [e, closure_Ioo h.ne]
  exact t.2

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The data are determined by their values on the open pieces**, the gauges and the jumps. -/
theorem data_ext {C Λ0 : ℝ} {K r1 Kκ : I → ℝ} (adm : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) (hSF : ∀ e, 0 < SF e) (hSH : ∀ e, 0 < SH e) {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (nF : ∀ e, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, values (y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) = values (y'.1.1 e) (p, (φ : AddCircle (2 * Real.pi))))
    (nH : ∀ e, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → values (y.1.2.2.1 e) p = values (y'.1.2.2.1 e) p)
    (sh : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) = (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y'.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p))
    (gF : y.1.2.1 = y'.1.2.1) (gH : y.1.2.2.2 = y'.1.2.2.2) (j : y.2.2 = y'.2.2) : y = y' := by
  have hp := Real.pi_pos
  refine Prod.ext (Prod.ext (funext fun e => ?_) (Prod.ext gF (Prod.ext (funext fun e => ?_) gH))) (Prod.ext (funext fun i => ?_) j)
  · refine source_ext_interior (hSF e) fun t ht x => ?_
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact nF e t (abs_lt.mpr ht) φ
  · have d : Dense ({t : Icc (-SH e) (SH e) | t.val ∈ Ioo (-SH e) (SH e)} ×ˢ {t : NeckHalfAngle | t.val ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}) :=
      (dense_open_interval (by linarith [hSH e])).prod (dense_open_interval (by linarith))
    exact Holder.source_ext fun p => congrFun ((values (y.1.2.2.1 e)).continuous.ext_on d (values (y'.1.2.2.1 e)).continuous fun p hp => nH e p (abs_lt.mpr hp.1) (abs_lt.mpr hp.2)) p
  · exact SheetOperatorData.source_ext (adm i) (sh i)

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- Conversely, the curvature map takes the value `-H_F(0)` at a solution. -/
theorem reads_of_projected (G : SurfaceCharts EF EH I T) {flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}
    (adm : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {x : BrokenHeights hF hH T hR α δ} {y Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (h : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x y) (hY : G.ReadsInitial flow Y) (hx : G.Projected flow hF hH hR δ χ hα1 𝔯 x) (j : y.2.2 = 0) : y = Y := by
  refine data_ext adm (fun e => neckDN_pos (hF e)) (fun e => neckDN_pos (hH e)) (fun e p hp φ => ?_) (fun e p hp hφ => ?_) (fun i p o1 o2 => ?_) ?_ ?_ ?_
  · have a : values (y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) + values (articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) = _ := h.neckF e p hp φ
    have b := hx.neckF e p hp φ
    have c := hY.neckF e p hp φ
    linarith
  · have a : values (y.1.2.2.1 e) p + values (articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p = _ := h.neckH e p hp hφ
    have b := hx.neckH e p hp hφ
    have c := hY.neckH e p hp hφ
    linarith
  · refine (h.sheet i p o1 o2).trans ((mul_sub _ _ _).trans (Eq.trans ?_ (hY.sheet i p o1 o2).symm))
    exact (congrArg (· - _) (hx.sheet i p o1 o2)).trans (zero_sub _)
  · exact h.gaugeF.trans ((funext hx.gaugeF).trans hY.gaugeF.symm)
  · exact h.gaugeH.trans ((funext hx.gaugeH).trans hY.gaugeH.symm)
  · exact j.trans hY.jumps.symm

/-- **prop:projected on one surface, with two radii**: there is a solution in the ball of radius `ρ`, and it is the only one in the larger ball of radius `ρ₁`. The existence is a consequence of the operator, the remainder and the initial error. `D` are the differences of the surface, the last component of an image are the jumps at the cuts. -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.solve_curvature_two (G : SurfaceCharts EF EH I T) {flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient} {ε b r K ρ ρ₁ : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    {C Λ0 : ℝ} {K' r1 Kκ : I → ℝ} (adm : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K' i) (r1 i) (Kκ i))
    (h : G.HasCurvatureMap hF hH hR δ c0 𝔯 h𝔯 χ hα1 eF eH flow ε b r K) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ ρ₁) (hr : ρ₁ ≤ r) (sm : 8 * b * K * ρ₁ ≤ 1) {Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hY : G.ReadsInitial flow Y) (nY : 4 * b * ‖Y‖ ≤ ρ) :
    ∃ D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯, D.Reads hα1 G ∧ ∃ x : BrokenHeights hF hH T hR α δ, (‖x‖ ≤ ρ ∧ G.Projected flow hF hH hR δ χ hα1 𝔯 x ∧ ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x y ∧ y.2.2 = 0) ∧
      ∀ x' : BrokenHeights hF hH T hR α δ, (‖x'‖ ≤ ρ₁ ∧ G.Projected flow hF hH hR δ χ hα1 𝔯 x' ∧ ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x' y ∧ y.2.2 = 0) → x' = x := by
  obtain ⟨D, 𝒜, N, f, -, rd, im, inv, rN, jN, eN, f0, q, -⟩ := h
  have cB := completeSpace_brokenData SF SH T hR α δ c0 𝔯 h𝔯
  have cA : CompleteSpace (BrokenHeights hF hH T hR α δ) := (completeSpace_congr (e := 𝒜.toEquiv) 𝒜.isUniformEmbedding).mpr cB
  have k0 : 0 ≤ 2 * b := by positivity
  have k1' : 4 * (2 * b) * K * ρ₁ ≤ 1 := by linarith
  have k1 : 4 * (2 * b) * K * ρ ≤ 1 := (mul_le_mul_of_nonneg_left hρ₁ (by positivity)).trans k1'
  have k2 : 2 * (2 * b) * ‖Y‖ ≤ ρ := by linarith
  obtain ⟨x, ⟨nx, ex⟩, -⟩ := quadratic_solve 𝒜 k0 hK inv f0 q hρ (hρ₁.trans hr) k1 k2
  have un₁ := quadratic_solve 𝒜 k0 hK inv f0 q (hρ.trans hρ₁) hr k1' (k2.trans hρ₁)
  have e : N x = Y := (eN x).trans ex
  have r1 : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x Y := Eq.mp (congrArg (fun q => G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x q) e) (rN x ((nx.trans hρ₁).trans hr))
  have j1 : (𝒜 x).2.2 = 0 := (jN x ((nx.trans hρ₁).trans hr)).symm.trans ((congrArg (fun q => q.2.2) e).trans hY.jumps)
  refine ⟨D, rd, x, ⟨nx, projected_of_reads G r1 hY, 𝒜 x, (im x _).mpr rfl, j1⟩, fun x' hx' => ?_⟩
  obtain ⟨h1, h2, y', h3, h4⟩ := hx'
  have e' : 𝒜 x' = y' := (im x' y').mp h3
  have j2 : (N x').2.2 = 0 := (jN x' (h1.trans hr)).trans ((congrArg (fun q => q.2.2) e').trans h4)
  exact un₁.unique ⟨h1, (eN x').symm.trans (reads_of_projected G adm (rN x' (h1.trans hr)) hY h2 j2)⟩ ⟨nx.trans hρ₁, ex⟩


end Steklov.Realization.Nonlinear
