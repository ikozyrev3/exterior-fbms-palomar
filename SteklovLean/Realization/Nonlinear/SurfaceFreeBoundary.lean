module

public import SteklovLean.Realization.Analytic.EdgeChain
public import SteklovLean.Realization.Nonlinear.HeightGradient
public import SteklovLean.Realization.Nonlinear.MatchedEdgeCharts

@[expose] public section

/-! **lem:nonlinear, first assertion, for a surface given by charts.** `AuxiliaryEdge flow D Y u x`: at `x` the auxiliary graph of `u` over the chart `Y` is immersed, exterior over exterior points, on the sphere over points of the sphere, and there it meets the sphere at a right angle.
`SurfaceCharts.AreEdgeCharts.free_boundary`: if the charts are charts with edge of `M` and the auxiliary graphs over `M` of height `c τ` exist, this holds in all charts for all heights of def:broken with `‖u‖ ≤ c₀ τ`; `c₀` depends only on `c` and on the constants of the charts. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Nonlinear
open Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local instance localInstance_b22dd1e2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The exact exterior free boundary of the auxiliary graph `Γ` of `u` over the chart `Y` at `x`**, for both unit normals. `Γ` is written with a `C²` extension `E` of the chart to a neighbourhood of `x`. The derivative of `Γ` in `D` is injective; over a point of the
sphere `Γ` is on the sphere, and its derivative in the direction `ν` with `dE(ν) = -E` is a positive multiple of `-Γ`. -/
def AuxiliaryEdge (flow : Phase × ℝ → Phase) (D : Set (ℝ × ℝ)) (Y : ℝ × ℝ → ExteriorAmbient) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1 → ∃ E : ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ 2 E x ∧ Y =ᶠ[𝓝[D] x] E ∧ Injective (fderiv ℝ E x) ∧
    let Γ := auxiliaryChartGraph flow E (fun z => s • unitCross (fderiv ℝ E z)) u
    ∃ G' : ℝ × ℝ →L[ℝ] ExteriorAmbient, HasFDerivWithinAt Γ G' D x ∧ Injective G' ∧ (1 < ‖Y x‖ → 1 < ‖Γ x‖) ∧
      (‖Y x‖ = 1 → ‖Γ x‖ = 1 ∧ ∃ (ν : ℝ × ℝ) (l : ℝ), fderiv ℝ E x ν = -E x ∧ 0 < l ∧ G' ν = l • -Γ x)

/-- Where one can move both ways along `w`, the chart is not on the sphere. -/
theorem EdgeChart.no_contact {M : Set ExteriorAmbient} (ext : ∀ X ∈ M, 1 ≤ ‖X‖) {D : Set (ℝ × ℝ)} {w : ℝ × ℝ} {r : ℝ} {Y : ℝ × ℝ → ExteriorAmbient} {x : ℝ × ℝ} (h : EdgeChart M D w r Y x)
    (two : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ D) : ‖Y x‖ ≠ 1 := by
  intro n
  obtain ⟨E, hE⟩ := h.extends_
  have e0 : Y x = E x := hE.eq.self_of_nhdsWithin h.mem
  rw [e0] at n
  obtain ⟨l, l0, hl⟩ := hE.radial n
  have ray : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have cr : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝[D] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, two⟩
    simpa using ray.continuousAt.tendsto
  have dE : HasDerivAt (fun t : ℝ => E (x + t • w)) (l • E x) 0 := by
    have := (show HasFDerivAt E (fderiv ℝ E x) (x + (0 : ℝ) • w) by simpa using (hE.smooth.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) ray
    rwa [hl] at this
  have dn := dE.norm_sq
  have mn : IsLocalMin (fun t : ℝ => ‖E (x + t • w)‖ ^ 2) 0 := by
    filter_upwards [cr.eventually h.into, cr.eventually hE.eq] with t a b
    rw [b] at a
    simp only [zero_smul, add_zero, n]
    nlinarith [ext _ a]
  have := mn.hasDerivAt_eq_zero dn
  simp only [zero_smul, add_zero, inner_smul_right, real_inner_self_eq_norm_sq, n] at this
  exact l0 (by linarith)

theorem EdgeChart.auxiliaryEdge {M : Set ExteriorAmbient} {τ c : ℝ} (aux : auxiliaryGraphs M τ c) (hc : 0 ≤ c) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) {D : Set (ℝ × ℝ)} (cv : Convex ℝ D) (fat : (interior D).Nonempty) {w : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {Y : ℝ × ℝ → ExteriorAmbient} {x : ℝ × ℝ}
    (h : EdgeChart M D w r Y x) {u : ℝ × ℝ → ℝ} {u' : ℝ × ℝ →L[ℝ] ℝ} (du : HasFDerivWithinAt u u' D x) (sl : ∀ v, |u' v| ≤ c * r * ‖v‖) (h1 : |u x| < η) (h2 : |u x| ≤ c * τ)
    (nm : u' w = 0 ∨ ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ D) : AuxiliaryEdge β D Y u x := by
  intro s hs
  obtain ⟨E, hE, G', a1, a2, a3, a4⟩ := h.free_boundary aux hc fl hβ hV ext cv fat hr hs du sl h1 h2
  refine ⟨E, hE.smooth, hE.eq, (injective_iff_map_eq_zero _).mpr fun v hv => ?_, G', a1, a2, a3, fun n => ?_⟩
  · have := hE.lower v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (by by_contra q; push Not at q; linarith [mul_pos hr q])
  · obtain ⟨b1, ν, b2, b3⟩ := a4 n
    obtain ⟨l, l1, hl⟩ := b3 (nm.resolve_right fun q => h.no_contact ext q n)
    exact ⟨b1, ν, 1 - l, b2, by linarith [le_abs_self l], hl⟩

/-- A neck height has a derivative on the closed neck. -/
theorem heightJet_gradient_closed {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) {p : ℝ × ℝ} (_ : |p.1| ≤ S) :
    HasFDerivWithinAt (heightJet hS.le U 0) (realCoordinateDifferential (heightJet hS.le U 1 p) (heightJet hS.le U 2 p)) {q | |q.1| ≤ S} p := by
  have e : {q : ℝ × ℝ | |q.1| < S} = Ioo (-S) S ×ˢ univ := by ext q; simp [abs_lt]
  have ec : {q : ℝ × ℝ | |q.1| ≤ S} = closure {q : ℝ × ℝ | |q.1| < S} := by rw [e, closure_prod_eq, closure_Ioo (by linarith), closure_univ]; ext q; simp [abs_le]
  have hO : IsOpen {q : ℝ × ℝ | |q.1| < S} := isOpen_lt (by fun_prop) continuous_const
  rw [ec]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun q hq => (heightJet_gradient hS.le U hq).1.differentiableAt.differentiableWithinAt) (by rw [e]; exact (convex_Ioo _ _).prod convex_univ) hO
    (fun y _ => (heightJet_continuous hS.le U 0).continuousWithinAt) ?_
  have c : Continuous fun x : ℝ × ℝ => realCoordinateDifferential x.1 x.2 := by unfold realCoordinateDifferential; fun_prop
  have t := (c.comp ((heightJet_continuous hS.le U 1).prodMk (heightJet_continuous hS.le U 2))).tendsto p
  refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq using (heightJet_gradient hS.le U hq).1.fderiv.symm

/-- The slope of a small height on a sheet is small relative to the conformal factor. -/
theorem sheet_slope (T : ReferenceSheet) {R τ c m c0 : ℝ} (hR : 0 < R) (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτR : τ ≤ R) (hκ : ∀ j, T.κ j ≤ 1) (scale : 1 / 2 ≤ filledDoublingScale T.d (filledDoublingA T.d)) (hc : 0 < c) (c0p : 0 < c0) (c3 : 200 * c0 ≤ c * m)
    {p : ℝ × ℝ} (hp : T.outside R p) {L : ℝ × ℝ →L[ℝ] ℝ}
    (g : (∃ j, holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p ≤ T.κ j ∧ ∀ v, |L v| ≤ 4 * (2 * (c0 * τ)) / holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p * ‖v‖) ∨ ∀ v, |L v| ≤ 4 * (2 * (c0 * τ)) * ‖v‖) (v : ℝ × ℝ) :
    |L v| ≤ c * (m * filledDoublingScale T.d p.1) * ‖v‖ := by
  have l0 (t) : 0 < filledDoublingScale T.d t := filledDoublingScale_pos_all T.pole.le T.le_half t
  have lam := scale.trans (scale_mono T.pole.le T.le_half le_rfl hp.1)
  have cm : 0 < c * m := mul_pos hc hm
  have l1 := l0 p.1
  rcases g with ⟨j, j1, j2⟩ | g
  · refine (j2 v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have hole := hp.2 j
    have tj : filledDoublingA T.d ≤ sheetTau T.tF j := by
      cases j with
      | inl j => exact (T.tF j).2
      | inr j => exact le_rfl
    have dt : (sheetTau T.tF j : ℝ) ≤ p.1 + 1 := by
      have : |p.1 - sheetTau T.tF j| ≤ holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      linarith [(abs_le.mp this).1, hκ j]
    have ρ0 : 0 < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p := (div_pos hR (l0 _)).trans hole
    have cmp : filledDoublingScale T.d (sheetTau T.tF j) ≤ 3 * filledDoublingScale T.d p.1 := by
      refine (scale_mono T.pole.le T.le_half tj dt).trans ((scale_add_le T.pole.le T.le_half p.1 zero_le_one).trans ?_)
      have := Real.exp_one_lt_d9
      exact mul_le_mul_of_nonneg_right (by linarith) l1.le
    have hole' : R < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p * filledDoublingScale T.d (sheetTau T.tF j) := (div_lt_iff₀ (l0 _)).mp hole
    clear j1 j2 dt hole tj
    generalize holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p = ρ at *
    generalize filledDoublingScale T.d (sheetTau T.tF j) = lj at *
    generalize filledDoublingScale T.d p.1 = l at *
    rw [div_le_iff₀ ρ0]
    have q1 : τ ≤ ρ * (3 * l) := (hτR.trans hole'.le).trans (mul_le_mul_of_nonneg_left cmp ρ0.le)
    calc 4 * (2 * (c0 * τ)) = 8 * c0 * τ := by ring
      _ ≤ 8 * c0 * (ρ * (3 * l)) := by gcongr
      _ = 24 * c0 * (ρ * l) := by ring
      _ ≤ c * m * (ρ * l) := mul_le_mul_of_nonneg_right (by linarith) (mul_pos ρ0 l1).le
      _ = _ := by ring
  · refine (g v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    generalize filledDoublingScale T.d p.1 = l at *
    calc 4 * (2 * (c0 * τ)) = 8 * c0 * τ := by ring
      _ ≤ 8 * c0 * 1 := by gcongr
      _ ≤ c * m * (1 / 2) := by linarith
      _ ≤ c * m * l := by gcongr
      _ = _ := by ring

/-- The auxiliary graphs over one sheet. -/
theorem sheet_auxiliaryEdge (T : ReferenceSheet) {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (δ : ℝ) {τ c m c0 : ℝ} {M : Set ExteriorAmbient} {X : ℝ × ℝ → ExteriorAmbient}
    (h : ∀ p, filledDoublingA T.d ≤ p.1 → (∀ j, sheetHole R T.tF j ≤ holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p) → EdgeChart M {q | filledDoublingA T.d ≤ q.1} (1, 0) (m * filledDoublingScale T.d p.1) X p)
    (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτR : τ ≤ R) (hκ : ∀ j, T.κ j ≤ 1) (scale : 1 / 2 ≤ filledDoublingScale T.d (filledDoublingA T.d)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hc : 0 < c) (c0p : 0 < c0) (c1 : c0 ≤ c / 4) (c3 : 200 * c0 ≤ c * m) (aux : auxiliaryGraphs M τ c) {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (hη : c * τ < η) (x : (SheetHeightData.mk T R hR α δ).Space) (hx : ‖x‖ ≤ c0 * τ) {p : ℝ × ℝ} (hp : T.outside R p) :
    AuxiliaryEdge flow {q | filledDoublingA T.d ≤ q.1} X ((SheetHeightData.mk T R hR α δ).toFun x) p := by
  have M0 : 0 < c0 * τ := mul_pos c0p hτ
  have hu := (SheetHeightData.mk T R hR α δ).isHeight x
  have hb := (SheetHeightData.mk T R hR α δ).bound_of_lt (hx.trans_lt (show c0 * τ < 2 * (c0 * τ) by linarith))
  have hole := (SheetHeightData.mk T R hR α δ).hole_pos
  generalize (SheetHeightData.mk T R hR α δ).toFun x = u at hu hb ⊢
  have hA0 : 0 ≤ filledDoublingA T.d := filledDoublingA_nonneg T.le_half
  have hAT := doublingA_le_T T.pole T.le_half
  have near : ∀ᶠ q in 𝓝 p, filledDoublingA T.d ≤ q.1 → RegularAt (filledDoublingA T.d) u q := by
    have ho : ∀ᶠ q in 𝓝 p, ∀ j, sheetHole R T.tF j < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q :=
      eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (hp.2 j))
    exact ho.mono fun q hq ha => hu.regular q ⟨ha, hq⟩
  have du := hasFDerivWithinAt_of_regular hp.1 near
  have val : |u p| ≤ c * τ := by
    refine (SheetHeightBound.value_le hb hu.periodic hole ⟨hp.1, fun j => (hp.2 j).le⟩).trans ?_
    have : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hA0.trans hp.1])
    have : (1 + Real.exp (-δ * p.1)) * (2 * (c0 * τ)) ≤ 2 * (2 * (c0 * τ)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have : c0 * τ ≤ c / 4 * τ := mul_le_mul_of_nonneg_right c1 hτ.le
    change (1 + Real.exp (-δ * p.1)) * (2 * (c0 * τ)) ≤ _
    linarith
  have tj (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by
    cases j with
    | inl j => exact (T.tF j).2
    | inr j => exact le_rfl
  have sl := sheet_slope T hR hm hτ hτ1 hτR hκ scale hc c0p c3 hp (sheet_gradient hb hu.periodic tj (by change filledDoublingA T.d < filledDoublingT T.d + 12; linarith) (by linarith) hδ hδ1 hole hp.1 hp.2 du)
  refine (h p hp.1 fun j => (hp.2 j).le).auxiliaryEdge aux hc.le fl hflow hV ext (convex_halfSpace_ge (f := Prod.fst) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _) ?_
    (mul_pos hm (filledDoublingScale_pos_all T.pole.le T.le_half _)) du sl (val.trans_lt hη) val ?_
  · refine ⟨(filledDoublingA T.d + 1, 0), mem_interior.mpr ⟨{q | filledDoublingA T.d < q.1}, fun q (hq : filledDoublingA T.d < q.1) => (show filledDoublingA T.d ≤ q.1 from hq.le), isOpen_lt continuous_const continuous_fst, ?_⟩⟩
    change filledDoublingA T.d < filledDoublingA T.d + 1; linarith
  · rcases (show filledDoublingA T.d ≤ p.1 from hp.1).lt_or_eq with q | q
    · right
      have : ContinuousAt (fun t : ℝ => p.1 + t) 0 := by fun_prop
      filter_upwards [this.eventually_const_lt (u := filledDoublingA T.d) (by simpa using q)] with t ht
      change _ ≤ (p + t • ((1 : ℝ), (0 : ℝ))).1
      simpa using ht.le
    · left
      have ep : p = (filledDoublingA T.d, p.2) := Prod.ext q.symm rfl
      have := hu.neumann p.2 (by rw [← ep]; exact hp)
      rw [← ep] at this
      rw [realCoordinateDifferential_apply]
      change radialD (filledDoublingA T.d) _ p * 1 + _ * 0 = 0
      rw [mul_zero, add_zero, mul_one]; exact this

section
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  {T : I → ReferenceSheet} {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (δ : ℝ)

/-- **All auxiliary graphs of the broken height `x` have the exact exterior free boundary**: on the closed full necks (the angles `|φ| < 4` cover the circle), on the closed half necks and on the sheets outside the closed holes. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.HasFreeBoundary (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (x : BrokenHeights hF hH T hR α δ) : Prop where
  neckF : ∀ e (p : ℝ × ℝ), |p.1| ≤ SF e → |p.2| < 4 → AuxiliaryEdge flow (fullBox (SF e)) (fun y => G.pF e + G.qF e (G.YF e y)) (heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0) p
  neckH : ∀ e, ∀ p ∈ halfBox (SH e), AuxiliaryEdge flow (halfBox (SH e)) (fun y => G.qH e (G.YH e y)) (heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0) p
  sheet : ∀ i p, (T i).outside R p → AuxiliaryEdge flow {q | filledDoublingA (T i).d ≤ q.1} (G.X i) ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)) p

/-- The constant `c₀`. -/
def edgeRadius (c m k : ℝ) : ℝ := min (c / 4) (c * m * min k (1 / 100) / 2)

theorem edgeRadius_pos {c m k : ℝ} (hc : 0 < c) (hm : 0 < m) (hk : 0 < k) : 0 < edgeRadius c m k := by unfold edgeRadius; positivity

theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.AreEdgeCharts.free_boundary {G : SurfaceCharts EF EH I T} {m k τ c : ℝ} {M : Set ExteriorAmbient} (h : G.AreEdgeCharts SF SH R m M) (hm : 0 < m) (hk : 0 < k) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτR : τ ≤ R)
    (aF : ∀ e, k * τ ≤ G.aF e) (aH : ∀ e, k * τ ≤ G.aH e) (hκ : ∀ i j, (T i).κ j ≤ 1) (scale : ∀ i, 1 / 2 ≤ filledDoublingScale (T i).d (filledDoublingA (T i).d)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hc : 0 < c) (aux : auxiliaryGraphs M τ c) {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (hη : c * τ < η) (x : BrokenHeights hF hH T hR α δ) (hx : ‖x‖ ≤ edgeRadius c m k * τ) : G.HasFreeBoundary hF hH hR δ flow x := by
  have n1 (e : EF) : ‖x.1.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.1.1 e).trans ((norm_fst_le x.1).trans (norm_fst_le x))
  have n2 (e : EH) : ‖(x.1.2.2.1 e).val‖ ≤ ‖x‖ := (norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))))
  have n3 (i : I) : ‖x.2 i‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  set c0 := edgeRadius c m k with hc0
  have c0p : 0 < c0 := edgeRadius_pos hc hm hk
  have c1 : c0 ≤ c / 4 := min_le_left _ _
  have c2 : 2 * c0 ≤ c * m * k := by
    have : c0 ≤ c * m * min k (1 / 100) / 2 := min_le_right _ _
    have : c * m * min k (1 / 100) ≤ c * m * k := by gcongr; exact min_le_left _ _
    linarith
  have c3 : 200 * c0 ≤ c * m := by
    have : c0 ≤ c * m * min k (1 / 100) / 2 := min_le_right _ _
    have : c * m * min k (1 / 100) ≤ c * m * (1 / 100) := by gcongr; exact min_le_right _ _
    linarith
  have ct : 0 < c * τ := by positivity
  have c1' : c0 * τ ≤ c * τ / 4 := by nlinarith
  -- the necks
  have neck {S a : ℝ} (hS : 0 < S) (ha : k * τ ≤ a) (U : NeckC2HolderJet hS.le α) (hU : ‖U‖ ≤ c0 * τ) (p : ℝ × ℝ) (hp : |p.1| ≤ S) :
      0 < m * (a * Real.cosh p.1) ∧ (∀ v, |realCoordinateDifferential (heightJet hS.le U 1 p) (heightJet hS.le U 2 p) v| ≤ c * (m * (a * Real.cosh p.1)) * ‖v‖) ∧ |heightJet hS.le U 0 p| < η ∧ |heightJet hS.le U 0 p| ≤ c * τ := by
    have hb (j) : |heightJet hS.le U j p| ≤ c0 * τ := ((heightJet_HB hS.le U j univ).bound p (mem_univ p)).trans hU
    have ch := Real.one_le_cosh p.1
    have a0 : 0 < a := (mul_pos hk hτ).trans_le ha
    refine ⟨by positivity, fun v => (differential_le (hb 1) (hb 2) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)), by linarith [hb 0], by linarith [hb 0]⟩
    calc 2 * (c0 * τ) = 2 * c0 * τ := by ring
      _ ≤ c * m * k * τ := by gcongr
      _ = c * m * (k * τ) := by ring
      _ ≤ c * m * a := by gcongr
      _ ≤ c * m * (a * Real.cosh p.1) := by gcongr; exact le_mul_of_one_le_right a0.le ch
      _ = _ := by ring
  refine ⟨fun e p hp hp2 => ?_, fun e p hp => ?_, fun i p hp => ?_⟩
  · have hS := neckDN_pos (hF e)
    obtain ⟨k1, k2, k3, k4⟩ := neck hS (aF e) (x.1.1 e) ((n1 e).trans hx) p hp
    refine (h.neckF e p ⟨hp, hp2.le⟩).auxiliaryEdge aux hc.le fl hflow hV ext (fullBox_convex _) ?_ k1 ((heightJet_gradient_closed hS _ hp).mono fun q hq => hq.1) k2 k3 k4 (.inr ?_)
    · refine ⟨0, mem_interior.mpr ⟨{q | |q.1| < SF e ∧ |q.2| < 4}, fun q hq => ⟨hq.1.le, hq.2.le⟩, (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const), ?_, ?_⟩⟩ <;> simp [hS]
    · have : ContinuousAt (fun t : ℝ => |p.2 + t|) 0 := by fun_prop
      filter_upwards [this.eventually_lt_const (u := 4) (by simpa using hp2)] with t ht
      refine ⟨?_, ?_⟩
      · simpa using hp
      · simpa using ht.le
  · have hS := neckDN_pos (hH e)
    obtain ⟨k1, k2, k3, k4⟩ := neck hS (aH e) (x.1.2.2.1 e).val ((n2 e).trans hx) p hp.1
    refine (h.neckH e p hp).auxiliaryEdge aux hc.le fl hflow hV ext (halfBox_convex _) ?_ k1 ((heightJet_gradient_closed hS _ hp.1).mono fun q hq => hq.1) k2 k3 k4 ?_
    · refine ⟨0, mem_interior.mpr ⟨{q | |q.1| < SH e ∧ |q.2| < Real.pi / 2}, fun q hq => ⟨hq.1.le, hq.2.le⟩, (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const), ?_, ?_⟩⟩ <;> simp [hS, Real.pi_pos]
    · rcases hp.2.lt_or_eq with hp2 | hp2
      · right
        have : ContinuousAt (fun t : ℝ => |p.2 + t|) 0 := by fun_prop
        filter_upwards [this.eventually_lt_const (u := Real.pi / 2) (by simpa using hp2)] with t ht
        refine ⟨?_, ?_⟩
        · simpa using hp.1
        · simpa using ht.le
      · left
        have side (r : Bool) := angularInvariantJet_side_angular_value_zero hS.le (x.1.2.2.1 e).val ((mem_neckAngularInvariantJetSubmodule_iff hS.le α _).mp (x.1.2.2.1 e).property) (projIcc (-SH e) (SH e) (by linarith) p.1) r
        have z : heightJet hS.le (x.1.2.2.1 e).val 2 p = 0 := by
          rcases (abs_eq (by positivity)).mp hp2 with q | q
          · have := side true
            simp only [neckNeumannSideAngle, ite_true, ← q] at this
            exact this
          · have := side false
            simp only [neckNeumannSideAngle, Bool.false_eq_true, ite_false, ← q] at this
            exact this
        rw [realCoordinateDifferential_apply, z]; simp
  · exact sheet_auxiliaryEdge (T i) hR δ (h.sheet i) hm hτ hτ1 hτR (hκ i) (scale i) hδ hδ1 ext hc c0p c1 c3 aux fl hflow hV hη (x.2 i) ((n3 i).trans hx) hp
end


end Steklov.Realization.Nonlinear
