module

public import SteklovLean.Realization.Assembly.StackCase
public import SteklovLean.Realization.Assembly.StackingRetained
public import SteklovLean.Realization.Assembly.StackingSheetScale
public import SteklovLean.Realization.Nonlinear.StackingEdgeCharts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The initial error of the stackings on the sheets**: an element of the source space with norm at most `E B`, where `B` is the bound of `q = Ω R² H` on the surface. The counterpart of `doubling_sheet_sources`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_0f3d292d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W₀" => articleAuxiliaryRadialOmegaAmbient
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
private abbrev Plane := ℝ × ℝ

/-- **The collars of the stackings** have values in the bridge or in the sheet, at distance at least `2√τ` from the axis of the mark. -/
theorem stack_collar_members {C τ sign : ℝ} {θ : Real.Angle} {p : ℝ × ℝ} {u : stackCylinder → ℝ} {B : ℝ → ℝ → ℝ} {gap : ℂ → ℝ} {outer : ℝ → ℝ × ℝ → ℝ} {Z : ℂ → ExteriorAmbient}
    (hZ : IsStackCollarChart C τ θ p u B gap outer sign Z) (hsg : |sign| = 1) (ht : 0 < τ) (small : 5 * Real.sqrt τ < 1) (hC : C * (τ * |Real.log τ|) ≤ Real.sqrt τ / 10)
    {χ : ℝ → ℝ} {a c' : ℝ} (hv : (halfBridgeOf χ a c' B gap outer).valid (Real.sqrt τ)) (ha : a * 16 ≤ Real.sqrt τ) {P M : Set ExteriorAmbient}
    (hP : stackFrame θ p.1 p.2 '' range ((halfBridgeOf χ a c' B gap outer).rectangle (Real.sqrt τ)) ⊆ P)
    {J : Type} {v : J → ℝ} {rad : J → ExteriorAmbient → ℝ} (ret : StackRetained τ v rad (fun y => outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ y)) M) (apart : MarksApart (4 * τ) v) {j : J}
    (hj : v j = θ.toReal) (hrad : rad j = stackRadius θ p.1 p.2)
    {y : ℂ} (y0 : y ∈ side true) (y1 : 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) : 2 * Real.sqrt τ ≤ stackRadius θ p.1 p.2 (Z y) ∧ (Z y ∈ P ∨ Z y ∈ M) := by
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  refine ⟨?_, stack_collar_mem hZ hsg ht small hC hv ha (M := P ∪ M) (hP.trans subset_union_left) (fun q a1 a2 a3 => .inr (ret q a1 a2 a3)) apart hj hrad y0 y1 y2⟩
  obtain ⟨f, Ψ, -, -, -, f4, -⟩ := hZ
  obtain ⟨-, p1, p2⟩ := f4 y y0 (by linarith) y2
  have x1 : ‖Ψ y‖ ≤ ‖y‖ + Real.sqrt τ / 10 := by linarith [norm_sub_norm_le (Ψ y) y]
  have x2 : ‖y‖ - Real.sqrt τ / 10 ≤ ‖Ψ y‖ := by have := norm_sub_norm_le y (Ψ y); rw [norm_sub_rev] at this; linarith
  rw [p2]
  change _ ≤ flatRadius (chartPlane ((stackFrame θ p.1 p.2).symm (stackFrame θ p.1 p.2 _)))
  rw [LinearIsometryEquiv.symm_apply_apply, (chartPlane_chart (by rw [articlePregluingVerticalGraphPoint_coord0]; exact (Complex.re_le_norm (Ψ y)).trans_lt (by linarith))).1, articlePregluingVerticalGraphProjection_point, flatRadius_complex]
  linarith

/-- **The initial error on the sheets of a stacking.** -/
theorem stacking_sheet_sources (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {W : Plane → Plane} {δ₀ : ℝ} (hW : marksInverse W δ₀) {q Ch d A A₁ r₀ δ K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    (hA : 0 < A) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) {κ : ℝ} (hκ : 0 < κ) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) (N0 : ℕ) {C Λ0 c0 K1 : ℝ} (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) (CZ C₁ : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) y V O sc R, y.1 = 1 / |Real.log τ| → stackCase gamma B m v χ.χ W q Ch d A A₁ r₀ α δ K τ y V O sc R → caseScaleEnds gamma B m v q δ K τ y R →
      let n := stackingPhaseCountExcess gamma B
      let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
      let N := caseSurface gamma B m v χ.χ W q τ y V O
      (∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) → (∀ X ∈ N, 1 ≤ ‖X‖) →
      ∀ {η₀ : ℝ} {Q : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η₀ Q flow → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ Q) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn N ν → (∀ Y ∈ N, curvatureAt N (ν Y) Y (H Y)) → ∀ {b : ℝ}, 0 ≤ b → caseNormLE gamma B m v χ.χ W q τ y V O R α κ δ' b (fun Y => W₀ Y * R Y ^ 2 * H Y) →
      ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v y q τ CZ V gap O Z →
        (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
            (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
        ∀ κ₀ g₀,
        let G := stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀
        let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ' hδ1' v y τ i).toSheet (κ₀ i) (g₀ i)
        ∀ (hR : 0 < stackingRadius |Real.log τ|) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
          (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF), 0 ≤ 𝔯 i p) (i : Fin (m + 2)) {K' r1 Kκ : ℝ},
          (sheetOperatorData T hR α δ' c0 𝔯 h𝔯 i).Admissible C Λ0 K' r1 Kκ → r1⁻¹ ≤ K1 * (25 / 7) ^ N0 → K' ≤ K1 * (25 / 7) ^ N0 →
          ∃ g : (sheetOperatorData T hR α δ' c0 𝔯 h𝔯 i).src.Space, ‖g‖ ≤ E * b ∧ ∀ p, filledDoublingA (T i).d < p.1 → (T i).outside (stackingRadius |Real.log τ|) p →
            (sheetOperatorData T hR α δ' c0 𝔯 h𝔯 i).src.toFun g (sheetJetPoint (filledDoublingA (T i).d) p) = 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartCurvature flow (G.X i) 1 (fun _ => 0) p := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨ζ, μ, hζ, hζ1, -, away⟩ := stacking_sheets_retained n m (C := Ch) hd hq hq1.le
  obtain ⟨m₀, hm₀, edge⟩ := stacking_edgeCharts n m χ hψ h0 h1 hM hα hα1 hδ' hδ1' hq hq1 hCh hd (A := A) (A₁ := A₁) (CZ := CZ) (C₁ := C₁) hA hr₀ hW
  obtain ⟨L, Λ, C₂, hL, hΛ, hC₂, err⟩ := stack_sheetError hδ hδ1 hα hα1.le hδ'.le hδ1'.le (K := μ) hm₀ κ
  obtain ⟨A₀, N, hA₀, main⟩ := exists_source_of_sheetError hα hα1.le (K1 := K1 + C₂) N0 hδ'.le hδ1'.le hC hΛ0 hc0 (by linarith) hL hΛ hκ
  refine ⟨A₀ * (25 / 7) ^ N * C₂, by positivity, ?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [away, edge, stack_sheet_setting n m hq hq1.le hCh hd hA hζ, root_log_small (show 0 < min (1 / 10) (δ / (20 * (|CZ| + |C₁| + 1))) by positivity),
    hrt.eventually_lt_const (show 0 < min (min (1 / (16 * A)) (δ / 1000)) (d / 24) by positivity), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ away edge sets sl hρ (ht : 0 < τ) (ht1 : τ < 1) v y V O sc R hy1 hcase hends n' h gap Nn hH ext η₀ Q flow fl hV ν H hν hH' b hb norm Z zc zp κ₀ g₀ G T hR 𝔯 h𝔯 i K' r1 Kκ adm hr1 hK'
  obtain ⟨⟨hY, sep, data⟩, VV, TT, PP, hsc, hRs⟩ := hcase
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hρ', r3⟩ := lt_min_iff.mp hρ
  obtain ⟨r1', r2⟩ := lt_min_iff.mp hρ'
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s h
  let o := stackMiddle a u
  let p := stackMiddleSlope a u
  let D := stackBridge n m v q τ y W χ.χ V O
  have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have ids (e : StackBridge n m) : e.1.val + 1 ∈ Finset.Ioo 0 (m + 2) := Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩
  have es (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have wa (e : StackBridge n m) : s (e.1.val + 1) e.2 * 16 ≤ Real.sqrt τ := by
    obtain ⟨-, h1, -, h2, -⟩ := (TT _ (ids e) e.2).1.2.1
    rw [lt_div_iff₀ (by positivity)] at r1'
    calc s (e.1.val + 1) e.2 * 16 ≤ A * τ * 16 := by gcongr
      _ = Real.sqrt τ * (16 * A) * Real.sqrt τ := by linear_combination (-16 * A) * Real.mul_self_sqrt ht.le
      _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right r1'.le hsq.le
      _ = _ := one_mul _
  have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
  have sl1 : (|CZ| + |C₁| + 1) * (Real.sqrt τ * |Real.log τ|) ≤ δ / 20 := by
    have h := sl.2.1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have bC : CZ * (τ * |Real.log τ|) ≤ Real.sqrt τ / 10 := by
    calc CZ * (τ * |Real.log τ|) = CZ * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by linear_combination (-CZ * |Real.log τ|) * Real.mul_self_sqrt ht.le
      _ ≤ (|CZ| + |C₁| + 1) * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by gcongr; linarith [le_abs_self CZ, abs_nonneg C₁]
      _ ≤ δ / 20 * Real.sqrt τ := mul_le_mul_of_nonneg_right sl1 hsq.le
      _ ≤ _ := by nlinarith
  have bC₁ : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ δ / 20 := (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg CZ]) x0).trans sl1
  have set := sets v y hY sep data D (fun i hi j => (VV i hi j).1) (fun i hi j => (VV i hi j).2.1) (fun i hi j => (TT i hi j).2) (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨ret, up⟩ := away v y hY sep data D (i.val + 1) set
  have apart (τ' : ℝ) (h : 12 * Real.sqrt τ' ≤ d) : MarksApart τ' (markAngle (ell := m + 2) (k := i.val + 1) a) := by
    refine marksApart_of_dist (d := d) (θ := fun j : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) => a j.1.val.val j.2) ?_ h
    rintro ⟨⟨⟨i', hi⟩, i0, ik⟩, j⟩ ⟨⟨⟨r, hr'⟩, r0, rk⟩, l⟩ ne
    change i' = i.val + 1 - 1 ∨ i' = i.val + 1 at ik
    change r = i.val + 1 - 1 ∨ r = i.val + 1 at rk
    have near : r = i' ∨ r + 1 = i' ∨ r = i' + 1 := by omega
    refine marks_apart sep ⟨i0, hi⟩ ⟨r0, hr'⟩ near j l fun e => ne ?_
    obtain ⟨h1, h2⟩ := Sigma.mk.inj e
    subst h1
    rw [eq_of_heq h2]
  have r4 : Real.sqrt (4 * τ) = 2 * Real.sqrt τ := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have en (h : Fin (stackHoles n m i)) : endSheet (holeEnd n m i h) = i := endSheet_stackEnds_symm (n := n) (m := m) ⟨i, h⟩
  let Zi : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient := fun k => Z (holeEnd n m i ((holeMark n m i).symm k))
  have hA0 : filledDoublingA (-(7 / 25)) = T₀ := filledDoublingA_stacking
  have ed := (edge v y hy1 hY sep data hH V O VV TT ext Z zc zp κ₀ g₀).sheet i
  change ∀ x : ℝ × ℝ, filledDoublingA (-(7 / 25)) ≤ x.1 → _ → EdgeChart Nn {q | filledDoublingA (-(7 / 25)) ≤ q.1} (1, 0) (m₀ * filledDoublingScale (-(7 / 25)) x.1) (stackChart τ (markAngle (ell := m + 2) (k := i.val + 1) a) (u (i.val + 1)) Zi) x at ed
  rw [filledDoublingScale_stacking, hA0] at ed
  have E := err (a := a) (o := o) (p := p) (ell := m + 2) (u := u) (D := D) (k := i.val + 1) (s := sc) (R := R) ht r2.le bC₁ hζ1 set hRs hends hsc (apart τ (by linarith))
    (fun x hx far => ret x hx (fun j => by linarith [far j]) fun j => .inl (by linarith [far j])) up Zi (fun k => ?_) (fun k y y0 y1 y2 => ?_) (fun x hx far => ?_) _ b hb norm
  · have e1 : filledDoublingA (T i).d = T₀ := hA0
    let f : Fin (T i).γ ⊕ Fin (T i).β ≃ stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) := (Equiv.emptySum (Fin 0) (Fin (stackHoles n m i))).trans (holeMark n m i)
    have e2 : sheetTau (T i).tF = (fun _ => T₀) ∘ f := by
      funext j
      rcases j with j | j
      · exact Fin.elim0 j
      · exact hA0
    have e3 : mixAngle (T i).θF (T i).θH = markAngle (ell := m + 2) (k := i.val + 1) a ∘ f := by
      funext j
      rcases j with j | j
      · exact Fin.elim0 j
      · exact stackAngles_holeMark v y i j
    have e4 : sheetHole (stackingRadius |Real.log τ|) (T i).tF = (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)) ∘ f := by
      funext j
      rcases j with j | j
      · exact Fin.elim0 j
      · change stackingRadius |Real.log τ| / filledDoublingScale (-(7 / 25)) (filledDoublingA (-(7 / 25))) = _
        rw [filledDoublingScale_stacking, hA0, annulusRadius_side, hRe]; rfl
    have e5 : filledDoublingScale (T i).d = annulusRadius (4 / 5) := filledDoublingScale_stacking
    have Er := E.reindex f
    rw [← e2, ← e3, ← e4, ← e5, ← e1] at Er
    have pw : (1 : ℝ) ≤ (25 / 7) ^ N0 := one_le_pow₀ (by norm_num)
    have grow {x : ℝ} (h : x ≤ K1 * (25 / 7) ^ N0) : x ≤ (K1 + C₂) * (25 / 7) ^ N0 := h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    obtain ⟨g, g1, g2⟩ := main (sheetOperatorData T hR α δ' c0 𝔯 h𝔯 i) (Y := 25 / 7) (Kr := C₂) (B := C₂ * b) (X := G.X i) rfl rfl rfl adm
      (by change 1 / |(-(7 / 25) : ℝ)| ≤ _; rw [abs_neg, abs_of_pos (by norm_num)]; norm_num) (grow hr1) (grow hK') hC₂ (by nlinarith) (by positivity) (fun t θ => stackChart_periodic (τ := τ) (v := markAngle (ell := m + 2) (k := i.val + 1) a) (u := u (i.val + 1)) (Z := Zi) t θ) fl hV hν hH' ext (fun Y hY => (hRs.1 Y hY).2) Er
    exact ⟨g, g1.trans_eq (by ring), g2⟩
  · obtain ⟨h', rfl⟩ := (holeMark n m i).surjective k
    have k := (zp (holeEnd n m i h')).1
    rw [en h'] at k
    simp only [Zi, Equiv.symm_apply_apply]
    exact k
  · obtain ⟨h', rfl⟩ := (holeMark n m i).surjective k
    have k := zc (holeEnd n m i h').1 (holeEnd n m i h').2
    have e2 : endSheet ((holeEnd n m i h').1, (holeEnd n m i h').2) = i := en h'
    rw [e2] at k
    simp only [Zi, Equiv.symm_apply_apply]
    exact stack_collar_members k (es _) ht (by linarith) bC (VV _ (ids _) _).1 (wa _) subset_rfl (v := markAngle (ell := m + 2) (k := i.val + 1) a) (rad := fun j => stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2))
      (fun q a1 a2 a3 => mem_image_of_mem _ (ret q a1 a2 a3)) (apart (4 * τ) (by rw [r4]; linarith)) (j := holeMark n m i h') rfl rfl y0 y1 y2
  · refine ed x hx fun j => ?_
    rcases j with j | j
    · exact Fin.elim0 j
    · have f := far (holeMark n m i j)
      change stackingRadius |Real.log τ| / filledDoublingScale (-(7 / 25)) (filledDoublingA (-(7 / 25))) ≤ holeDist (filledDoublingA (-(7 / 25))) (stackAngles v y.2.1 i j) x
      rw [filledDoublingScale_stacking, hA0, annulusRadius_side, hRe, stackAngles_holeMark, div_le_iff₀ (by norm_num)]
      rw [norm_markCoord] at f
      linarith


end SteklovLean.Realization.Assembly
