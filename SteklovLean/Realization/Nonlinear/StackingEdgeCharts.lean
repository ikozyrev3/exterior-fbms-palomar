module

public import SteklovLean.Realization.Analytic.StackingOperator
public import SteklovLean.Realization.Nonlinear.MatchedEdgeCharts
public import SteklovLean.Realization.Nonlinear.StackingAwayCharts
public import SteklovLean.Realization.Nonlinear.StackingHalfEdges

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear, first assertion: all charts of the constructed stacking are charts with edge of the surface**: the half necks and the sheets of `stackingCharts`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Nonlinear
open Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_d202bca1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- **The chart in the collar of a mark lies in the surface.** -/
theorem stack_collar_mem {C τ sign : ℝ} {θ : Real.Angle} {p : ℝ × ℝ} {u : stackCylinder → ℝ} {B : ℝ → ℝ → ℝ} {gap : ℂ → ℝ} {outer : ℝ → ℝ × ℝ → ℝ} {Z : ℂ → ExteriorAmbient}
    (hZ : IsStackCollarChart C τ θ p u B gap outer sign Z) (hsg : |sign| = 1) (ht : 0 < τ) (small : 5 * Real.sqrt τ < 1) (hC : C * (τ * |Real.log τ|) ≤ Real.sqrt τ / 10)
    {χ : ℝ → ℝ} {a c' : ℝ} (hv : (halfBridgeOf χ a c' B gap outer).valid (Real.sqrt τ)) (ha : a * 16 ≤ Real.sqrt τ) {M : Set ExteriorAmbient}
    (hM : stackFrame θ p.1 p.2 '' range ((halfBridgeOf χ a c' B gap outer).rectangle (Real.sqrt τ)) ⊆ M)
    {J : Type} {v : J → ℝ} {rad : J → ExteriorAmbient → ℝ} (ret : StackRetained τ v rad (fun y => outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ y)) M) (apart : MarksApart (4 * τ) v) {j : J}
    (hj : v j = θ.toReal) (hrad : rad j = stackRadius θ p.1 p.2)
    {y : ℂ} (y0 : y ∈ side true) (y1 : 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) : Z y ∈ M := by
  obtain ⟨f, Ψ, -, f2, f3, f4, -⟩ := hZ
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨p0, p1, p2⟩ := f4 y y0 (by linarith) y2
  set x := Ψ y
  have x1 : ‖x‖ ≤ ‖y‖ + Real.sqrt τ / 10 := by linarith [norm_sub_norm_le x y]
  have x2 : ‖y‖ - Real.sqrt τ / 10 ≤ ‖x‖ := by have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
  rw [p2]
  rcases lt_or_ge ‖x‖ (4 * Real.sqrt τ) with hx | hx
  · refine hM (mem_image_of_mem _ ?_)
    have c1' : Real.cosh 1 ≤ 3 := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_one_lt_d9
      have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have a0 : 0 < a := hv.2.1.1
    have m := collar_mem_rectangle hv s0 hsg (y := (x.re, x.im)) ⟨p0, by rw [flatRadius_complex]; change a * _ ≤ _; nlinarith, by rw [flatRadius_complex]; exact hx.le⟩
    have g : articlePregluingVerticalGraphPoint f (x.re, x.im) = articlePregluingVerticalGraphPoint ((halfBridgeOf χ a c' B gap outer).collar (Real.sqrt τ) sign) (x.re, x.im) := by
      have := f2 x p0 (by linarith) hx χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c'
      unfold articlePregluingVerticalGraphPoint
      rw [← this]
      rfl
    change sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)) ∈ _
    rw [g]
    exact m
  · obtain ⟨y', y0', d1, d2⟩ := f3 x p0 hx (by linarith)
    have n1 := norm_sub_norm_le y' x
    have n2 := norm_sub_norm_le x y'
    rw [norm_sub_rev] at n2
    let q : ℝ × ℝ := markPoint (4 / 5) θ.toReal y'
    have hq : T₀ ≤ q.1 := by
      change T₀ ≤ T₀ + y'.re / (4 / 5)
      have : 0 ≤ y'.re := y0'
      linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    have cq : markCoord (v j) q = y' := by
      rw [hj]
      exact centreCoord_mark (t := T₀) (θ := θ.toReal) (l := 4 / 5) (by norm_num) (by linarith)
    have eO : stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) = outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ q) := by
      rw [outerSheet_lift u (fun x => u (StackOuter.cylinderPoint T₀ x)) hq rfl]
      exact d2
    have r2 : Real.sqrt (4 * τ) = 2 * Real.sqrt τ := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have other (k : J) (hk : k ≠ j) : 5 * Real.sqrt τ ≤ ‖markCoord (v k) q‖ := by
      by_contra! h
      exact hk (apart q k j (by rw [r2]; linarith) (by rw [r2, cq]; linarith))
    change stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) ∈ M
    rw [eO]
    refine ret q hq (fun k => ?_) fun k => ?_
    · rcases eq_or_ne k j with rfl | hk
      · rw [cq]; linarith
      · linarith [other k hk]
    · rcases eq_or_ne k j with rfl | hk
      · refine .inr ?_
        dsimp only
        rw [← eO, hrad]
        change _ ≤ flatRadius (chartPlane ((stackFrame θ p.1 p.2).symm (stackFrame θ p.1 p.2 _)))
        rw [LinearIsometryEquiv.symm_apply_apply, (chartPlane_chart (by rw [articlePregluingVerticalGraphPoint_coord0]; exact (Complex.re_le_norm x).trans_lt (by linarith))).1, articlePregluingVerticalGraphProjection_point, flatRadius_complex]
        exact hx
      · exact .inl (by linarith [other k hk])

/-- **A sheet of the stacking with its collars is a chart with edge of the surface.** -/
theorem stack_sheet_edgeChart {J : Type} [Finite J] {C₁ τ μ : ℝ} {v : J → ℝ} {u : stackCylinder → ℝ} {Z : J → ℂ → ExteriorAmbient} {M : Set ExteriorAmbient} (ht : 0 < τ) (small : 5 * Real.sqrt τ < 4 / 5)
    (hC : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ 1 / 20) (apart : MarksApart τ v) (ext : ∀ X ∈ M, 1 ≤ ‖X‖)
    (away : ∀ x : ℝ × ℝ, T₀ ≤ x.1 → (∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (v j) x‖) →
      EdgeChart M {y | T₀ ≤ y.1} (1, 0) (μ * annulusRadius (4 / 5) x.1) (fun y => outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ y)) x)
    (piece : ∀ j, CollarPiece (1 / 20) C₁ τ (v j) u (Z j)) (smooth : ∀ j, EdgeSmooth (5 / 2 * Real.sqrt τ) (Z j))
    (mem : ∀ j, ∀ y ∈ side true, 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → Z j y ∈ M) :
    ∀ x : ℝ × ℝ, T₀ ≤ x.1 → (∀ j, 5 / 2 * Real.sqrt τ ≤ ‖markCoord (v j) x‖) → EdgeChart M {y | T₀ ≤ y.1} (1, 0) (min μ (1 / 2) * annulusRadius (4 / 5) x.1) (stackChart τ v u Z) x := by
  have hR : 0 < 5 / 2 * Real.sqrt τ := by have := Real.sqrt_pos.mpr ht; positivity
  have main := glued_edgeChart (J := J) (c := 4 / 5) (ε := C₁ * (Real.sqrt τ * |Real.log τ|)) (R := 5 / 2 * Real.sqrt τ) (m := μ) (t := fun _ => T₀) (θ := v)
    (O := fun y => outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ y)) (Z := Z) (M := M) (by norm_num) (by norm_num) hC hR
  simp only [annulusRadius_side] at main
  refine main (fun a b => ?_) (fun _ => by linarith) (marksApart_centres apart) ext away (fun j => ?_) (fun j => .inl ⟨trivial, (piece j).1.2, smooth j⟩) (fun j y ys => mem j y (ys trivial))
  · have h := cylinderPoint_int a (b + 2 * Real.pi) 1
    simp only [Int.cast_one, mul_one, add_sub_cancel_right] at h
    rw [h]
  · exact HalfPiece.chartPiece (by norm_num) ⟨(piece j).1.2, (piece j).2⟩ (piece j).1.1

/-- **All charts of the stacking are charts with edge of the constructed surface.** `Z` are the charts of the collars given by `stacking_glued_nonlinear`. The number `μ` does not depend on `τ`, the phases and the heights. -/
theorem stacking_edgeCharts (n : ℕ → ℕ) (m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {q d Ch : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    {A A₁ r₀ δ₀ CZ C₁ : ℝ} (hA : 0 < A) (hr₀ : 0 < r₀) {W : ℝ × ℝ → ℝ × ℝ} (hW : marksInverse W δ₀) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m),
      z.1 = 1 / |Real.log τ| → ‖z.2.2‖ < Ch → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      (∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      ∀ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ),
        let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) a s β i j
        let D := fun i j => halfBridgeOf χ.χ (s i j) (stackGapSlope (m + 2) a s β i j) (E i j) (gap i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j, (D i j).valid (Real.sqrt τ) ∧ (D i j).patchHeights (Real.sqrt τ) (stackingHalfGapHeight β i + A * τ) ∧ (D i j).hasNormal (Real.sqrt τ)) →
        (∀ i ∈ Finset.Ioo 0 (m + 2), ∀ j,
          (stackMiddleGraph W (m + 2) r₀ a s β (o i j) (p i j) i j (E i j) ∧
            halfInnerData A r₀ τ (s i j) (stackGapSlope (m + 2) a s β i j) α (E i j) (stackGap W (m + 2) a s β i j) ∧
            halfOuterData A₁ τ α (E i j) (stackGap W (m + 2) a s β i j) (O i j)) ∧
          ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) (Real.sqrt τ) (u i) (stackBase a (m + 2) (Real.sqrt τ) i) g₁ (O i j (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) (Real.sqrt τ) (u (i + 1)) (stackBase a (m + 2) (Real.sqrt τ) (i + 1)) g₂ (O i j 1)) →
        let N := stackSurface a o p (m + 2) (Real.sqrt τ) u D
        (∀ X ∈ N, 1 ≤ ‖X‖) →
        ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v z q τ CZ E gap O Z →
          (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (a (x.1.1.val + 1) x.1.2).toReal (u ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
          ∀ κ G, (stackingCharts hα hα1 hδ hδ1 v z q τ χ.χ ψ E gap O Z κ G).AreEdgeCharts (fun e => e.elim) (fun e => stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) (stackingRadius |Real.log τ|) μ N := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨ζ, μ, hζ, hμ, away⟩ := stacking_sheets_away n m (C := Ch) hd hq hq1.le
  refine ⟨min μ (1 / 2), lt_min hμ (by norm_num), ?_⟩
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [away, stack_sheet_setting n m hq hq1.le hCh hd hA hζ, stacking_half_edgeData n m (A := A) (A₁ := A₁) (χ := χ.χ) hq hq1.le hCh hd hr₀ hα hα1 hW,
    stacking_necks_edgeChart χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (A := A) hr₀ hα hα1,
    root_log_small (show 0 < min (1 / 10) (1 / (20 * (|CZ| + |C₁| + 1))) by positivity), hrt.eventually_lt_const (show 0 < min (1 / (16 * A)) (min (1 / 10) (d / 24)) by positivity),
    lt.eventually_ge_atTop (max 1 (max (4 * Ch) (Ch + 1))), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ away sets edge neck sl hρ hs (ht : 0 < τ) (ht1 : τ < 1) v z z1 hz sep data hH β a s u o p E O gap D V T N out Z zc zp κ G
  have g1 : 1 ≤ |Real.log τ| := (le_max_left _ _).trans hs
  have g2 : 4 * Ch ≤ |Real.log τ| := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have g3 : Ch + 1 ≤ |Real.log τ| := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hl : 0 < |Real.log τ| := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨r1, hρ'⟩ := lt_min_iff.mp hρ
  obtain ⟨r2, r3⟩ := lt_min_iff.mp hρ'
  have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have wts := bridgeWeight_mem v (s := |Real.log τ|) (C := Ch) (p := z) (tau := τ) hq hq1 hl g2
    fun i j => stackingPhysicalWaist_relative_error_large_s n m v q τ |Real.log τ| Ch hq.ne' ht.ne' hl (by linarith) z z1 hz.le i j
  have ids (e : StackBridge n m) : e.1.val + 1 ∈ Finset.Ioo 0 (m + 2) := Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩
  have es (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have hcosh (e : StackBridge n m) : s (e.1.val + 1) e.2 * Real.cosh (stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) = 5 / 2 * Real.sqrt τ := by
    have w0 : 0 < bridgeWeight v q τ z e := lt_of_lt_of_le (by positivity) (wts e).1
    have := cosh_stackingCutLength ht w0 (by nlinarith only [(wts e).2, r2, hsq])
    rw [← this, abs_of_neg (Real.log_neg ht ht1)]
    congr 1
    exact (mul_div_cancel₀ _ ht.ne').symm
  have wa (e : StackBridge n m) : 0 < s (e.1.val + 1) e.2 ∧ s (e.1.val + 1) e.2 * 16 ≤ Real.sqrt τ := by
    obtain ⟨-, h1, -, h2, -⟩ := (T _ (ids e) e.2).1.2.1
    refine ⟨h1, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at r1
    calc s (e.1.val + 1) e.2 * 16 ≤ A * τ * 16 := by gcongr
      _ = Real.sqrt τ * (16 * A) * Real.sqrt τ := by linear_combination (-16 * A) * Real.mul_self_sqrt ht.le
      _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right r1.le hsq.le
      _ = _ := one_mul _
  have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
  have sl1 : (|CZ| + |C₁| + 1) * (Real.sqrt τ * |Real.log τ|) ≤ 1 / 20 := by
    have h := sl.2.1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have bC : CZ * (τ * |Real.log τ|) ≤ Real.sqrt τ / 10 := by
    calc CZ * (τ * |Real.log τ|) = CZ * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by linear_combination (-CZ * |Real.log τ|) * Real.mul_self_sqrt ht.le
      _ ≤ (|CZ| + |C₁| + 1) * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by gcongr; linarith [le_abs_self CZ, abs_nonneg C₁]
      _ ≤ 1 / 20 * Real.sqrt τ := mul_le_mul_of_nonneg_right sl1 hsq.le
      _ ≤ _ := by linarith
  have bC₁ : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ 1 / 20 := (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg CZ]) x0).trans sl1
  have inP (i) (hi : i ∈ Finset.Ioo 0 (m + 2)) (j) : stackFrame (a i j) (o i j) (p i j) '' range ((D i j).rectangle (Real.sqrt τ)) ⊆ N := fun X hX => .inr (mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr ⟨j, hX⟩⟩)
  have set := sets v z hz sep data D (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1) fun i hi j => (T i hi j).2
  refine ⟨fun e => e.elim, fun e x hx => ?_, fun i => ?_⟩
  · let i : ℕ := e.1.val + 1
    let j : Fin (stackingHeightSourceCount n i) := e.2
    have hi : i ∈ Finset.Ioo 0 (m + 2) := ids e
    have h1 : halfInnerData A r₀ τ (s i j) (stackGapSlope (m + 2) a s β i j) α (E i j) (gap i j) := (T i hi j).1.2.1
    have h2 : HalfEdgeData (D i j) (Real.sqrt τ) := edge v z hz sep data E O V T i hi j
    have nk := neck (s i j) (stackGapSlope (m + 2) a s β i j) (E i j) (gap i j) h1 (O i j) h2 (stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) (neckDN_pos (hH e)) (hcosh e)
      (stackFrame (a i j) (o i j) (p i j)) N (inP i hi j) x hx
    have c0 : 0 ≤ s i j * Real.cosh x.1 := mul_nonneg (wa e).1.le (Real.cosh_pos _).le
    have c1 : min μ (1 / 2) * (s i j * Real.cosh x.1) ≤ s i j * Real.cosh x.1 / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right μ (1 / 2)) c0
      linarith
    exact nk.weaken c1
  · obtain ⟨ret, aw⟩ := away v z hz sep data D (i.val + 1) (set _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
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
    have fin := stack_sheet_edgeChart (v := markAngle (ell := m + 2) (k := i.val + 1) a) (u := u (i.val + 1)) (Z := Zi) ht (by linarith) bC₁ (apart τ (by linarith)) out aw
      (fun k => ?_) (fun k => (zp _).2) (fun k y y0 y1 y2 => ?_)
    · intro x hx far
      have hA0 : filledDoublingA (-(7 / 25)) = T₀ := filledDoublingA_stacking
      change filledDoublingA (-(7 / 25)) ≤ x.1 at hx
      change EdgeChart N {q | filledDoublingA (-(7 / 25)) ≤ q.1} (1, 0) (min μ (1 / 2) * filledDoublingScale (-(7 / 25)) x.1) (stackChart τ (markAngle (ell := m + 2) (k := i.val + 1) a) (u (i.val + 1)) Zi) x
      rw [filledDoublingScale_stacking, hA0]
      rw [hA0] at hx
      refine fin x hx fun k => ?_
      obtain ⟨h, rfl⟩ := (holeMark n m i).surjective k
      have f := far (.inr h)
      change stackingRadius |Real.log τ| / filledDoublingScale (-(7 / 25)) (filledDoublingA (-(7 / 25))) ≤ holeDist (filledDoublingA (-(7 / 25))) (stackAngles v z.2.1 i h) x at f
      rw [filledDoublingScale_stacking, hA0, annulusRadius_side, hRe, stackAngles_holeMark, div_le_iff₀ (by norm_num)] at f
      rw [norm_markCoord]
      linarith
    · obtain ⟨h, rfl⟩ := (holeMark n m i).surjective k
      have k := (zp (holeEnd n m i h)).1
      rw [en h] at k
      simp only [Zi, Equiv.symm_apply_apply]
      exact k
    · obtain ⟨h, rfl⟩ := (holeMark n m i).surjective k
      have k := zc (holeEnd n m i h).1 (holeEnd n m i h).2
      have e2 : endSheet ((holeEnd n m i h).1, (holeEnd n m i h).2) = i := en h
      rw [e2] at k
      simp only [Zi, Equiv.symm_apply_apply]
      exact stack_collar_mem k (es _) ht (by linarith) bC (V _ (ids _) _).1 (wa _).2 (inP _ (ids _) _) ret (apart (4 * τ) (by rw [r4]; linarith)) (j := holeMark n m i h) rfl rfl y0 y1 y2


end Steklov.Realization.Nonlinear
