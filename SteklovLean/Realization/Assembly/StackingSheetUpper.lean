module

public import SteklovLean.Realization.Assembly.ScaleNearCentre
public import SteklovLean.Realization.Assembly.StackingSheetSources

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The scale on the sheets of a stacking**: the Lipschitz bound along the chart of the sheet, and the bound by the conformal factor away from the collars. -/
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
local instance localInstance_07ecaa00_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
private abbrev Plane := ℝ × ℝ

theorem stackNormLE_zero {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ) (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge) (R : ExteriorAmbient → ℝ) (α κ δ : ℝ) :
    stackNormLE a o p ell ρ u D R α κ δ 0 (fun _ => 0) := by
  refine ⟨fun X _ => ⟨by simp, fun Y _ => by simp⟩, fun k _ => ?_⟩
  simp [endNormAt]

/-- The scale at a point of the sheet is at most three times the conformal factor. -/
theorem stackingScale_sheet_le {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ δ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}
    (hδ : δ ≤ 1 / 8) (h : stackingScale a o p ell ρ δ u D s R) {k : ℕ} (hk : k ∈ Finset.Icc 1 ell) {q : stackCylinder} (hq : q ∈ stackCut a o p ell ρ k (u k)) : R (outerSheet (4 / 5) (u k) q) ≤ 3 * annulusRadius (4 / 5) q.1 := by
  have low : 4 / 5 ≤ annulusRadius (4 / 5) q.1 := by
    refine annulusRadius_side.symm.le.trans ?_
    have a0 : 0 ≤ T₀ := Real.artanh_nonneg (by norm_num)
    have q0 : T₀ ≤ q.1 := q.1.2
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans q0)]; exact q0)) (neckScale_pos (by norm_num) (by norm_num)).le
  obtain ⟨h1, -, h3, -⟩ := h.2.2 k hk q hq
  by_cases near : ∃ i, ∃ (_ : i ∈ Finset.Ioo 0 ell) (_ : i = k - 1 ∨ i = k) (j : Fin (N i)), ‖outerSheet (4 / 5) (u k) q - stackPoint (a i j) (o i j) (p i j)‖ ≤ δ
  · obtain ⟨i, i1, i2, j, hj⟩ := near
    have := (h1 i i1 i2 j hj).2.2
    linarith
  · push Not at near
    have := (h3 fun i i1 i2 j => (near i i1 i2 j).le).2
    linarith

/-- **The sheets of a stacking.** -/
theorem stacking_sheet_upper (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {W : Plane → Plane} {δ₀ : ℝ} (hW : marksInverse W δ₀) {q Ch d A A₁ r₀ δ K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    (hA : 0 < A) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) (CZ C₁ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) y V O sc R, y.1 = 1 / |Real.log τ| → stackCase gamma B m v χ.χ W q Ch d A A₁ r₀ α δ K τ y V O sc R → caseScaleEnds gamma B m v q δ K τ y R →
      let n := stackingPhaseCountExcess gamma B
      let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
      let N := caseSurface gamma B m v χ.χ W q τ y V O
      (∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) → (∀ X ∈ N, 1 ≤ ‖X‖) →
      ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v y q τ CZ V gap O Z →
        (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
            (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
        ∀ κ₀ g₀,
        let G := stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀
        let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ' hδ1' v y τ i).toSheet (κ₀ i) (g₀ i)
        ∀ i, SheetLipschitz (T i) (stackingRadius |Real.log τ|) Λ (fun p => R (G.X i p)) ∧ ∀ p ∈ closedOutside (T i) (stackingRadius |Real.log τ|), (∀ j, 7 / 4 * sheetHole (stackingRadius |Real.log τ|) (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p) → R (G.X i p) ≤ 3 * filledDoublingScale (T i).d p.1 := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨ζ, μ, hζ, hζ1, -, away⟩ := stacking_sheets_retained n m (C := Ch) hd hq hq1.le
  obtain ⟨m₀, hm₀, edge⟩ := stacking_edgeCharts n m χ hψ h0 h1 hM hα hα1 hδ' hδ1' hq hq1 hCh hd (A := A) (A₁ := A₁) (CZ := CZ) (C₁ := C₁) hA hr₀ hW
  obtain ⟨L, Λ, C₂, hL, hΛ, hC₂, err⟩ := stack_sheetError hδ hδ1 hα hα1.le hδ'.le hδ1'.le (K := μ) hm₀ 1
  refine ⟨Λ, hΛ, ?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [away, edge, stack_sheet_setting n m hq hq1.le hCh hd hA hζ, root_log_small (show 0 < min (1 / 10) (δ / (20 * (|CZ| + |C₁| + 1))) by positivity),
    hrt.eventually_lt_const (show 0 < min (min (1 / (16 * A)) (δ / 1000)) (d / 24) by positivity), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ away edge sets sl hρ (ht : 0 < τ) (ht1 : τ < 1) v y V O sc R hy1 hcase hends n' h gap Nn hH ext Z zc zp κ₀ g₀ G T i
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
  have pcs (k) : CollarPiece (1 / 20) C₁ τ (markAngle (ell := m + 2) (k := i.val + 1) a k) (u (i.val + 1)) (Zi k) := by
    obtain ⟨h', rfl⟩ := (holeMark n m i).surjective k
    have k := (zp (holeEnd n m i h')).1
    rw [en h'] at k
    simp only [Zi, Equiv.symm_apply_apply]
    exact k
  have E := err (a := a) (o := o) (p := p) (ell := m + 2) (u := u) (D := D) (k := i.val + 1) (s := sc) (R := R) ht r2.le bC₁ hζ1 set hRs hends hsc (apart τ (by linarith))
    (fun x hx far => ret x hx (fun j => by linarith [far j]) fun j => .inl (by linarith [far j])) up Zi pcs (fun k y y0 y1 y2 => ?_) (fun x hx far => ?_) (fun _ => 0) 0 le_rfl (stackNormLE_zero _ _ _ _ _ _ _ _ _ _ _)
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
    refine ⟨Er.lip, fun x hx far => ?_⟩
    have hx1 : T₀ ≤ x.1 := e1 ▸ hx.1
    have far' (k) : 7 / 4 * (5 / 2 * Real.sqrt τ) ≤ ‖Steklov.Realization.Analytic.markCoord (markAngle (ell := m + 2) (k := i.val + 1) a k) x‖ := by
      obtain ⟨j, rfl⟩ := f.surjective k
      have k := far j
      rw [congrFun e2 j, congrFun e3 j, congrFun e4 j] at k
      change 7 / 4 * (5 / 2 * Real.sqrt τ / (4 / 5)) ≤ holeDist T₀ (markAngle (ell := m + 2) (k := i.val + 1) a (f j)) x at k
      rw [norm_markCoord]
      linarith
    have inC := ret x hx1 (fun j => by linarith [far' j]) fun j => .inl (by linarith [far' j])
    have eX : G.X i x = outerSheet (4 / 5) (u (i.val + 1)) (StackOuter.cylinderPoint T₀ x) := stackChart_away pcs hx1 fun j => by linarith [far' j]
    have z1 : ((StackOuter.cylinderPoint T₀ x).1 : ℝ) = x.1 := max_eq_right hx1
    have k := stackingScale_sheet_le hδ1 hRs (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : i.val + 1 ∈ Finset.Icc 1 (m + 2)) inC
    rw [z1, ← eX, ← e5] at k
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
