module

public import SteklovLean.Realization.Assembly.DoublingCuts
public import SteklovLean.Realization.Assembly.ProjectedGlobal
public import SteklovLean.Realization.Assembly.StackingHalfSources
public import SteklovLean.Realization.Nonlinear.StackingEdgeCharts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The cuts of the stackings.** The half bridges are placed by `stackFrame`, a small rotation of the frame of the mark; `stackFrame_near`. `stacking_cutsControlled`: all cuts of the charts of a stacking are controlled (`CutsControlled`). -/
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
local instance localInstance_7d5593ef_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
private abbrev Plane := ℝ × ℝ
private abbrev E3 := ExteriorAmbient

/-- The frame of a half bridge is close to the frame of the mark. -/
theorem stackFrame_near : ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ (θ : Real.Angle) (b p η : ℝ), |b| ≤ η → |p| ≤ η → η < r → ∀ X : E3, ‖(stackFrame θ b p).symm X - (halfFrame (4 / 5) θ).symm X‖ ≤ K * η * ‖X‖ := by
  obtain ⟨K, r, hK, hr, h⟩ := recentering_near_identity
  refine ⟨K, r, hK, hr, fun θ b p η hb hp hη X => ?_⟩
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  have n0 : 0 < ‖X‖ := norm_pos_iff.mpr hX
  let Y := ‖X‖⁻¹ • X
  have eX : X = ‖X‖ • Y := by simp only [Y]; rw [smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have nY : ‖Y‖ = 1 := by simp only [Y]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  have k := h b p η hb hp hη ((halfFrame (4 / 5) θ).symm Y) (by rw [LinearIsometryEquiv.norm_map, nY]; norm_num)
  rw [← BridgeScale.stackFrame_symm] at k
  have e : (stackFrame θ b p).symm X - (halfFrame (4 / 5) θ).symm X = ‖X‖ • ((stackFrame θ b p).symm Y - (halfFrame (4 / 5) θ).symm Y) := by
    rw [smul_sub, ← map_smul, ← map_smul, ← eX]
  rw [e, norm_smul, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right k n0.le

/-- Separated centres with other indices. -/
theorem centresApart_reindex {J J' : Type} (f : J' ≃ J) {R : ℝ} {t θ l : J → ℝ} (h : CentresApart R t θ l) : CentresApart R (t ∘ ⇑f) (θ ∘ ⇑f) (l ∘ ⇑f) :=
  fun q j k ne hj => h q (f j) (f k) (f.injective.ne ne) hj

/-- The glued chart does not depend on the indices of the centres. -/
theorem gluedChart_reindex {J J' : Type} (f : J' ≃ J) {R : ℝ} {t θ l : J → ℝ} (h : CentresApart R t θ l) (O : ℝ × ℝ → E3) (Z : J → ℂ → E3) :
    gluedChart R t θ l O Z = gluedChart R (t ∘ ⇑f) (θ ∘ ⇑f) (l ∘ ⇑f) O (Z ∘ ⇑f) := by
  funext q
  by_cases hq : ∃ j, ‖centreCoord (t j) (θ j) (l j) q‖ < 37 / 20 * R
  · obtain ⟨j, hj⟩ := hq
    obtain ⟨k, rfl⟩ := f.surjective j
    rw [gluedChart_near h hj, gluedChart_near (t := t ∘ ⇑f) (θ := θ ∘ ⇑f) (l := l ∘ ⇑f) (centresApart_reindex f h) (j := k) hj]
    rfl
  · have hq' : ¬∃ k, ‖centreCoord ((t ∘ ⇑f) k) ((θ ∘ ⇑f) k) ((l ∘ ⇑f) k) q‖ < 37 / 20 * R := fun ⟨k, hk⟩ => hq ⟨f k, hk⟩
    unfold gluedChart pickDisc
    rw [dif_neg hq, dif_neg hq']

theorem centresApart_of_eq {J J' : Type} (f : J' ≃ J) {R : ℝ} {t θ l : J → ℝ} (h : CentresApart R t θ l) {t' θ' l' : J' → ℝ} (ht : t' = t ∘ ⇑f) (hθ : θ' = θ ∘ ⇑f) (hl : l' = l ∘ ⇑f) : CentresApart R t' θ' l' := by
  rw [ht, hθ, hl]; exact centresApart_reindex f h

theorem gluedChart_of_eq {J J' : Type} (f : J' ≃ J) {R : ℝ} {t θ l : J → ℝ} (h : CentresApart R t θ l) (O : ℝ × ℝ → E3) (Z : J → ℂ → E3) {t' θ' l' : J' → ℝ} {Z' : J' → ℂ → E3} (ht : t' = t ∘ ⇑f) (hθ : θ' = θ ∘ ⇑f)
    (hl : l' = l ∘ ⇑f) (hZ : Z' = Z ∘ ⇑f) : gluedChart R t θ l O Z = gluedChart R t' θ' l' O Z' := by
  rw [ht, hθ, hl, hZ]; exact gluedChart_reindex f h O Z

/-- **The cuts of the stackings of the family.** -/
theorem stacking_cutsControlled (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {W : Plane → Plane} {δ₀ : ℝ} (hW : marksInverse W δ₀) {q Ch d A A₁ r₀ δ K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    (hA : 0 < A) (hr₀ : 0 < r₀) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) (CZ C₁ : ℝ) (hCZ : 0 ≤ CZ) (hC₁ : 0 ≤ C₁) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ e₀ R₀ : ℝ, 0 < e₀ → 0 < R₀ → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) y V O sc R, y.1 = 1 / |Real.log τ| → stackCase gamma B m v χ.χ W q Ch d A A₁ r₀ α δ K τ y V O sc R →
      let n := stackingPhaseCountExcess gamma B
      let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
      (∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) → (∀ X ∈ caseSurface gamma B m v χ.χ W q τ y V O, 1 ≤ ‖X‖) →
      ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v y q τ CZ V gap O Z →
        (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
            (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
        ∀ κ₀ g₀,
        let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ' hδ1' v y τ i).toSheet (κ₀ i) (g₀ i)
        (∀ i j, sheetHole (stackingRadius |Real.log τ|) (T i).tF j < κ₀ i j) →
        CutsControlled (T := T) (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀) (fun e => e.elim) (fun e => stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) (stackingRadius |Real.log τ|) (noFullEnds _) (stackEnds n m) m₀ e₀ R₀ := by
  obtain ⟨m₀, hm₀, edge⟩ := stacking_edgeCharts (stackingPhaseCountExcess gamma B) m χ hψ h0 h1 hM hα hα1 hδ' hδ1' hq hq1 hCh hd (A := A) (A₁ := A₁) (CZ := CZ) (C₁ := C₁) hA hr₀ hW
  obtain ⟨Kf, rf, hKf, hrf, frame⟩ := stackFrame_near
  refine ⟨m₀, hm₀, fun e₀ R₀ he₀ hR₀ => ?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [edge, stackFactor_small (stackingPhaseCountExcess gamma B) m one_pos, stack_middle_slope (stackingPhaseCountExcess gamma B) m hd one_pos, stacking_cosh_cut (stackingPhaseCountExcess gamma B) m hq hq1 hCh, root_log_small (show 0 < min (1 / 10) (min (1 / (4 * (CZ + 1))) (e₀ / (C₁ + 1))) by positivity),
    hrt.eventually_lt_const (show 0 < min (min (R₀ * (2 / 5)) (min rf (e₀ / Kf))) (d / 24) by positivity), hrt.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), lt.eventually_gt_atTop Ch, (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds (show 0 < d / 3 by positivity)),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ edge f1 slope cosh sl hρ s1 hlog (hτd : τ < d / 3) (ht : 0 < τ) (ht1 : τ < 1) v y V O sc R hy1 hcase n h gap hH ext Z zc zp κ₀ g₀ T hκ
  obtain ⟨⟨hY, sep, data⟩, VV, TT, PP, hsc, hRs⟩ := hcase
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hρ', r3⟩ := lt_min_iff.mp hρ
  obtain ⟨r1, hρ''⟩ := lt_min_iff.mp hρ'
  obtain ⟨r2, r4⟩ := lt_min_iff.mp hρ''
  have hlog' : ‖y.2.2‖ < |Real.log τ| := hY.trans hlog
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s h
  have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have hR : 0 < stackingRadius |Real.log τ| := by rw [hRe]; positivity
  have hA0 : filledDoublingA (-(7 / 25)) = T₀ := filledDoublingA_stacking
  have hc0 : filledDoublingC (-(7 / 25)) = 4 / 5 := filledDoublingC_stacking
  have hsd : filledDoublingScale (-(7 / 25)) (filledDoublingA (-(7 / 25))) = 4 / 5 := by rw [filledDoublingScale_stacking, hA0, annulusRadius_side]
  have sgn (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have sabs {S : ℝ} (hS : 0 < S) (r : Bool) : |endSign r * S| = S := by rw [abs_mul, sgn, one_mul, abs_of_pos hS]
  have cs {S : ℝ} (r : Bool) : Real.cosh (endSign r * S) = Real.cosh S := by rw [← Real.cosh_abs, abs_mul, sgn, one_mul, Real.cosh_abs]
  have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
  have b1 : CZ * (τ * |Real.log τ|) ≤ 1 / 4 := by
    have k := sl.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at k
    have k2 : τ ≤ Real.sqrt τ := by nlinarith [Real.mul_self_sqrt ht.le]
    have k3 : τ * |Real.log τ| ≤ Real.sqrt τ * |Real.log τ| := mul_le_mul_of_nonneg_right k2 (abs_nonneg _)
    nlinarith
  have b2 : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ e₀ := by
    have k := sl.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at k
    nlinarith
  have apart (i : Fin (m + 2)) : MarksApart τ (markAngle (ell := m + 2) (k := i.val + 1) a) := by
    refine marksApart_of_dist (d := d) (θ := fun j : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) => a j.1.val.val j.2) ?_ (by linarith)
    rintro ⟨⟨⟨i', hi⟩, i0, ik⟩, j⟩ ⟨⟨⟨r, hr'⟩, r0, rk⟩, l⟩ ne
    change i' = i.val + 1 - 1 ∨ i' = i.val + 1 at ik
    change r = i.val + 1 - 1 ∨ r = i.val + 1 at rk
    have near : r = i' ∨ r + 1 = i' ∨ r = i' + 1 := by omega
    refine marks_apart sep ⟨i0, hi⟩ ⟨r0, hr'⟩ near j l fun e => ne ?_
    obtain ⟨h1, h2⟩ := Sigma.mk.inj e
    subst h1
    rw [eq_of_heq h2]
  have idx (i : Fin (m + 2)) : sheetTau (β := stackHoles n m i) (T i).tF = (fun _ => T₀) ∘ ((Equiv.emptySum (Fin 0) _).trans (holeMark n m i)) ∧ mixAngle (T i).θF (T i).θH = markAngle (ell := m + 2) (k := i.val + 1) a ∘ ((Equiv.emptySum (Fin 0) _).trans (holeMark n m i)) ∧
      (fun j => filledDoublingScale (T i).d (sheetTau (β := stackHoles n m i) (T i).tF j)) = (fun _ => 4 / 5) ∘ ((Equiv.emptySum (Fin 0) _).trans (holeMark n m i)) := by
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> rcases j with j | j
    · exact j.elim0
    · exact hA0
    · exact j.elim0
    · exact stackAngles_holeMark v y i j
    · exact j.elim0
    · exact hsd
  have ed := edge v y hy1 hY sep data hH V O VV TT ext Z zc zp κ₀ g₀
  refine ⟨fun e => e.elim, fun e => e.1.elim, fun p => ⟨?_, fun φ hφ dY w => ?_⟩⟩
  swap
  · have hS := neckDN_pos (hH p.1)
    have mem : ((endSign p.2 * stackingCutLength |Real.log τ| (bridgeWeight v q τ y p.1), φ) : ℝ × ℝ) ∈ halfBox (stackingCutLength |Real.log τ| (bridgeWeight v q τ y p.1)) := ⟨(sabs hS p.2).le, hφ.le⟩
    have z0 : (fun x => 0 + (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).qH p.1 ((stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).YH p.1 x)) =
      fun x => (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).qH p.1 ((stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).YH p.1 x) := funext fun x => zero_add _
    rw [z0] at dY ⊢
    obtain ⟨E, hE⟩ := (ed.neckH p.1 _ mem).extends_
    have k := edge_lower hE mem (box_unique hS (by positivity) _ mem) dY w
    refine le_trans (le_of_eq ?_) k
    change _ = m₀ * (s (p.1.1.val + 1) p.1.2 * Real.cosh (endSign p.2 * stackingCutLength |Real.log τ| (bridgeWeight v q τ y p.1))) * ‖w‖
    rw [cs, cosh v y hy1 hY p.1, hRe]
  · suffices main : ∀ (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) (x : StackBridge n m × Bool), (stackEnds n m).symm ⟨i, j⟩ = x → ∃ (Z' : ℂ → E3) (θ : Real.Angle) (L : E3 ≃ₗᵢ[ℝ] E3),
        (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).ZH i j = cutChart (stackingRadius |Real.log τ|) Z' ∧
          Wide.IsHalfCut (T i) (fun q' => 0 + (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).qH x.1 ((stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).YH x.1 q')) ((stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).X i) Z' j θ L ((stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).aH x.1)
            (stackingCutLength |Real.log τ| (bridgeWeight v q τ y x.1)) (endSign x.2) (stackingRadius |Real.log τ|) e₀ R₀ from main _ _ p (Equiv.symm_apply_apply _ _)
    rintro i j _ rfl
    let x := (stackEnds n m).symm ⟨i, j⟩
    have en : endSheet x = i := endSheet_stackEnds_symm (n := n) (m := m) ⟨i, j⟩
    let i' := x.1.1.val + 1
    have hi : i' ∈ Finset.Ioo 0 (m + 2) := Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩
    have hi' := Finset.mem_Ioo.mp hi
    have ho := (stack_middle_bound hq hq1.le ht ht1 hlog' sep (by linarith) data _ hi' x.1.2).1.trans f1
    have hp := (slope v q y hq hq1.le hlog' sep data _ hi' x.1.2).2
    have hS := neckDN_pos (hH x.1)
    have ha : 0 < s i' x.1.2 := (TT _ hi x.1.2).1.2.1.2.1
    have piece := (zp x).1
    rw [en] at piece
    obtain ⟨f, Ψ, gr⟩ := stackingHalfNeck_graph (τ := τ) (χ := χ.χ) h1 (S := stackingCutLength |Real.log τ| (bridgeWeight v q τ y x.1)) ha (stackGapSlope (m + 2) a s h i' x.1.2) x.2 (zc x.1 x.2)
    refine ⟨Z x, a i' x.1.2, stackFrame (a i' x.1.2) (stackMiddle a u i' x.1.2) (stackMiddleSlope a u i' x.1.2), ?_, ?_⟩
    · rw [hRe]; rfl
    exact
      { angle := congrArg Real.Angle.toReal (physicalAngle_bridge v y x.1).symm
        lower := by change 1 / 2 ≤ filledDoublingC (-(7 / 25)); rw [hc0]; norm_num
        upper := hc0.le
        sheet := by
          let Zs : Fin 0 ⊕ Fin (stackHoles n m i) → ℂ → E3 := Sum.elim (fun j => j.elim0) fun j => Z (holeEnd n m i j)
          refine ⟨fun y => outerSheet (4 / 5) (u (i.val + 1)) (StackOuter.cylinderPoint T₀ y), Zs, rfl, ?_⟩
          rw [hRe]
          refine gluedChart_of_eq ((Equiv.emptySum (Fin 0) _).trans (holeMark n m i)) (marksApart_centres (apart i)) (fun y => outerSheet (4 / 5) (u (i.val + 1)) (StackOuter.cylinderPoint T₀ y)) (fun k => Z (holeEnd n m i ((holeMark n m i).symm k))) (idx i).1 (idx i).2.1 (idx i).2.2 ?_
          funext j
          rcases j with j | j
          · exact j.elim0
          · change Z (holeEnd n m i j) = Z (holeEnd n m i ((holeMark n m i).symm (holeMark n m i j)))
            rw [Equiv.symm_apply_apply]
        graph := by
          refine ⟨_, f, Ψ, by positivity, b1, ?_⟩
          have e1 : 2 / 5 * stackingRadius |Real.log τ| = Real.sqrt τ := by rw [hRe]; ring
          have z0 : (fun q' => 0 + (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).qH x.1 ((stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).YH x.1 q')) =
            fun q' => (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).qH x.1 ((stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀).YH x.1 q') := funext fun x => zero_add _
          rw [e1, z0]
          exact gr
        frame := fun X => by
          change ‖_ - (halfFrame (filledDoublingC (-(7 / 25))) _).symm X‖ ≤ _
          rw [hc0]
          have k := frame (a i' x.1.2) _ _ (Real.sqrt τ) (ho.trans_eq (one_mul _)) (hp.trans_eq (one_mul _)) r2 X
          refine k.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [lt_div_iff₀ hKf] at r4
          linarith
        waist := ha
        length := hS
        sign := sgn x.2
        radius := hR
        cut := by rw [hRe]; exact cosh v y hy1 hY x.1
        small := by rw [hRe]; linarith
        collar := by
          refine ⟨_, by positivity, b2, ?_⟩
          change HalfPiece (1 / 20) _ (filledDoublingC (-(7 / 25))) _ _ _
          rw [hc0, hRe]
          exact ⟨piece.1.2, piece.2⟩
        edge := by rw [hRe]; exact (zp x).2
        apart := by
          rw [hRe]
          exact centresApart_of_eq ((Equiv.emptySum (Fin 0) _).trans (holeMark n m i)) (marksApart_centres (apart i)) (idx i).1 (idx i).2.1 (idx i).2.2
        collarSize := hκ i (.inr j) }


end SteklovLean.Realization.Assembly
