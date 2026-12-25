module

public import SteklovLean.Realization.Assembly.FullCutChange
public import SteklovLean.Realization.Assembly.FullCutPlane
public import SteklovLean.Realization.Nonlinear.CollarMembership
public import SteklovLean.Realization.Nonlinear.CutRegular

@[expose] public section

/-! **The sheet at a full cut.** The glued chart of a sheet next to the cut of a full centre is the collar chart, the points beyond the cut are outside all holes, and the charts of a doubling at every point of a full cut are regular in the sense of
`RegularCut`. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_6b5f5689_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The point of the sheet with the coordinates `(ρ, φ)` at the cut of the full centre `(t, θ)` with the scale `l`. -/
def fullCutPoint (t θ l R : ℝ) (x : Pl) : Pl := centreMark t θ l (polarPoint R x)

theorem fullCutPoint_contDiff (t θ l R : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fullCutPoint t θ l R) :=
  (contDiff_const.add ((Complex.reCLM.contDiff.comp (polarPoint_contDiff R)).div_const l)).prodMk (contDiff_const.add ((Complex.imCLM.contDiff.comp (polarPoint_contDiff R)).div_const l))

theorem fullCutPoint_jacobian_pos {l R : ℝ} (hl : l ≠ 0) (hR : 0 < R) (t θ : ℝ) (x : Pl) : 0 < planeJac (fullCutPoint t θ l R) x := by
  have h := polarPoint_hasFDerivAt R x
  have h1 := ((Complex.reCLM.hasFDerivAt.comp x h).const_smul l⁻¹).const_add t
  have h2 := ((Complex.imCLM.hasFDerivAt.comp x h).const_smul l⁻¹).const_add θ
  have d := ((h1.prodMk h2).congr_of_eventuallyEq (f₁ := fullCutPoint t θ l R) (Eventually.of_forall fun z => Prod.ext (by simp [fullCutPoint, centreMark, div_eq_inv_mul]) (by simp [fullCutPoint, centreMark, div_eq_inv_mul]))).fderiv
  have e : planeJac (fullCutPoint t θ l R) x = l⁻¹ ^ 2 * Complex.normSq (polarPoint R x) := by
    rw [planeJac, d, Complex.normSq_apply]
    simp [Jets.planeC_apply]
    ring
  rw [e]
  have n : 0 < ‖polarPoint R x‖ := by rw [norm_polarPoint hR]; positivity
  exact mul_pos (pow_pos_of_ne_zero_sq hl) (Complex.normSq_pos.mpr (norm_pos_iff.mp n))
where
  pow_pos_of_ne_zero_sq {l : ℝ} (hl : l ≠ 0) : 0 < l⁻¹ ^ 2 := by have := inv_ne_zero hl; positivity

theorem centreCoord_fullCutPoint {t θ l R : ℝ} (hl : 0 < l) (hR : 0 < R) {x : Pl} (h : R * Real.exp x.1 < 3 * l) : centreCoord t θ l (fullCutPoint t θ l R x) = polarPoint R x :=
  centreCoord_mark hl (by rw [norm_polarPoint hR]; exact h)

/-- **The glued chart of a sheet at a full cut is the collar chart.** -/
theorem gluedChart_fullCutPoint {J : Type} [Fintype J] {R : ℝ} {t θ l : J → ℝ} {O : Pl → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient} (hv : CentresApart R t θ l) {j : J} (hl : 0 < l j) (hR : 0 < R) (hRl : R ≤ l j) {x : Pl}
    (hx : Real.exp x.1 < 37 / 20) : gluedChart R t θ l O Z (fullCutPoint (t j) (θ j) (l j) R x) = cutChart R (Z j) x := by
  have e : centreCoord (t j) (θ j) (l j) (fullCutPoint (t j) (θ j) (l j) R x) = polarPoint R x := centreCoord_fullCutPoint hl hR (by nlinarith)
  rw [gluedChart_near hv (j := j) (by rw [e, norm_polarPoint hR]; nlinarith), e]
  rfl

/-- **The points of the sheet next to a full cut are outside all holes.** -/
theorem fullCutPoint_outside {T : ReferenceSheet} {R : ℝ} (hR : 0 < R) (apart : CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) fun j => filledDoublingScale T.d (sheetTau T.tF j)) (j : Fin T.γ)
    (far : filledDoublingA T.d + 1 ≤ (T.tF j).val) (hRl : 2 * R ≤ filledDoublingScale T.d (T.tF j).val) {x : Pl} (h0 : 0 < x.1) (h1 : Real.exp x.1 < 37 / 20) :
    filledDoublingA T.d < (fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R x).1 ∧ T.outside R (fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R x) := by
  set l := filledDoublingScale T.d (T.tF j).val with hl
  have l0 : 0 < l := by linarith
  have lt : filledDoublingA T.d < (fullCutPoint (T.tF j).val (T.θF j) l R x).1 := by
    change _ < (T.tF j).val + (polarPoint R x).re / l
    have k : -1 < (polarPoint R x).re / l := by
      rw [lt_div_iff₀ l0]
      have a := (abs_le.mp (Complex.abs_re_le_norm (polarPoint R x))).1
      rw [norm_polarPoint hR] at a
      nlinarith
    linarith
  have e : centreCoord (sheetTau (β := T.β) T.tF (.inl j)) (mixAngle T.θF T.θH (.inl j)) (filledDoublingScale T.d (sheetTau (β := T.β) T.tF (.inl j))) (fullCutPoint (T.tF j).val (T.θF j) l R x) = polarPoint R x :=
    centreCoord_fullCutPoint (t := (T.tF j).val) (θ := T.θF j) l0 hR (by nlinarith)
  have ex := Real.one_lt_exp_iff.mpr h0
  refine ⟨lt, lt.le, fun k => ?_⟩
  have pk := filledDoublingScale_pos_all T.pole.le T.le_half (sheetTau T.tF k)
  change R / filledDoublingScale T.d (sheetTau T.tF k) < _
  rw [div_lt_iff₀ pk, mul_comm, ← norm_centreCoord pk]
  by_cases hk : k = .inl j
  · rw [hk, e, norm_polarPoint hR]
    nlinarith
  · have := (apart (fullCutPoint (T.tF j).val (T.θF j) l R x) (.inl j) k (Ne.symm hk) (by rw [e, norm_polarPoint hR]; nlinarith)).1
    linarith

/-- The collar chart at a full centre far from the axis is in the exterior. -/
theorem fullPiece_exterior {ε c t θ R : ℝ} {Z : ℂ → ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1) (h : FullPiece (1 / 20) ε c t θ (annulusRadius c t) R Z) (h12 : 12 ≤ annulusRadius c t) (hR : 0 < R) (R1 : R ≤ 1 / 4) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {y : ℂ}
    (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : 1 ≤ ‖Z y‖ := by
  set l := annulusRadius c t with hl
  have l0 : 0 < l := by linarith
  let s := 1 / 20 * R
  have hs : 0 < s := by positivity
  have sz {v : Pl} (hv : v ∈ ball (0 : Pl) 1) : ‖s • Jets.planeC v‖ < 1 / 10 * R := by
    have hv' : ‖v‖ < 1 := by simpa using hv
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    have a3 : ‖Jets.planeC v‖ ≤ |v.1| + |v.2| := by simpa [Jets.planeC_apply] using Complex.norm_le_abs_re_add_abs_im (Jets.planeC v)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    change 1 / 20 * R * _ < _
    nlinarith
  have cc := (h 1 s y (ball 0 (1 / 2)) (by norm_num) le_rfl le_rfl (by change 1 / 20 * R ≤ _; linarith) isOpen_ball (convex_ball _ _) subset_rfl fun v hv => by
      have b := sz hv
      have c1 := norm_sub_le_norm_add y (s • Jets.planeC v)
      have c2 := norm_add_le y (s • Jets.planeC v)
      constructor <;> linarith).2.2.1
  have re : |y.re| ≤ 1 / 2 := (Complex.abs_re_le_norm y).trans (by linarith)
  have b0 : ‖Z y - fullCat c t θ l y‖ ≤ ε * (annulusRadius c (t + y.re / l) * (s / l)) := by
    have := cc.bound 0 (by norm_num) 0 (mem_ball_self (by norm_num))
    rw [norm_iteratedFDeriv_zero] at this
    simp only [map_zero, smul_zero, add_zero] at this
    exact this
  have q0 : annulusRadius c (t + y.re / l) ≤ 2 * l := by
    have k : |-(y.re / l)| ≤ 1 / 2 := by
      rw [abs_neg, abs_div, abs_of_pos l0, div_le_iff₀ l0]; nlinarith
    have := annulusRadius_half_le hc hc1 (t + y.re / l) (-(y.re / l)) k
    rw [add_neg_cancel_right] at this
    linarith
  have q1 : ε * (annulusRadius c (t + y.re / l) * (s / l)) ≤ 1 := by
    have q := annulusRadius_pos hc hc1 (t + y.re / l)
    calc _ ≤ 1 * (2 * l * (s / l)) := by gcongr
      _ = 2 * s := by field_simp
      _ ≤ 1 := by change 2 * (1 / 20 * R) ≤ 1; linarith
  have big : 4 ≤ ‖fullCat c t θ l y‖ := (far_radius t h12 re).trans (Jets.radius_le_norm c _ (θ + y.im / l))
  have := norm_sub_norm_le (fullCat c t θ l y) (Z y)
  rw [norm_sub_rev] at this
  linarith

/-- **The charts of a doubling at a full cut are regular**, at every angle. `ε₀`, `R₀` do not depend on the surface; `j` is the full centre on the sheet `T`, whose glued chart has the collar charts `Zs`. -/
theorem regularCut_full : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ R₀ ≤ 1 / 4 ∧ ∀ (T : ReferenceSheet) (N : Pl → ExteriorAmbient) (O : Pl → ExteriorAmbient) (Zs : Fin T.γ ⊕ Fin T.β → ℂ → ExteriorAmbient) (j : Fin T.γ) (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (a S s ρ₀ ε ε' R : ℝ) (X : ℂ → ExteriorAmbient) (Ψ : ℂ → ℂ), filledDoublingScale T.d (T.tF j).val = annulusRadius c (T.tF j).val → 12 ≤ annulusRadius c (T.tF j).val → filledDoublingA T.d + 1 ≤ (T.tF j).val → R = 5 / 2 * ρ₀ →
    FullCutGraph N (Zs (.inl j)) a S s ρ₀ ε X Ψ → (∀ x, fullPlane hc hc1 (T.tF j).val (T.θF j) (X x) = x) → 0 < a → 0 < S → |s| = 1 → 0 < ρ₀ → a * Real.cosh S = R → R ≤ R₀ →
    0 ≤ ε' → ε' ≤ ε₀ → FullPiece (1 / 20) ε' c (T.tF j).val (T.θF j) (annulusRadius c (T.tF j).val) R (Zs (.inl j)) → CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) →
    ∀ φ : ℝ, RegularCut N (gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs) (cutChart R (Zs (.inl j)))
      (fullCutChange (fullPlane hc hc1 (T.tF j).val (T.θF j)) a s R (Zs (.inl j)) φ) (fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} := by
  obtain ⟨ε₀, R₀, h1, h2, H⟩ := full_plane_deriv
  refine ⟨min ε₀ 1, min R₀ (1 / 4), lt_min h1 one_pos, lt_min h2 (by norm_num), min_le_right _ _, ?_⟩
  intro T N O Zs j c hc hc1 a S s ρ₀ ε ε' R X Ψ el far high hRd gr proj ha hS hs hρ hcut hR0 hε hε0 piece apart φ
  have hR : 0 < R := by rw [hRd]; positivity
  have r1 : R ≤ R₀ := hR0.trans (min_le_left _ _)
  have r3 : R ≤ 1 / 4 := hR0.trans (min_le_right _ _)
  have l0 : 0 < filledDoublingScale T.d (T.tF j).val := by rw [el]; linarith
  have ny (x : Pl) : ‖polarPoint R x‖ = R * Real.exp x.1 := norm_polarPoint hR x
  have n0 : ‖polarPoint R (0, φ)‖ = R := by rw [ny]; simp
  obtain ⟨cZ, cl⟩ := H ε' c R _ _ hc hc1 _ far hR r1 hε (hε0.trans (min_le_left _ _)) piece (polarPoint R (0, φ)) (by rw [n0]; linarith) (by rw [n0]; linarith)
  have sZ : ContDiffAt ℝ 3 (cutChart R (Zs (.inl j))) (0, φ) := ContDiffAt.comp (g := Zs (.inl j)) (0, φ) cZ (polarPoint_contDiff R).contDiffAt
  obtain ⟨C, eN⟩ := gr.coordinates hRd (fullPlane_contDiff hc hc1 _ _) proj ha hS hs hρ hcut sZ cl
  have g0 : fullCutChange (fullPlane hc hc1 (T.tF j).val (T.θF j)) a s R (Zs (.inl j)) φ (0, φ) = (s * S, φ) := C.cut.self_of_nhds rfl
  -- the collar chart is an immersion
  have imm : crossOf (fderiv ℝ (cutChart R (Zs (.inl j))) (0, φ)) ≠ 0 := by
    refine crossOf_ne_zero ((injective_iff_map_eq_zero _).mpr fun w hw => ?_)
    have d1 := (cZ.differentiableAt (by norm_num)).hasFDerivAt.comp ((0, φ) : Pl) (polarPoint_hasFDerivAt R (0, φ))
    have e1 : fderiv ℝ (Zs (.inl j)) (polarPoint R (0, φ)) (polarPoint R (0, φ) * Jets.planeC w) = 0 := by
      have e2 : fderiv ℝ (cutChart R (Zs (.inl j))) (0, φ) = _ := d1.fderiv
      rw [e2] at hw
      exact hw
    have dP := (fullPlane_contDiff hc hc1 (T.tF j).val (T.θF j) (n := 1)).contDiffAt.differentiableAt (x := Zs (.inl j) (polarPoint R (0, φ))) (by norm_num)
    have d2 := (dP.hasFDerivAt.comp _ (cZ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have e3 : fderiv ℝ (fun y => fullPlane hc hc1 (T.tF j).val (T.θF j) (Zs (.inl j) y)) (polarPoint R (0, φ)) (polarPoint R (0, φ) * Jets.planeC w) = 0 := by
      refine (congrArg (fun D : ℂ →L[ℝ] ℂ => D (polarPoint R (0, φ) * Jets.planeC w)) d2).trans ?_
      change fderiv ℝ (fullPlane hc hc1 (T.tF j).val (T.θF j)) _ (fderiv ℝ (Zs (.inl j)) _ _) = 0
      rw [e1, map_zero]
    have k := ContinuousLinearMap.le_of_opNorm_le _ cl.2 (polarPoint R (0, φ) * Jets.planeC w)
    rw [ContinuousLinearMap.sub_apply, e3, zero_sub, norm_neg] at k
    change ‖polarPoint R (0, φ) * Jets.planeC w‖ ≤ 1 / 2 * ‖polarPoint R (0, φ) * Jets.planeC w‖ at k
    have z : polarPoint R (0, φ) * Jets.planeC w = 0 := norm_le_zero_iff.mp (by linarith)
    have z' := (mul_eq_zero.mp z).resolve_left (norm_pos_iff.mp (by rw [n0]; exact hR))
    rw [Jets.planeC_apply] at z'
    exact Prod.ext (congrArg Complex.re z') (congrArg Complex.im z')
  have ce : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ) := by fun_prop
  have e1 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Real.exp x.1 < 7 / 4 := ce.eventually (gt_mem_nhds (by simp; norm_num))
  have e2 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 3 / 4 < Real.exp x.1 := ce.eventually (lt_mem_nhds (by simp; norm_num))
  have jm (x : Pl) := (fullCutPoint_jacobian_pos l0.ne' hR (T.tF j).val (T.θF j) x).ne'
  have glued : ∀ᶠ x in 𝓝 ((0, φ) : Pl), gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs
      (fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R x) = cutChart R (Zs (.inl j)) x := by
    filter_upwards [e1] with x hx
    exact gluedChart_fullCutPoint apart (j := .inl j) l0 hR (by change R ≤ filledDoublingScale T.d (T.tF j).val; rw [el]; linarith) (by linarith)
  have sN : ContDiffAt ℝ 3 N (fullCutChange (fullPlane hc hc1 (T.tF j).val (T.θF j)) a s R (Zs (.inl j)) φ (0, φ)) := smooth_of_comp C.smooth C.jacobian.self_of_nhds eN sZ
  have iN := immersion_of_comp eN (sN.differentiableAt (by norm_num)) (C.smooth.differentiableAt (by norm_num)) imm
  rw [g0] at sN iN
  refine ⟨C, eN, sN, iN, glued, ?_, ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr glued, sZ.eventually (by simp)] with x a b
    exact smooth_of_comp (fullCutPoint_contDiff _ _ _ _).contDiffAt (jm x) a b
  · filter_upwards [e1, e2] with x b c
    exact fullPiece_exterior hc hc1 piece far hR r3 hε (hε0.trans (min_le_right _ _)) (y := polarPoint R x) (by rw [ny]; nlinarith) (by rw [ny]; nlinarith)
  · filter_upwards [e1] with x b c
    exact fullCutPoint_outside hR apart j high (by rw [el]; linarith) c (by linarith)


end Steklov.Realization.Nonlinear
