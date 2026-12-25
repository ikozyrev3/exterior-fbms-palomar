module

public import SteklovLean.Realization.Assembly.FullCutMinimal
public import SteklovLean.Realization.Nonlinear.CollarNormal

@[expose] public section

/-! **The full cuts of a doubling.** The unit normal of a collar chart near a full cut of radius `R` turns by `O(1/R)`; `IsFullCut` collects the properties of a full cut of a doubling, and `fullCut_constants` gives the constants for which the charts at the cut are
regular and the normal is controlled. With these `fullHeight_minimal`: the glued height of a surface with mean curvature zero is `C²` at every point of the cut. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_f723aed6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The jet of the collar chart of a full centre in real coordinates. -/
theorem fullPiece_jet {ε c t θ R : ℝ} {Z : ℂ → ExteriorAmbient} (c0 : 0 < c) (c1 : c < 1) (h : FullPiece (1 / 20) ε c t θ (annulusRadius c t) R Z) (h12 : 12 ≤ annulusRadius c t) (hR : 0 < R) (R1 : R ≤ 1 / 4) (hε : 0 ≤ ε) {q : Pl}
    (y1 : 3 / 4 * R < ‖Jets.planeC q‖) (y2 : ‖Jets.planeC q‖ < 7 / 4 * R) : (∀ v, (1 / 2 - 2 * ε) * ‖v‖ ≤ ‖fderiv ℝ (fun q => Z (Jets.planeC q)) q v‖) ∧
      ∀ v w, ‖fderiv ℝ (fderiv ℝ fun q => Z (Jets.planeC q)) q v w‖ ≤ (2 + 40 * ε / R) * (‖v‖ * ‖w‖) := by
  set l := annulusRadius c t with hl
  have l0 : 0 < l := by linarith
  let s := 1 / 20 * R
  have hs : 0 < s := by positivity
  set y := Jets.planeC q with hy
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
  have z0 := mem_ball_self (x := (0 : Pl)) (show (0 : ℝ) < 1 / 2 by norm_num)
  have re : |y.re| ≤ 1 / 2 := (Complex.abs_re_le_norm y).trans (by linarith)
  have re' : |y.re / l| ≤ 1 / 2 := by rw [abs_div, abs_of_pos l0, div_le_iff₀ l0]; nlinarith
  have rad2 : annulusRadius c (t + y.re / l) ≤ 2 * l := by
    have := annulusRadius_half_le c0 c1 (t + y.re / l) (-(y.re / l)) (by rwa [abs_neg])
    rw [add_neg_cancel_right] at this
    linarith
  have rad := annulusRadius_half_le c0 c1 t (y.re / l) re'
  have q1 : ε * (annulusRadius c (t + y.re / l) * (s / l)) ≤ 2 * ε * s := by
    calc _ ≤ ε * (2 * l * (s / l)) := by gcongr
      _ = _ := by field_simp
  have e1 : ((t, θ) + l⁻¹ • q : Pl).1 = t + y.re / l := by simp [hy, Jets.planeC_apply, div_eq_inv_mul]
  -- the catenoid in real coordinates
  let Q : Pl → ExteriorAmbient := fun q => catPos c ((t, θ) + l⁻¹ • q)
  have eQ (q : Pl) : fullCat c t θ l (Jets.planeC q) = Q q := by
    change catPos c _ = catPos c _
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [centreMark, Jets.planeC_apply, div_eq_inv_mul]
  let F : Pl → ExteriorAmbient := fun q => Z (Jets.planeC q) - Q q
  have eF : (fun v => Z (y + s • Jets.planeC v) - (normalPhase c (centreMark t θ l (y + s • Jets.planeC v))).1) = fun v => F (q + s • v) := funext fun v => by
    have a : y + s • Jets.planeC v = Jets.planeC (q + s • v) := by rw [map_add, map_smul]
    rw [a]
    change _ - fullCat c t θ l (Jets.planeC (q + s • v)) = _
    rw [eQ]
  have b1 := cc.bound 1 (by norm_num) 0 z0
  have b2 := cc.bound 2 (by norm_num) 0 z0
  rw [eF] at b1 b2
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at b1
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at b2
  have sZ : ContDiffAt ℝ 2 (fun q => Z (Jets.planeC q)) q := ContDiffAt.comp q (g := Z) ((fullPiece_close c0 c1 h hR (by linarith) hε y1 y2).1.of_le (by norm_num)) Jets.planeC.contDiff.contDiffAt
  have sQ : ContDiffAt ℝ 2 Q q := ((catPos_contDiff c).of_le (by simp)).contDiffAt.comp q (contDiffAt_const.add (contDiffAt_id.const_smul _))
  have sF : ContDiffAt ℝ 2 F (q + s • (0 : Pl)) := by rw [smul_zero, add_zero]; exact sZ.sub sQ
  have d1 (v : Pl) : ‖fderiv ℝ F q v‖ ≤ 2 * ε * ‖v‖ := by
    have k := (fderiv ℝ (fun v => F (q + s • v)) 0).le_of_opNorm_le (b1.trans q1) v
    rw [fderiv_affine s q (sF.differentiableAt (by norm_num)), norm_smul, Real.norm_of_nonneg hs.le, smul_zero, add_zero] at k
    exact le_of_mul_le_mul_left (k.trans_eq (by ring)) hs
  have d2 (v w : Pl) : ‖fderiv ℝ (fderiv ℝ F) q v w‖ ≤ 40 * ε / R * (‖v‖ * ‖w‖) := by
    have k0 := (fderiv ℝ (fderiv ℝ fun v => F (q + s • v)) 0).le_of_opNorm_le (b2.trans q1) v
    have k := (fderiv ℝ (fderiv ℝ fun v => F (q + s • v)) 0 v).le_of_opNorm_le k0 w
    rw [fderiv2_affine s q sF, norm_smul, Real.norm_of_nonneg (by positivity), smul_zero, add_zero] at k
    refine le_of_mul_le_mul_left (k.trans_eq ?_) (mul_pos hs hs)
    simp only [s]; field_simp; ring
  have t1 (v : Pl) : 1 / 2 * ‖v‖ ≤ ‖fderiv ℝ Q q v‖ := by
    have e : fderiv ℝ Q q v = l⁻¹ • fderiv ℝ (catPos c) ((t, θ) + l⁻¹ • q) v := fderiv_affine l⁻¹ _ ((catPos_contDiff c).differentiable (by simp) _) v
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have k := catPos_lower c0 c1 ((t, θ) + l⁻¹ • q) v
    rw [e1] at k
    calc 1 / 2 * ‖v‖ = l⁻¹ * (l / 2 * ‖v‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right rad (norm_nonneg v)).trans k) (by positivity)
  have t2 (v w : Pl) : ‖fderiv ℝ (fderiv ℝ Q) q v w‖ ≤ 2 * (‖v‖ * ‖w‖) := by
    have e : fderiv ℝ (fderiv ℝ Q) q v w = (l⁻¹ * l⁻¹) • fderiv ℝ (fderiv ℝ (catPos c)) ((t, θ) + l⁻¹ • q) v w := fderiv2_affine l⁻¹ _ ((catPos_contDiff c).of_le (by simp)).contDiffAt v w
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have k := catPos_second c0 c1 ((t, θ) + l⁻¹ • q) v w
    rw [e1] at k
    have li : l⁻¹ * 16 ≤ 2 := by rw [inv_mul_le_iff₀ l0]; linarith
    calc _ ≤ (l⁻¹ * l⁻¹) * (8 * (2 * l) * (‖v‖ * ‖w‖)) := by gcongr; exact k.trans (by gcongr)
      _ = l⁻¹ * 16 * (‖v‖ * ‖w‖) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right li (by positivity)
  have eZ : (fun q => Z (Jets.planeC q)) = fun q => F q + Q q := funext fun q => (sub_add_cancel _ _).symm
  have sF' : ContDiffAt ℝ 2 F q := sZ.sub sQ
  have f1 : fderiv ℝ (fun q => F q + Q q) =ᶠ[𝓝 q] fun q => fderiv ℝ F q + fderiv ℝ Q q := by
    filter_upwards [sF'.eventually (by simp), sQ.eventually (by simp)] with x h1 h2 using fderiv_fun_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  rw [eZ]
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · rw [f1.self_of_nhds]
    change _ ≤ ‖fderiv ℝ F q v + fderiv ℝ Q q v‖
    have a := norm_sub_le (fderiv ℝ F q v + fderiv ℝ Q q v) (fderiv ℝ F q v)
    rw [add_sub_cancel_left] at a
    linarith [d1 v, t1 v]
  · rw [f1.fderiv_eq, fderiv_fun_add ((sF'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) ((sQ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
    refine (norm_add_le (fderiv ℝ (fderiv ℝ F) q v w) (fderiv ℝ (fderiv ℝ Q) q v w)).trans ?_
    linarith [d2 v w, t2 v w]

/-- The turn of the normal in the coordinates of a cut, from the jet of the chart in real coordinates. -/
theorem cut_normal_of_jet {R m K : ℝ} {Z : ℂ → ExteriorAmbient} {x : Pl} (hR : 0 < R) (hm : 0 < m) (sZ : ContDiffAt ℝ 3 Z (polarPoint R x)) (low : ∀ v, m * ‖v‖ ≤ ‖fderiv ℝ (fun q => Z (Jets.planeC q)) ((polarPoint R x).re, (polarPoint R x).im) v‖)
    (up : ∀ v w, ‖fderiv ℝ (fderiv ℝ fun q => Z (Jets.planeC q)) ((polarPoint R x).re, (polarPoint R x).im) v w‖ ≤ K * (‖v‖ * ‖w‖)) :
    DifferentiableAt ℝ (chartNormal (cutChart R Z)) x ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) x v‖ ≤ K / m ^ 2 * ‖fderiv ℝ (cutChart R Z) x v‖ := by
  let Y : Pl → ExteriorAmbient := fun q => Z (Jets.planeC q)
  let ψ : Pl → Pl := fun x => ((polarPoint R x).re, (polarPoint R x).im)
  have eY : (fun x => Y (ψ x)) = cutChart R Z := rfl
  have sY : ContDiffAt ℝ 3 Y (ψ x) := ContDiffAt.comp (ψ x) (g := Z) sZ Jets.planeC.contDiff.contDiffAt
  have inj : Injective (fderiv ℝ Y (ψ x)) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have := low v
    change _ ≤ ‖fderiv ℝ Y (ψ x) v‖ at this
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this hm)
  have dn := (chartNormal_contDiffAt sY inj).differentiableAt (by norm_num)
  have near : ∀ᶠ z in 𝓝 (ψ x), Injective (fderiv ℝ Y z) := by
    have cr : ContinuousAt (fun y => crossOf (fderiv ℝ Y y)) (ψ x) := crossOf_contDiff.continuous.continuousAt.comp (sY.fderiv_right (m := 2) (by norm_num)).continuousAt
    exact (cr.eventually_ne (crossOf_ne_zero inj)).mono fun y hy => injective_of_cross hy
  have key := normal_derivative_le (n := chartNormal Y) hm (sY.of_le (by norm_num)) low up dn.hasFDerivAt (near.mono fun z hz => unitCross_norm hz)
    (Eventually.of_forall fun z v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v)
  have sψ (x : Pl) : ContDiffAt ℝ 3 ψ x := ((Complex.reCLM.contDiff.comp (polarPoint_contDiff R)).prodMk (Complex.imCLM.contDiff.comp (polarPoint_contDiff R))).contDiffAt
  have Jψ (x : Pl) : 0 < planeJac ψ x := by
    have h := polarPoint_hasFDerivAt R x
    have d := ((Complex.reCLM.hasFDerivAt.comp x h).prodMk (Complex.imCLM.hasFDerivAt.comp x h)).fderiv
    have e : planeJac ψ x = Complex.normSq (polarPoint R x) := by
      change (fderiv ℝ ψ x (1, 0)).1 * (fderiv ℝ ψ x (0, 1)).2 - (fderiv ℝ ψ x (1, 0)).2 * (fderiv ℝ ψ x (0, 1)).1 = _
      rw [show fderiv ℝ ψ x = _ from d, Complex.normSq_apply]
      simp [Jets.planeC_apply]
    rw [e]
    have n : 0 < ‖polarPoint R x‖ := by rw [norm_polarPoint hR]; positivity
    exact Complex.normSq_pos.mpr (norm_pos_iff.mp n)
  have eN : chartNormal (cutChart R Z) =ᶠ[𝓝 x] fun x => chartNormal Y (ψ x) := by
    filter_upwards [(sψ x).continuousAt.eventually (sY.eventually (by simp))] with x hx
    rw [← eY]
    exact chartNormal_comp (hx.differentiableAt (by norm_num)) ((sψ x).differentiableAt (by norm_num)) (Jψ x)
  have dψ := (sψ x).differentiableAt (by norm_num)
  have h1 := (dn.hasFDerivAt.comp x dψ.hasFDerivAt).congr_of_eventuallyEq eN
  refine ⟨h1.differentiableAt, fun v => ?_⟩
  have h2 : fderiv ℝ (cutChart R Z) x = (fderiv ℝ Y (ψ x)).comp (fderiv ℝ ψ x) := ((sY.differentiableAt (by norm_num)).hasFDerivAt.comp x dψ.hasFDerivAt).fderiv
  rw [h1.fderiv, h2]
  exact key (fderiv ℝ ψ x v)

/-- **The normal of the collar chart of a full centre turns by `O(1/R)`.** -/
theorem full_collar_normal {ε c t θ R : ℝ} {Z : ℂ → ExteriorAmbient} (c0 : 0 < c) (c1 : c < 1) (h : FullPiece (1 / 20) ε c t θ (annulusRadius c t) R Z) (h12 : 12 ≤ annulusRadius c t) (hR : 0 < R) (R1 : R ≤ 1 / 4) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (φ : ℝ) :
    DifferentiableAt ℝ (chartNormal (cutChart R Z)) (0, φ) ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) (0, φ) v‖ ≤ 112 / R * ‖fderiv ℝ (cutChart R Z) (0, φ) v‖ := by
  have np : ‖polarPoint R (0, φ)‖ = R := by rw [norm_polarPoint hR]; simp
  have pp : Jets.planeC ((polarPoint R (0, φ)).re, (polarPoint R (0, φ)).im) = polarPoint R (0, φ) := rfl
  obtain ⟨j1, j2⟩ := fullPiece_jet c0 c1 h h12 hR R1 hε (q := ((polarPoint R (0, φ)).re, (polarPoint R (0, φ)).im)) (by rw [pp, np]; linarith) (by rw [pp, np]; linarith)
  have k := cut_normal_of_jet (m := 1 / 4) (K := 7 / R) hR (by norm_num) (fullPiece_close c0 c1 h hR (by linarith) hε (by rw [np]; linarith) (by rw [np]; linarith)).1
    (fun v => (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)).trans (j1 v)) fun v w => (j2 v w).trans (mul_le_mul_of_nonneg_right (by
      rw [le_div_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']; linarith) (by positivity))
  exact ⟨k.1, fun v => (k.2 v).trans_eq (by congr 1; field_simp; norm_num)⟩

/-- **A full cut of a doubling.** The neck `N` has the waist `a` and the length `S`, the cut is its end `s S`; `j` is the full centre of the sheet `T` with the glued chart `X` and the collar chart `Z`. `e₀`, `R₀` bound the closeness and the radius. -/
structure IsFullCut (T : ReferenceSheet) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.γ) (a S s R e₀ R₀ : ℝ) : Prop where
  scale : filledDoublingScale T.d (T.tF j).val = annulusRadius c (T.tF j).val
  far : 12 ≤ annulusRadius c (T.tF j).val
  high : filledDoublingA T.d + 1 ≤ (T.tF j).val
  sheet : ∃ (O : Pl → ExteriorAmbient) (Zs : Fin T.γ ⊕ Fin T.β → ℂ → ExteriorAmbient), Zs (.inl j) = Z ∧ X = gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs
  graph : ∃ (ε : ℝ) (X₀ : ℂ → ExteriorAmbient) (Ψ : ℂ → ℂ), FullCutGraph N Z a S s (2 / 5 * R) ε X₀ Ψ ∧ ∀ x, fullPlane hc hc1 (T.tF j).val (T.θF j) (X₀ x) = x
  waist : 0 < a
  length : 0 < S
  sign : |s| = 1
  radius : 0 < R
  cut : a * Real.cosh S = R
  small : R ≤ R₀
  collar : ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ e₀ ∧ FullPiece (1 / 20) ε c (T.tF j).val (T.θF j) (annulusRadius c (T.tF j).val) R Z
  apart : CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) fun j => filledDoublingScale T.d (sheetTau T.tF j)
  collarSize : sheetHole (β := T.β) R T.tF (.inl j) < T.κ (.inl j)
  collarOne : T.κ (.inl j) ≤ 1

/-- **The constants of the full cuts**: for closeness `e₀` and `R ≤ R₀` the coordinate change at the cut exists and the normal turns by at most `112/R`. -/
theorem fullCut_constants : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ R₀ ≤ 1 / 4 ∧ ∀ (T : ReferenceSheet) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.γ) (a S s R : ℝ), IsFullCut T hc hc1 N X Z j a S s R e₀ R₀ →
    ∀ φ : ℝ, RegularCut N X (cutChart R Z) (fullCutChange (fullPlane hc hc1 (T.tF j).val (T.θF j)) a s R Z φ) (fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} ∧
      DifferentiableAt ℝ (chartNormal (cutChart R Z)) (0, φ) ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) (0, φ) v‖ ≤ 112 / R * ‖fderiv ℝ (cutChart R Z) (0, φ) v‖ := by
  obtain ⟨e₁, R₁, h1, h2, h3, H⟩ := regularCut_full
  refine ⟨min e₁ (1 / 8), R₁, lt_min h1 (by norm_num), h2, h3, ?_⟩
  intro T c hc hc1 N X Z j a S s R h φ
  obtain ⟨el, far, high, ⟨O, Zs, rfl, rfl⟩, ⟨ε, X₀, Ψ, gr, proj⟩, ha, hS, hs, hR, hcut, hR0, ⟨ε', e0, e1, hZ⟩, apart, -, -⟩ := h
  exact ⟨H T N O Zs j c hc hc1 a S s _ ε ε' R X₀ Ψ el far high (by ring) gr proj ha hS hs (by positivity) hcut hR0 e0 (e1.trans (min_le_left _ _)) hZ apart φ,
    full_collar_normal hc hc1 hZ far hR (hR0.trans h3) e0 (e1.trans (min_le_right _ _)) φ⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- **The glued height in the coordinates of a full cut**, in the upward normal of the sheet: the neck for `ρ ≤ 0`, the sheet for `ρ > 0`. -/
def fullHeight (hF : ∀ e, neckDNThreshold ≤ SF e) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (x : BrokenHeights hF hH T hR α δ) (p : EF × Bool) (g : Pl → Pl) (z : Pl) : ℝ :=
  if z.1 ≤ 0 then endSign p.2 * heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) 0 (g z)
  else centreHeight ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R ((SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1)) z

omit [Fintype I] in
/-- **The glued height of a surface with mean curvature zero is `C²` at every point of a full cut.** On the neck the equation is used only for `l < s ρ < S`. -/
theorem fullHeight_minimal {e₀ R₀ m c₁ : ℝ}
    (H : ∀ (T : ReferenceSheet) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.γ) (a S s R : ℝ), IsFullCut T hc hc1 N X Z j a S s R e₀ R₀ →
      ∀ φ : ℝ, RegularCut N X (cutChart R Z) (fullCutChange (fullPlane hc hc1 (T.tF j).val (T.θF j)) a s R Z φ) (fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} ∧
        DifferentiableAt ℝ (chartNormal (cutChart R Z)) (0, φ) ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) (0, φ) v‖ ≤ 112 / R * ‖fderiv ℝ (cutChart R Z) (0, φ) v‖)
    (hR₀ : R₀ ≤ 1 / 4) (small : CutSmall 112 m c₁) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (p : EF × Bool) (v0 : fullValueAt p y.2.2.1 = 0) (t0 : fullDerivativeAt p y.2.2.2 = 0)
    {Z : ℂ → ExteriorAmbient} (hZ : G.ZF (eF p).1 (eF p).2 = cutChart R Z) {c : ℝ} (c0' : 0 < c) (c1' : c < 1) (h3 : 3 ≤ ‖G.pF p.1‖)
    (hc : IsFullCut (T (eF p).1) c0' c1' (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Z (eF p).2 (G.aF p.1) (SF p.1) (endSign p.2) R e₀ R₀)
    {φ : ℝ} (low : ∀ v, m * R * ‖v‖ ≤ ‖fderiv ℝ (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (endSign p.2 * SF p.1, φ) v‖)
    (hη : ‖x.1.1 p.1‖ < η) (hle : ‖x.1.1 p.1‖ ≤ c₁ * R) {l : ℝ} (hl : l < SF p.1)
    (mN : ∀ q : Pl, l < endSign p.2 * q.1 → |q.1| < SF p.1 →
      mean (surfaceEntries (auxiliaryChartGraph β (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (chartNormal fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) 0)) q) = 0)
    (mS : ∀ q, filledDoublingA (T (eF p).1).d < q.1 → (T (eF p).1).outside R q →
      mean (surfaceEntries (auxiliaryChartGraph β (G.X (eF p).1) (chartNormal (G.X (eF p).1)) ((SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1))) q) = 0) :
    ContDiffAt ℝ 2 (fullHeight hF eF x p (fullCutChange (fullPlane c0' c1' ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2)) (G.aF p.1) (endSign p.2) R Z φ)) (0, φ) := by
  have reg (ψ : ℝ) := H _ _ c0' c1' _ _ Z _ _ _ _ R hc ψ
  have hS := neckDN_pos (hF p.1)
  have hs := hc.sign
  have ss : endSign p.2 * endSign p.2 = 1 := endSign_mul_self p.2
  have dY (ψ : ℝ) : DifferentiableAt ℝ (G.YF p.1) (endSign p.2 * SF p.1, ψ) := by
    have k := (reg ψ).1.neckSmooth.differentiableAt (by norm_num)
    have k2 : DifferentiableAt ℝ (fun q => (G.qF p.1).symm (G.pF p.1 + G.qF p.1 (G.YF p.1 q) - G.pF p.1)) (endSign p.2 * SF p.1, ψ) := (G.qF p.1).symm.differentiableAt.comp _ (k.sub_const _)
    simpa using k2
  obtain ⟨C, d1, d2⟩ := reg φ
  generalize fullCutChange (fullPlane c0' c1' ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2)) (G.aF p.1) (endSign p.2) R Z φ = g at C ⊢
  have hg : g (0, φ) = (endSign p.2 * SF p.1, φ) := C.coord.cut.self_of_nhds rfl
  have cg := C.coord.smooth.continuousAt
  rw [ContinuousAt, hg] at cg
  have gen : ∀ᶠ z in 𝓝 ((0, φ) : Pl), max l 0 < endSign p.2 * (g z).1 := by
    refine cg.eventually ((by fun_prop : ContinuousAt (fun w : Pl => endSign p.2 * w.1) _).eventually (lt_mem_nhds ?_))
    change max l 0 < endSign p.2 * (endSign p.2 * SF p.1)
    rw [← mul_assoc, ss, one_mul]; exact max_lt hl hS
  have R1 := hc.small
  refine glued_minimal_full small fl hβ hV hD hα (by linarith) im p v0 t0 φ hc.cut hc.collarSize (by linarith [hc.high, hc.collarOne]) h3 (Eventually.of_forall dY) (by rw [hZ]; exact C) (by rw [hZ]; exact ⟨d1, d2, low⟩) rfl rfl hη hle ?_ mS
  filter_upwards [gen, C.coord.inner] with z h1 h2 z0
  have a0 : 0 < endSign p.2 * (g z).1 := (le_max_right _ _).trans_lt h1
  refine mN _ ((le_max_left _ _).trans_lt h1) ?_
  have : |(g z).1| = endSign p.2 * (g z).1 := by rw [← abs_of_pos a0, abs_mul, hs, one_mul]
  rw [this]; exact h2 z0


end Steklov.Realization.Nonlinear
