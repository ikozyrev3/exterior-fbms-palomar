module

public import SteklovLean.Realization.Nonlinear.CutChange
public import SteklovLean.Realization.Nonlinear.CutChartRegular

@[expose] public section

/-! **The coordinate change at a half cut preserves the sides.** In the chart of the centre the collar chart `Z` is close to the identity with one derivative: for the catenoid this is `T(0) = 0`, `DT(0) = id` for the tube map `T`, and `Z` is close
to the catenoid by `HalfPiece`. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_348ad2ba_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The catenoid in the coordinate of the half centre. -/
def catChart (c θ : ℝ) (y : ℂ) : ExteriorAmbient := catPos c (markPoint c θ y)

theorem catChart_contDiff (c θ : ℝ) : ContDiff ℝ ∞ (catChart c θ) :=
  (catPos_contDiff c).comp ((contDiff_const.add (Complex.reCLM.contDiff.div_const c)).prodMk (contDiff_const.add (Complex.imCLM.contDiff.div_const c)))

/-- The bound for the conformal factor near the half centres. -/
def markBound : ℝ := 2 * Real.cosh (Real.artanh (3 / 4) + 2)
theorem markBound_pos : 0 < markBound := mul_pos two_pos (Real.cosh_pos _)

theorem radius_markBound {c t : ℝ} (c2 : 1 / 2 ≤ c) (c3 : c ≤ 3 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1) : annulusRadius c (Real.artanh c + t / c) / c ≤ markBound := by
  have c0 : 0 < c := by linarith
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  have a1 : Real.artanh c ≤ Real.artanh (3 / 4) := by
    rcases c3.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Real.strictMonoOn_artanh ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ h).le
  have b0 : 0 ≤ t / c := by positivity
  have b1 : t / c ≤ 2 := by rw [div_le_iff₀ c0]; linarith
  have h1 : Real.cosh (Real.artanh c + t / c) ≤ Real.cosh (Real.artanh (3 / 4) + 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have n := neckScale_le_one c0 (by linarith : c < 1)
  have h2 := Real.cosh_pos (Real.artanh c + t / c)
  rw [div_le_iff₀ c0, markBound, annulusRadius]
  nlinarith [Real.cosh_pos (Real.artanh (3 / 4) + 2)]

theorem catChart_fderiv_le {c θ : ℝ} (c2 : 1 / 2 ≤ c) (c3 : c ≤ 3 / 4) {y : ℂ} (y0 : 0 ≤ y.re) (y1 : y.re ≤ 1) : ‖fderiv ℝ (catChart c θ) y‖ ≤ markBound := by
  have c0 : 0 < c := by linarith
  have dm : HasFDerivAt (markPoint c θ) ((c⁻¹ • Complex.reCLM).prod (c⁻¹ • Complex.imCLM)) y := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := y)).const_smul c⁻¹ |>.const_add (Real.artanh c)
    have h2 := (Complex.imCLM.hasFDerivAt (x := y)).const_smul c⁻¹ |>.const_add θ
    refine (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    refine Prod.ext ?_ ?_ <;> simp [markPoint, div_eq_inv_mul]
  have d := (((catPos_contDiff c).differentiable (by simp) (markPoint c θ y)).hasFDerivAt.comp y dm).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ markBound_pos.le fun w => ?_
  have e : fderiv ℝ (catChart c θ) y w = fderiv ℝ (catPos c) (markPoint c θ y) (c⁻¹ * w.re, c⁻¹ * w.im) := congrArg (fun D : ℂ →L[ℝ] ExteriorAmbient => D w) d
  rw [e]
  have k := catPos_fderiv_norm c (markPoint c θ y) (c⁻¹ * w.re, c⁻¹ * w.im)
  have r0 := (annulusRadius_pos c0 (by linarith : c < 1) (Real.artanh c + y.re / c)).le
  have nw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have k2 : ‖fderiv ℝ (catPos c) (markPoint c θ y) (c⁻¹ * w.re, c⁻¹ * w.im)‖ = annulusRadius c (Real.artanh c + y.re / c) / c * ‖w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [k, mul_pow (annulusRadius c (Real.artanh c + y.re / c) / c), nw]
    change annulusRadius c (Real.artanh c + y.re / c) ^ 2 * ((c⁻¹ * w.re) ^ 2 + (c⁻¹ * w.im) ^ 2) = _
    field_simp
  rw [k2]
  exact mul_le_mul_of_nonneg_right (radius_markBound c2 c3 y0 y1) (norm_nonneg _)

/-- The collar chart is close to the catenoid with one derivative. -/
theorem halfPiece_close {ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece (1 / 20) ε c θ R Z) (c2 : 1 / 2 ≤ c) (c3 : c ≤ 3 / 4) (hR : 0 < R) (R1 : R ≤ 1 / 2) (hε : 0 ≤ ε) {y : ℂ} (y0 : 0 < y.re) (y1 : 3 / 4 * R < ‖y‖)
    (y2 : ‖y‖ < 7 / 4 * R) : ‖Z y - catChart c θ y‖ ≤ ε * markBound ∧ ‖fderiv ℝ Z y - fderiv ℝ (catChart c θ) y‖ ≤ ε * markBound := by
  let s := 1 / 20 * R
  have hs : 0 < s := by positivity
  have c0 : 0 < c := by linarith
  let r := min (1 / 2) (y.re / s)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have re (v : Pl) : (y + s • Jets.planeC v).re = y.re + s * v.1 := by simp [Jets.planeC_apply]
  have sz {v : Pl} (hv : v ∈ ball (0 : Pl) 1) : ‖s • Jets.planeC v‖ < 1 / 10 * R := by
    have hv' : ‖v‖ < 1 := by simpa using hv
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    have a3 : ‖Jets.planeC v‖ ≤ |v.1| + |v.2| := by simpa [Jets.planeC_apply] using Complex.norm_le_abs_re_add_abs_im (Jets.planeC v)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    change 1 / 20 * R * _ < _
    nlinarith
  have cc := (h.2 1 s y (ball 0 r) (by norm_num) le_rfl le_rfl (by change 1 / 20 * R ≤ _; linarith) y0.le isOpen_ball (convex_ball _ _) (ball_subset_ball (min_le_left _ _)) (fun v hv => by
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : ‖v‖ < y.re / s := (show ‖v‖ < r by simpa using hv).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hs] at a2
    rw [re]
    nlinarith [neg_abs_le v.1]) fun v hv => by
      have b := sz hv
      have c1 := norm_sub_le_norm_add y (s • Jets.planeC v)
      have c2 := norm_add_le y (s • Jets.planeC v)
      constructor <;> linarith).2.2.1
  have z0 := mem_ball_self (x := (0 : Pl)) hr
  have yn : y.re ≤ 1 := by linarith [Complex.re_le_norm y]
  have q0 := radius_markBound c2 c3 y0.le yn
  have q1 : ε * (annulusRadius c (Real.artanh c + y.re / c) * (s / c)) ≤ ε * markBound * s := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc _ = annulusRadius c (Real.artanh c + y.re / c) / c * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right q0 hs.le
  let F : ℂ → ExteriorAmbient := fun z => Z z - catChart c θ z
  have b0 : ‖Z (y + s • Jets.planeC (0 : Pl)) - catChart c θ (y + s • Jets.planeC (0 : Pl))‖ ≤ ε * (annulusRadius c (Real.artanh c + y.re / c) * (s / c)) := by have := cc.bound 0 (by norm_num) 0 z0; rwa [norm_iteratedFDeriv_zero] at this
  have b1 : ‖fderiv ℝ (fun v : Pl => F (y + s • Jets.planeC v)) 0‖ ≤ ε * (annulusRadius c (Real.artanh c + y.re / c) * (s / c)) := by have := cc.bound 1 (by norm_num) 0 z0; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  rw [map_zero, smul_zero, add_zero] at b0
  have p0 := mul_nonneg hε markBound_pos.le
  refine ⟨b0.trans (q1.trans (mul_le_of_le_one_right p0 (by change 1 / 20 * R ≤ 1; linarith))), ?_⟩
  have dZ := (halfPiece_interior h hR y0 y1 y2).differentiableAt (by norm_num)
  have dC := (catChart_contDiff c θ).differentiable (by simp) y
  have dF : HasFDerivAt F (fderiv ℝ Z y - fderiv ℝ (catChart c θ) y) y := dZ.hasFDerivAt.sub dC.hasFDerivAt
  have dl : HasFDerivAt (fun v : Pl => y + s • Jets.planeC v) (s • Jets.planeC) 0 := ((Jets.planeC.hasFDerivAt (x := (0 : Pl))).const_smul s).const_add y
  have dc := (HasFDerivAt.comp (0 : Pl) (g := F) (f := fun v : Pl => y + s • Jets.planeC v) (by rw [map_zero, smul_zero, add_zero]; exact dF) dl).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ p0 fun w => ?_
  have e : w = Jets.planeC (w.re, w.im) := by apply Complex.ext <;> simp [Jets.planeC_apply]
  have k : fderiv ℝ (fun v : Pl => F (y + s • Jets.planeC v)) 0 (w.re, w.im) = s • (fderiv ℝ Z y - fderiv ℝ (catChart c θ) y) w := by
    have := congrArg (fun D : Pl →L[ℝ] ExteriorAmbient => D (w.re, w.im)) dc
    refine this.trans ?_
    change (fderiv ℝ Z y - fderiv ℝ (catChart c θ) y) (s • Jets.planeC (w.re, w.im)) = _
    rw [map_smul, ← e]
  have k1 := (fderiv ℝ (fun v : Pl => F (y + s • Jets.planeC v)) 0).le_of_opNorm_le (b1.trans q1) (w.re, w.im)
  rw [k, norm_smul, Real.norm_of_nonneg hs.le] at k1
  have k2 : ‖((w.re, w.im) : Pl)‖ ≤ ‖w‖ := max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)
  have k3 : ε * markBound * s * ‖((w.re, w.im) : Pl)‖ ≤ s * (ε * markBound * ‖w‖) := by
    calc _ ≤ ε * markBound * s * ‖w‖ := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left (k1.trans k3) hs

theorem catChart_tube {c : ℝ} (c0 : 0 < c) (c1 : c < 1) (θ : Real.Angle) {y : ℂ} (y0 : 0 ≤ y.re) : planeProj ((halfFrame c θ).symm (catChart c θ.toReal y)) = (halfTube c θ.toReal (y, 0)).1 := by
  let x := markPoint c θ.toReal y
  have l1 := halfLength_one c0 c1 θ.toReal y0
  have hN : ‖annulusNormal x.1 x.2‖ = 1 := by
    have h := annulusNormal_unit x.1 x.2
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal x.1 x.2)]
  have e1 : endpoint (halfPhase c θ.toReal y, (0 : ℝ)) = annulusPosition c x.1 x.2 := by
    have h1 := endpoint_length (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2) (zero_lt_one.trans_le l1) 0
    rw [zero_div] at h1
    exact h1.trans (tube_endpoint_germ l1 hN).2.1.self_of_nhds
  change _ = (chartSplit (sphereChartInverse ((halfFrame c θ).symm (endpoint (halfPhase c θ.toReal y, (0 : ℝ)))))).1
  rw [e1]
  rfl

theorem catChart_centre {c : ℝ} (c0 : 0 < c) (c1 : c < 1) (θ : Real.Angle) : (halfFrame c θ).symm (catChart c θ.toReal 0) = sphereChartXAxis := by
  have e : catChart c θ.toReal 0 = annulusPosition c (Real.artanh c) θ.toReal := by simp [catChart, catPos, markPoint]
  rw [e]
  exact articleAnnulusHalfCenterFrame_symm_center c0 c1 θ.toReal 0

/-- **The collar chart in the plane of the centre is close to the identity with one derivative**, uniformly in the family. -/
theorem collar_plane_deriv : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ ∀ (ε c R : ℝ) (θ : Real.Angle) (Z : ℂ → ExteriorAmbient), 1 / 2 ≤ c → c ≤ 3 / 4 → 0 < R → R ≤ R₀ → 0 ≤ ε → ε ≤ ε₀ → HalfPiece (1 / 20) ε c θ.toReal R Z →
    ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R →
      DifferentiableAt ℝ (fun y => planeProj ((halfFrame c θ).symm (Z y))) y ∧ ‖fderiv ℝ (fun y => planeProj ((halfFrame c θ).symm (Z y))) y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
  obtain ⟨r, M, hr, hM, tb⟩ := tube_bounds_half markBox_compact markBox_range
  have ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := axis_double
  have sP : ContDiffAt ℝ ∞ planeProj sphereChartXAxis :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contDiffAt.comp _ (chartSplit.contDiff.contDiffAt.comp _ ((sphereChartInverse_contDiffAt_of_not_southPole _ ne).of_le le_top))
  let K := ‖fderiv ℝ planeProj sphereChartXAxis‖
  have K0 : 0 ≤ K := norm_nonneg _
  let B := markBound
  have B0 : 0 < B := markBound_pos
  let η := min 1 (1 / (32 * B))
  have η0 : 0 < η := lt_min one_pos (by positivity)
  have ηB : 4 * η * B ≤ 1 / 8 := by
    have : η ≤ 1 / (32 * B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have near : ∀ᶠ X in 𝓝 sphereChartXAxis, DifferentiableAt ℝ planeProj X ∧ ‖fderiv ℝ planeProj X - fderiv ℝ planeProj sphereChartXAxis‖ < η := by
    have c := ((sP.fderiv_right (m := 0) (by simp)).continuousAt).tendsto
    have ev := c.eventually (ball_mem_nhds _ η0)
    have d := (sP.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [ev, d] with X h1 h2
    exact ⟨h2.differentiableAt (by norm_num), by rwa [dist_eq_norm] at h1⟩
  obtain ⟨r₁, hr₁, sub⟩ := Metric.eventually_nhds_iff.mp near
  let ε₀ := min 1 (min (1 / (8 * (K + 1) * B)) (r₁ / (4 * B)))
  let R₀ := min (1 / 4) (min (r / 2) (min (r₁ / (8 * B)) (1 / (16 * (M 2 + 1)))))
  have M2 := hM 2
  refine ⟨ε₀, R₀, by positivity, by positivity, ?_⟩
  intro ε c R θ Z c2 c3 hR hR0 hε hε0 hZ y y0 y1 y2
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  have R1 : R ≤ 1 / 4 := hR0.trans (min_le_left _ _)
  have R2 : R ≤ r / 2 := hR0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have R3 : R * (8 * B) ≤ r₁ := (le_div_iff₀ (by positivity)).mp (hR0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have R4 : R * (16 * (M 2 + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hR0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have e1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have e2 : ε * (8 * (K + 1) * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hε0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e3 : ε * (4 * B) ≤ r₁ := (le_div_iff₀ (by positivity)).mp (hε0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hT := tb (c, θ.toReal) ⟨⟨c2, c3⟩, (Real.Angle.neg_pi_lt_toReal θ).le, Real.Angle.toReal_le_pi θ⟩
  have ny : ‖y‖ < 1 / 2 := by linarith
  let L := (halfFrame c θ).symm
  let Q := catChart c θ.toReal
  obtain ⟨cl0, cl1⟩ := halfPiece_close hZ c2 c3 hR (by linarith) hε y0 y1 y2
  have dZ := (halfPiece_interior hZ hR y0 y1 y2).differentiableAt (by norm_num)
  have dQ : DifferentiableAt ℝ Q y := (catChart_contDiff c θ.toReal).differentiable (by simp) y
  have nQ : ‖fderiv ℝ Q y‖ ≤ B := catChart_fderiv_le c2 c3 y0.le (by linarith [Complex.re_le_norm y])
  -- both points are near the axis
  have q0 : ‖Q y - Q 0‖ ≤ B * ‖y‖ := by
    have cv : Convex ℝ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1} := (convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_le 1)
    have := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Q) (C := B) (fun z _ => ((catChart_contDiff c θ.toReal).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => catChart_fderiv_le c2 c3 hz.1 hz.2) (x := 0) (y := y) ⟨by simp, by simp⟩ ⟨y0.le, by linarith [Complex.re_le_norm y]⟩
    simpa using this
  have q1 : B * ‖y‖ < r₁ / 4 := by nlinarith
  have ax : L (Q 0) = sphereChartXAxis := catChart_centre c0 c1 θ
  have pQ : dist (L (Q y)) sphereChartXAxis < r₁ := by
    rw [← ax, L.dist_map, dist_eq_norm]
    linarith
  have pZ : dist (L (Z y)) sphereChartXAxis < r₁ := by
    rw [← ax, L.dist_map, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (Z y) (Q y) (Q 0)
    have k : ε * markBound ≤ r₁ / 4 := by change ε * B ≤ _; linarith
    linarith
  obtain ⟨d1, n1⟩ := sub pZ
  obtain ⟨d2, n2⟩ := sub pQ
  let E1 := fderiv ℝ planeProj (L (Z y))
  let E2 := fderiv ℝ planeProj (L (Q y))
  let l : ExteriorAmbient →L[ℝ] ExteriorAmbient := L.toContinuousLinearEquiv
  have hW : HasFDerivAt (fun y => planeProj (L (Z y))) (E1.comp (l.comp (fderiv ℝ Z y))) y :=
    HasFDerivAt.comp (g := planeProj) (f := fun y => L (Z y)) y d1.hasFDerivAt (HasFDerivAt.comp (g := l) (f := Z) y l.hasFDerivAt dZ.hasFDerivAt)
  have hC : HasFDerivAt (fun y => planeProj (L (Q y))) (E2.comp (l.comp (fderiv ℝ Q y))) y :=
    HasFDerivAt.comp (g := planeProj) (f := fun y => L (Q y)) y d2.hasFDerivAt (HasFDerivAt.comp (g := l) (f := Q) y l.hasFDerivAt dQ.hasFDerivAt)
  -- the catenoid
  have ty : ((y, 0) : ℂ × ℝ) ∈ tube true r := ⟨⟨y0.le, mem_univ _⟩, by rw [mem_ball_zero_iff, Prod.norm_def]; simp; linarith⟩
  have tn : tube true r ∈ 𝓝 ((y, 0) : ℂ × ℝ) := by
    have o : IsOpen {p : ℂ × ℝ | 0 < p.1.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
    filter_upwards [o.mem_nhds y0, isOpen_ball.mem_nhds ty.2] with p h1 h2 using ⟨⟨le_of_lt h1, mem_univ _⟩, h2⟩
  let A := fderivWithin ℝ (halfTube c θ.toReal) (tube true r) (y, 0)
  have hA : HasFDerivAt (halfTube c θ.toReal) A (y, 0) := ((hT.smooth.differentiableOn (by simp) _ ty).hasFDerivWithinAt).hasFDerivAt tn
  let ι : ℂ →L[ℝ] ℂ × ℝ := ContinuousLinearMap.inl ℝ ℂ ℝ
  have hC' : HasFDerivAt (fun y => planeProj (L (Q y))) ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (A.comp ι)) y := by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp y (HasFDerivAt.comp (g := halfTube c θ.toReal) y (f := ι) (show HasFDerivAt _ A (ι y) from hA) ι.hasFDerivAt)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds y0] with z hz using catChart_tube c0 c1 θ (le_of_lt hz)
  have t1 : ‖E2.comp (l.comp (fderiv ℝ Q y)) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 8 := by
    rw [hC.unique hC']
    have k := tube_deriv hT hr ty
    have k1 : ‖((y, 0) : ℂ × ℝ)‖ = ‖y‖ := by simp [Prod.norm_def]
    rw [k1] at k
    have k2 : M 2 * ‖y‖ ≤ 1 / 8 := by nlinarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    have k3 := (A - ContinuousLinearMap.id ℝ (ℂ × ℝ)).le_of_opNorm_le (k.trans k2) (ι w)
    have k4 : ‖ι w‖ = ‖w‖ := by simp [ι, Prod.norm_def]
    rw [k4] at k3
    exact (norm_fst_le ((A - ContinuousLinearMap.id ℝ (ℂ × ℝ)) (ι w))).trans k3
  refine ⟨hW.differentiableAt, ?_⟩
  rw [hW.fderiv]
  have nl (D : ℂ →L[ℝ] ExteriorAmbient) : ‖l.comp D‖ ≤ ‖D‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => by
    change ‖L (D w)‖ ≤ _
    rw [L.norm_map]
    exact D.le_opNorm w
  have s1 : ‖E1 - E2‖ ≤ 2 * η := by
    have := norm_sub_le (E1 - fderiv ℝ planeProj sphereChartXAxis) (E2 - fderiv ℝ planeProj sphereChartXAxis)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have s2 : ‖E2‖ ≤ K + 1 := by
    have := norm_le_norm_add_norm_sub' E2 (fderiv ℝ planeProj sphereChartXAxis)
    have : η ≤ 1 := min_le_left _ _
    linarith
  have s3 : ‖fderiv ℝ Z y‖ ≤ 2 * B := by
    have := norm_le_norm_add_norm_sub' (fderiv ℝ Z y) (fderiv ℝ Q y)
    have : ε * markBound ≤ B := mul_le_of_le_one_left B0.le e1
    linarith
  have split : E1.comp (l.comp (fderiv ℝ Z y)) - ContinuousLinearMap.id ℝ ℂ =
      (E1 - E2).comp (l.comp (fderiv ℝ Z y)) + E2.comp (l.comp (fderiv ℝ Z y - fderiv ℝ Q y)) + (E2.comp (l.comp (fderiv ℝ Q y)) - ContinuousLinearMap.id ℝ ℂ) := by
    ext w; simp
  have u1 : ‖(E1 - E2).comp (l.comp (fderiv ℝ Z y))‖ ≤ 1 / 8 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul s1 ((nl _).trans s3) (norm_nonneg _) (by positivity)).trans ?_)
    linarith
  have u2 : ‖E2.comp (l.comp (fderiv ℝ Z y - fderiv ℝ Q y))‖ ≤ 1 / 8 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul s2 ((nl _).trans cl1) (norm_nonneg _) (by positivity)).trans ?_)
    change (K + 1) * (ε * B) ≤ _
    linarith
  rw [split]
  linarith [norm_add₃_le (a := (E1 - E2).comp (l.comp (fderiv ℝ Z y))) (b := E2.comp (l.comp (fderiv ℝ Z y - fderiv ℝ Q y))) (c := E2.comp (l.comp (fderiv ℝ Q y)) - ContinuousLinearMap.id ℝ ℂ)]


end Steklov.Realization.Nonlinear
