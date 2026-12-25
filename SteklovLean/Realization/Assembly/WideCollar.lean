module

public import SteklovLean.Realization.Nonlinear.CollarNormal
public import SteklovLean.Realization.Nonlinear.CutRegular

@[expose] public section

/-! **Half cuts for `c ≤ 4/5`, the collar charts.** The modules `CutOrientation`, `CutCollar`, `CollarNormal` and `CutRegular` prove the regularity of the charts at a half cut for sheets with `1/2 ≤ c ≤ 3/4`, the range of the doublings. The sheets of the stackings have `c = 4/5`.
The namespace `Wide` states the same theorems for `1/2 ≤ c ≤ 4/5`; the proofs are the same, only the compact set of parameters is larger,
and the frame `L` of the neck may be any isometry close to `halfFrame` (the stackings use `stackFrame`). -/
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear.Wide
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_6a2a980a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The bound for the conformal factor near the half centres. -/
def markBound : ℝ := 2 * Real.cosh (Real.artanh (4 / 5) + 2)
theorem markBound_pos : 0 < markBound := mul_pos two_pos (Real.cosh_pos _)

theorem radius_markBound {c t : ℝ} (c2 : 1 / 2 ≤ c) (c3 : c ≤ 4 / 5) (t0 : 0 ≤ t) (t1 : t ≤ 1) : annulusRadius c (Real.artanh c + t / c) / c ≤ markBound := by
  have c0 : 0 < c := by linarith
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  have a1 : Real.artanh c ≤ Real.artanh (4 / 5) := by
    rcases c3.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Real.strictMonoOn_artanh ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ h).le
  have b0 : 0 ≤ t / c := by positivity
  have b1 : t / c ≤ 2 := by rw [div_le_iff₀ c0]; linarith
  have h1 : Real.cosh (Real.artanh c + t / c) ≤ Real.cosh (Real.artanh (4 / 5) + 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have n := neckScale_le_one c0 (by linarith : c < 1)
  have h2 := Real.cosh_pos (Real.artanh c + t / c)
  rw [div_le_iff₀ c0, markBound, annulusRadius]
  nlinarith [Real.cosh_pos (Real.artanh (4 / 5) + 2)]

theorem catChart_fderiv_le {c θ : ℝ} (c2 : 1 / 2 ≤ c) (c3 : c ≤ 4 / 5) {y : ℂ} (y0 : 0 ≤ y.re) (y1 : y.re ≤ 1) : ‖fderiv ℝ (catChart c θ) y‖ ≤ markBound := by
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
theorem halfPiece_close {ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece (1 / 20) ε c θ R Z) (c2 : 1 / 2 ≤ c) (c3 : c ≤ 4 / 5) (hR : 0 < R) (R1 : R ≤ 1 / 2) (hε : 0 ≤ ε) {y : ℂ} (y0 : 0 < y.re) (y1 : 3 / 4 * R < ‖y‖)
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

def markBox : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) (4 / 5) ×ˢ Icc (-Real.pi) Real.pi
theorem markBox_compact : IsCompact markBox := isCompact_Icc.prod isCompact_Icc
theorem markBox_range : ∀ p ∈ markBox, 0 < p.1 ∧ p.1 < 1 := fun _ hp => ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩

/-- **The collar chart in the plane of the centre is close to the identity with one derivative**, uniformly in the family, in every frame `L` close to `halfFrame`. -/
theorem collar_plane_deriv : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ ∀ (ε e c R : ℝ) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Z : ℂ → ExteriorAmbient), 1 / 2 ≤ c → c ≤ 4 / 5 → 0 < R → R ≤ R₀ → 0 ≤ ε → ε ≤ ε₀ → e ≤ ε₀ → (∀ X, ‖L.symm X - (halfFrame c θ).symm X‖ ≤ e * ‖X‖) → HalfPiece (1 / 20) ε c θ.toReal R Z →
    ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R →
      DifferentiableAt ℝ (fun y => planeProj (L.symm (Z y))) y ∧ ‖fderiv ℝ (fun y => planeProj (L.symm (Z y))) y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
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
  let ε₀ := min 1 (min (1 / (16 * (K + 1) * B)) (min (r₁ / (4 * B)) (r₁ / (4 * (r₁ + 1)))))
  let R₀ := min (1 / 4) (min (r / 2) (min (r₁ / (8 * B)) (1 / (16 * (M 2 + 1)))))
  have M2 := hM 2
  refine ⟨ε₀, R₀, by positivity, by positivity, ?_⟩
  intro ε e c R θ L' Z c2 c3 hR hR0 hε hε0 he0 hL hZ y y0 y1 y2
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  have R1 : R ≤ 1 / 4 := hR0.trans (min_le_left _ _)
  have R2 : R ≤ r / 2 := hR0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have R3 : R * (8 * B) ≤ r₁ := (le_div_iff₀ (by positivity)).mp (hR0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have R4 : R * (16 * (M 2 + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hR0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have e1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have e2 : ε * (16 * (K + 1) * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hε0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e3 : ε * (4 * B) ≤ r₁ := (le_div_iff₀ (by positivity)).mp (hε0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have e4 : e * (16 * (K + 1) * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp (he0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e5 : e * (4 * (r₁ + 1)) ≤ r₁ := (le_div_iff₀ (by positivity)).mp (he0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have e6 : 0 ≤ e := by
    have k := (norm_nonneg _).trans (hL sphereChartXAxis)
    rcases lt_or_ge e 0 with h | h
    · have : ‖sphereChartXAxis‖ = 0 := le_antisymm (nonpos_of_mul_nonneg_right k h) (norm_nonneg _)
      exact absurd (by rw [norm_eq_zero.mp this, add_zero]) ne
    · exact h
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
  have pZ' : dist (L (Z y)) sphereChartXAxis < r₁ / 2 := by
    rw [← ax, L.dist_map, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (Z y) (Q y) (Q 0)
    have k : ε * markBound ≤ r₁ / 4 := by change ε * B ≤ _; linarith
    linarith
  have nx : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
  have pW : dist (L'.symm (Z y)) sphereChartXAxis < r₁ := by
    have a := hL (Z y)
    have b : ‖Z y‖ ≤ r₁ / 2 + 1 := by
      rw [← L.norm_map]
      have := norm_le_norm_add_norm_sub' (L (Z y)) sphereChartXAxis
      rw [← dist_eq_norm, nx] at this
      linarith
    have k := dist_triangle (L'.symm (Z y)) (L (Z y)) sphereChartXAxis
    rw [dist_eq_norm (L'.symm (Z y)) (L (Z y))] at k
    have c := a.trans (mul_le_mul_of_nonneg_left (show ‖Z y‖ ≤ r₁ + 1 by linarith) e6)
    linarith
  obtain ⟨d1, n1⟩ := sub pW
  obtain ⟨d2, n2⟩ := sub pQ
  let E1 := fderiv ℝ planeProj (L'.symm (Z y))
  let E2 := fderiv ℝ planeProj (L (Q y))
  let l : ExteriorAmbient →L[ℝ] ExteriorAmbient := L.toContinuousLinearEquiv
  let l' : ExteriorAmbient →L[ℝ] ExteriorAmbient := L'.symm.toContinuousLinearEquiv
  have hW : HasFDerivAt (fun y => planeProj (L'.symm (Z y))) (E1.comp (l'.comp (fderiv ℝ Z y))) y :=
    HasFDerivAt.comp (g := planeProj) (f := fun y => L'.symm (Z y)) y d1.hasFDerivAt (HasFDerivAt.comp (g := l') (f := Z) y l'.hasFDerivAt dZ.hasFDerivAt)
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
  have nl' (D : ℂ →L[ℝ] ExteriorAmbient) : ‖l'.comp D‖ ≤ ‖D‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => by
    change ‖L'.symm (D w)‖ ≤ _
    rw [L'.symm.norm_map]
    exact D.le_opNorm w
  have nd (D : ℂ →L[ℝ] ExteriorAmbient) : ‖(l' - l).comp D‖ ≤ e * ‖D‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
    rw [mul_assoc]
    exact (hL (D w)).trans (mul_le_mul_of_nonneg_left (D.le_opNorm w) e6)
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
  have split : E1.comp (l'.comp (fderiv ℝ Z y)) - ContinuousLinearMap.id ℝ ℂ =
      (E1 - E2).comp (l'.comp (fderiv ℝ Z y)) + E2.comp ((l' - l).comp (fderiv ℝ Z y)) + E2.comp (l.comp (fderiv ℝ Z y - fderiv ℝ Q y)) + (E2.comp (l.comp (fderiv ℝ Q y)) - ContinuousLinearMap.id ℝ ℂ) := by
    ext w; simp
  have u1 : ‖(E1 - E2).comp (l'.comp (fderiv ℝ Z y))‖ ≤ 1 / 8 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul s1 ((nl' _).trans s3) (norm_nonneg _) (by positivity)).trans ?_)
    linarith
  have u3 : ‖E2.comp ((l' - l).comp (fderiv ℝ Z y))‖ ≤ 1 / 8 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul s2 ((nd _).trans (mul_le_mul_of_nonneg_left s3 e6)) (norm_nonneg _) (by positivity)).trans ?_)
    linarith
  have u2 : ‖E2.comp (l.comp (fderiv ℝ Z y - fderiv ℝ Q y))‖ ≤ 1 / 8 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul s2 ((nl _).trans cl1) (norm_nonneg _) (by positivity)).trans ?_)
    change (K + 1) * (ε * B) ≤ _
    linarith [mul_nonneg hε (mul_nonneg (add_nonneg K0 one_pos.le) B0.le)]
  rw [split]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add₃_le (a := (E1 - E2).comp (l'.comp (fderiv ℝ Z y))) (b := E2.comp ((l' - l).comp (fderiv ℝ Z y))) (c := E2.comp (l.comp (fderiv ℝ Z y - fderiv ℝ Q y)))]

/-- The same with the closeness of the collar chart as a hypothesis. -/
theorem halfCut_coordinates_of {c : ℝ} {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {N : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a S s ρ₀ ε ε' R : ℝ} {f : Pl → ℝ} {Ψ : ℂ → ℂ} (hRd : R = 5 / 2 * ρ₀)
    (h : HalfCutGraph N Z a S s ρ₀ ε (fun x => L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ) (ha : 0 < a) (hS : 0 < S) (hs : |s| = 1) (hρ : 0 < ρ₀) (hcut : a * Real.cosh S = R) (R1 : R ≤ 1 / 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hZ : HalfPiece (1 / 20) ε' c θ.toReal R Z) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    (cl : DifferentiableAt ℝ (fun y => planeProj (L.symm (Z y))) (polarPoint R (0, φ)) ∧ ‖fderiv ℝ (fun y => planeProj (L.symm (Z y))) (polarPoint R (0, φ)) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    CutCoordinates (cutChange (L) a s R Z) s S (0, φ) ∧ ∀ᶠ x in 𝓝 ((0, φ) : Pl), N (cutChange (L) a s R Z x) = cutChart R Z x := by
  have hR : 0 < R := by rw [hRd]; positivity
  have aR : a < R := by
    have := Real.one_lt_cosh.mpr hS.ne'
    rw [← hcut]
    nlinarith
  have sm {ψ : ℝ} (hψ : |ψ| < Real.pi / 2) : ContDiffWithinAt ℝ ((3 : ℕ∞) : WithTop ℕ∞) (cutChart (5 / 2 * ρ₀) Z) {x | |x.2| ≤ Real.pi / 2} (0, ψ) := by
    rw [← hRd]; exact (cutChart_interior hZ hR hψ).contDiffWithinAt
  have ch {ψ : ℝ} (hψ : |ψ| < Real.pi / 2) := h.change L ha hS hs hρ (hcut.trans hRd) (by rw [← hRd]; linarith) hε hψ.le (sm hψ)
  rw [← hRd] at ch
  have near : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| < Real.pi / 2 := (isOpen_lt (by fun_prop : Continuous fun x : Pl => |x.2|) continuous_const).mem_nhds hφ
  have nb : {x : Pl | |x.2| ≤ Real.pi / 2} ∈ 𝓝 ((0, φ) : Pl) := near.mono fun x hx => le_of_lt hx
  obtain ⟨p0, -, sg, ev⟩ := ch hφ
  have cut : ∀ᶠ x in 𝓝 ((0, φ) : Pl), x.1 = 0 → cutChange L a s R Z x = (s * S, x.2) := by
    filter_upwards [near] with x hx x0
    have e : x = (0, x.2) := Prod.ext x0 rfl
    rw [e]
    exact (ch hx).2.1
  rw [nhdsWithin_eq_nhds.mpr nb] at ev
  have fix : (fun y => planeProj (L.symm (Z y))) (polarPoint R (0, φ)) = polarPoint R (0, φ) := p0
  have k := ringInverse_across (W := fun y => planeProj (L.symm (Z y))) (p := (0, φ)) ha aR hs rfl hφ cl.1 fix cl.2
  have k' : 0 < s * (fderiv ℝ (cutChange L a s R Z) (0, φ) (1, 0)).1 := k
  exact ⟨cutCoordinates_of rfl hs (sg.contDiffAt nb) cut k', ev.mono fun x hx => hx.2⟩

/-- **The coordinate change at an interior point of a half cut of a doubling.** The constants `ε₀`, `R₀` do not depend on the surface. -/
theorem halfCut_coordinates : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ ∀ (c : ℝ) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (N : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (a S s ρ₀ ε ε' e R : ℝ) (f : Pl → ℝ) (Ψ : ℂ → ℂ), 1 / 2 ≤ c → c ≤ 4 / 5 → R = 5 / 2 * ρ₀ →
    HalfCutGraph N Z a S s ρ₀ ε (fun x => L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ → 0 < a → 0 < S → |s| = 1 → 0 < ρ₀ → a * Real.cosh S = R → R ≤ R₀ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ ε' → ε' ≤ ε₀ → e ≤ ε₀ → (∀ X, ‖L.symm X - (halfFrame c θ).symm X‖ ≤ e * ‖X‖) → HalfPiece (1 / 20) ε' c θ.toReal R Z → ∀ φ : ℝ, |φ| < Real.pi / 2 →
      CutCoordinates (cutChange L a s R Z) s S (0, φ) ∧ ∀ᶠ x in 𝓝 ((0, φ) : Pl), N (cutChange L a s R Z x) = cutChart R Z x := by
  obtain ⟨ε₀, R₁, h1, h2, H⟩ := collar_plane_deriv
  refine ⟨ε₀, min R₁ (1 / 4), h1, lt_min h2 (by norm_num), ?_⟩
  intro c θ L N Z a S s ρ₀ ε ε' e R f Ψ c2 c3 hRd h ha hS hs hρ hcut hR0 hε hε1 hε' hε0 he hL hZ φ hφ
  have hR : 0 < R := by rw [hRd]; positivity
  have n0 : ‖polarPoint R (0, φ)‖ = R := by rw [norm_polarPoint hR]; simp
  have r0 : 0 < (polarPoint R (0, φ)).re := by
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hφ).1, (abs_lt.mp hφ).2⟩))
  exact halfCut_coordinates_of hRd h ha hS hs hρ hcut (hR0.trans (min_le_right _ _)) hε hε1 hZ hφ (H ε' e c R θ L Z c2 c3 hR (hR0.trans (min_le_left _ _)) hε' hε0 he hL hZ _ r0 (by rw [n0]; linarith) (by rw [n0]; linarith))

/-- The jet of the collar chart in real coordinates: it is close to the catenoid with two derivatives. -/
theorem halfPiece_jet {ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece (1 / 20) ε c θ R Z) (c2 : 1 / 2 ≤ c) (c3 : c ≤ 4 / 5) (hR : 0 < R) (R1 : R ≤ 1 / 2) (hε : 0 ≤ ε) {q : Pl} (y0 : 0 < (Jets.planeC q).re) (y1 : 3 / 4 * R < ‖Jets.planeC q‖)
    (y2 : ‖Jets.planeC q‖ < 7 / 4 * R) : (∀ v, (1 - ε * markBound) * ‖v‖ ≤ ‖fderiv ℝ (fun q => Z (Jets.planeC q)) q v‖) ∧
      ∀ v w, ‖fderiv ℝ (fderiv ℝ fun q => Z (Jets.planeC q)) q v w‖ ≤ (32 * markBound + 20 * (ε * markBound) / R) * (‖v‖ * ‖w‖) := by
  let s := 1 / 20 * R
  have hs : 0 < s := by positivity
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  set y := Jets.planeC q with hy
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
  -- the catenoid in real coordinates
  let Q : Pl → ExteriorAmbient := fun q => catPos c ((Real.artanh c, θ) + c⁻¹ • q)
  have eQ (q : Pl) : catChart c θ (Jets.planeC q) = Q q := by
    change catPos c _ = catPos c _
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [markPoint, Jets.planeC_apply, div_eq_inv_mul]
  let F : Pl → ExteriorAmbient := fun q => Z (Jets.planeC q) - Q q
  have eF : (fun v => Z (y + s • Jets.planeC v) - (normalPhase c (markPoint c θ (y + s • Jets.planeC v))).1) = fun v => F (q + s • v) := funext fun v => by
    have a : y + s • Jets.planeC v = Jets.planeC (q + s • v) := by rw [map_add, map_smul]
    rw [a]
    change _ - catChart c θ (Jets.planeC (q + s • v)) = _
    rw [eQ]
  have b1 := cc.bound 1 (by norm_num) 0 z0
  have b2 := cc.bound 2 (by norm_num) 0 z0
  rw [eF] at b1 b2
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at b1
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at b2
  have sZ : ContDiffAt ℝ 2 (fun q => Z (Jets.planeC q)) q := ContDiffAt.comp q (g := Z) ((halfPiece_interior h hR y0 y1 y2).of_le (by norm_num)) Jets.planeC.contDiff.contDiffAt
  have sQ : ContDiffAt ℝ 2 Q q := ((catPos_contDiff c).of_le (by simp)).contDiffAt.comp q (contDiffAt_const.add (contDiffAt_id.const_smul _))
  have sF : ContDiffAt ℝ 2 F (q + s • (0 : Pl)) := by rw [smul_zero, add_zero]; exact sZ.sub sQ
  have p0 := mul_nonneg hε markBound_pos.le
  have d1 (v : Pl) : ‖fderiv ℝ F q v‖ ≤ ε * markBound * ‖v‖ := by
    have k := (fderiv ℝ (fun v => F (q + s • v)) 0).le_of_opNorm_le (b1.trans q1) v
    rw [fderiv_affine s q (sF.differentiableAt (by norm_num)), norm_smul, Real.norm_of_nonneg hs.le, smul_zero, add_zero] at k
    exact le_of_mul_le_mul_left (k.trans_eq (by ring)) hs
  have d2 (v w : Pl) : ‖fderiv ℝ (fderiv ℝ F) q v w‖ ≤ 20 * (ε * markBound) / R * (‖v‖ * ‖w‖) := by
    have k0 := (fderiv ℝ (fderiv ℝ fun v => F (q + s • v)) 0).le_of_opNorm_le (b2.trans q1) v
    have k := (fderiv ℝ (fderiv ℝ fun v => F (q + s • v)) 0 v).le_of_opNorm_le k0 w
    rw [fderiv2_affine s q sF, norm_smul, Real.norm_of_nonneg (by positivity), smul_zero, add_zero] at k
    refine le_of_mul_le_mul_left (k.trans_eq ?_) (mul_pos hs hs)
    simp only [s]; field_simp
  have rad : c ≤ annulusRadius c (Real.artanh c + c⁻¹ * q.1) := by
    have b := annulusRadius_boundary c0 c1
    refine b.symm.trans_le (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (neckScale_pos c0 c1).le)
    have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
    have q0 : 0 < q.1 := y0
    have : 0 ≤ c⁻¹ * q.1 := by positivity
    rw [abs_of_nonneg a0, abs_of_nonneg (by linarith)]; linarith
  have rad2 : annulusRadius c (Real.artanh c + c⁻¹ * q.1) ≤ c * markBound := by
    have e : y.re = q.1 := rfl
    rw [e, div_le_iff₀ c0, div_eq_inv_mul] at q0
    linarith
  have t1 (v : Pl) : ‖v‖ ≤ ‖fderiv ℝ Q q v‖ := by
    have e : fderiv ℝ Q q v = c⁻¹ • fderiv ℝ (catPos c) ((Real.artanh c, θ) + c⁻¹ • q) v := fderiv_affine c⁻¹ _ ((catPos_contDiff c).differentiable (by simp) _) v
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have k := catPos_lower c0 c1 ((Real.artanh c, θ) + c⁻¹ • q) v
    calc ‖v‖ = c⁻¹ * (c * ‖v‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right rad (norm_nonneg v)).trans k) (by positivity)
  have t2 (v w : Pl) : ‖fderiv ℝ (fderiv ℝ Q) q v w‖ ≤ 32 * markBound * (‖v‖ * ‖w‖) := by
    have e : fderiv ℝ (fderiv ℝ Q) q v w = (c⁻¹ * c⁻¹) • fderiv ℝ (fderiv ℝ (catPos c)) ((Real.artanh c, θ) + c⁻¹ • q) v w := fderiv2_affine c⁻¹ _ ((catPos_contDiff c).of_le (by simp)).contDiffAt v w
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have k := (catPos_second c0 c1 ((Real.artanh c, θ) + c⁻¹ • q) v w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rad2 (by norm_num)) (by positivity))
    have ci : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ c0 (by norm_num)]; linarith
    have m0 := markBound_pos
    calc _ ≤ (c⁻¹ * c⁻¹) * (8 * (c * markBound) * (‖v‖ * ‖w‖)) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = c⁻¹ * (8 * markBound * (‖v‖ * ‖w‖)) := by field_simp
      _ ≤ 4 * (8 * markBound * (‖v‖ * ‖w‖)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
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

/-- **The normal of a collar chart turns by `O(1/R)`**, in the coordinates of the cut. -/
theorem collar_normal : ∃ ε₀ K₀ : ℝ, 0 < ε₀ ∧ 0 ≤ K₀ ∧ ∀ (ε c θ R : ℝ) (Z : ℂ → ExteriorAmbient), 1 / 2 ≤ c → c ≤ 4 / 5 → 0 < R → R ≤ 1 / 2 → 0 ≤ ε → ε ≤ ε₀ → HalfPiece (1 / 20) ε c θ R Z →
    ∀ φ : ℝ, |φ| < Real.pi / 2 → DifferentiableAt ℝ (chartNormal (cutChart R Z)) (0, φ) ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) (0, φ) v‖ ≤ K₀ / R * ‖fderiv ℝ (cutChart R Z) (0, φ) v‖ := by
  have mB := markBound_pos
  refine ⟨1 / (2 * markBound), 4 * (32 * markBound + 10), by positivity, by positivity, ?_⟩
  intro ε c θ R Z c2 c3 hR R1 hε hε0 hZ φ hφ
  have e1 : ε * markBound ≤ 1 / 2 := by rw [le_div_iff₀ (by positivity)] at hε0; linarith
  let Y : Pl → ExteriorAmbient := fun q => Z (Jets.planeC q)
  let ψ : Pl → Pl := fun x => ((polarPoint R x).re, (polarPoint R x).im)
  have eY : (fun x => Y (ψ x)) = cutChart R Z := rfl
  have pp : Jets.planeC (ψ (0, φ)) = polarPoint R (0, φ) := rfl
  have np : ‖polarPoint R (0, φ)‖ = R := by rw [norm_polarPoint hR]; simp
  have y0 : 0 < (Jets.planeC (ψ (0, φ))).re := by
    rw [pp, polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)))
  have y1 : 3 / 4 * R < ‖Jets.planeC (ψ (0, φ))‖ := by rw [pp, np]; linarith
  have y2 : ‖Jets.planeC (ψ (0, φ))‖ < 7 / 4 * R := by rw [pp, np]; linarith
  obtain ⟨j1, j2⟩ := halfPiece_jet hZ c2 c3 hR R1 hε y0 y1 y2
  have sY : ContDiffAt ℝ 3 Y (ψ (0, φ)) := ContDiffAt.comp (ψ (0, φ)) (g := Z) (halfPiece_interior hZ hR y0 y1 y2) Jets.planeC.contDiff.contDiffAt
  have low (v : Pl) : 1 / 2 * ‖v‖ ≤ ‖fderiv ℝ Y (ψ (0, φ)) v‖ := (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)).trans (j1 v)
  have up (v w : Pl) : ‖fderiv ℝ (fderiv ℝ Y) (ψ (0, φ)) v w‖ ≤ (32 * markBound + 10) / R * (‖v‖ * ‖w‖) := by
    refine (j2 v w).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [le_div_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
    nlinarith
  have inj : Injective (fderiv ℝ Y (ψ (0, φ))) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have := low v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (by linarith)
  have dn := (chartNormal_contDiffAt sY inj).differentiableAt (by norm_num)
  have near : ∀ᶠ z in 𝓝 (ψ (0, φ)), Injective (fderiv ℝ Y z) := by
    have cr : ContinuousAt (fun y => crossOf (fderiv ℝ Y y)) (ψ (0, φ)) := crossOf_contDiff.continuous.continuousAt.comp (sY.fderiv_right (m := 2) (by norm_num)).continuousAt
    exact (cr.eventually_ne (crossOf_ne_zero inj)).mono fun y hy => injective_of_cross hy
  have key := normal_derivative_le (n := chartNormal Y) (by norm_num : (0 : ℝ) < 1 / 2) (sY.of_le (by norm_num)) low up dn.hasFDerivAt (near.mono fun z hz => unitCross_norm hz)
    (Eventually.of_forall fun z v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v)
  -- the coordinates of the cut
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
  have cψ : ContinuousAt ψ (0, φ) := (sψ _).continuousAt
  have eN : chartNormal (cutChart R Z) =ᶠ[𝓝 (0, φ)] fun x => chartNormal Y (ψ x) := by
    filter_upwards [cψ.eventually (sY.eventually (by simp))] with x hx
    rw [← eY]
    exact chartNormal_comp (hx.differentiableAt (by norm_num)) ((sψ x).differentiableAt (by norm_num)) (Jψ x)
  have dψ := (sψ (0, φ)).differentiableAt (by norm_num)
  have h1 := (dn.hasFDerivAt.comp (0, φ) dψ.hasFDerivAt).congr_of_eventuallyEq eN
  refine ⟨h1.differentiableAt, fun v => ?_⟩
  have h2 : fderiv ℝ (cutChart R Z) (0, φ) = (fderiv ℝ Y (ψ (0, φ))).comp (fderiv ℝ ψ (0, φ)) := ((sY.differentiableAt (by norm_num)).hasFDerivAt.comp (0, φ) dψ.hasFDerivAt).fderiv
  rw [h1.fderiv, h2]
  refine (key (fderiv ℝ ψ (0, φ) v)).trans_eq ?_
  change _ = 4 * (32 * markBound + 10) / R * ‖fderiv ℝ Y (ψ (0, φ)) (fderiv ℝ ψ (0, φ) v)‖
  congr 1
  field_simp; norm_num

/-- **The charts of a doubling at a half cut are regular.** `ε₀`, `R₀` do not depend on the surface; `j` is the half centre on the sheet `T`, whose glued chart has the collar charts `Zs`. -/
theorem regularCut_doubling : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ ∀ (T : ReferenceSheet) (N : Pl → ExteriorAmbient) (O : Pl → ExteriorAmbient) (Zs : Fin T.γ ⊕ Fin T.β → ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (a S s ρ₀ ε ε' e R : ℝ)
    (f : Pl → ℝ) (Ψ : ℂ → ℂ), T.θH j = θ.toReal → 1 / 2 ≤ filledDoublingC T.d → filledDoublingC T.d ≤ 4 / 5 → R = 5 / 2 * ρ₀ →
    HalfCutGraph N (Zs (.inr j)) a S s ρ₀ ε (fun x => L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ → 0 < a → 0 < S → |s| = 1 → 0 < ρ₀ → a * Real.cosh S = R → R ≤ R₀ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ ε' → ε' ≤ ε₀ → e ≤ ε₀ → (∀ X, ‖L.symm X - (halfFrame (filledDoublingC T.d) θ).symm X‖ ≤ e * ‖X‖) → HalfPiece (1 / 20) ε' (filledDoublingC T.d) θ.toReal R (Zs (.inr j)) → CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) →
    ∀ φ : ℝ, |φ| < Real.pi / 2 → RegularCut N (gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs) (cutChart R (Zs (.inr j)))
      (cutChange L a s R (Zs (.inr j))) (cutPoint (filledDoublingC T.d) (T.θH j) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} := by
  obtain ⟨ε₁, R₁, h1, h2, H⟩ := halfCut_coordinates
  obtain ⟨ε₂, R₂, h3, h4, K⟩ := collar_plane_deriv
  refine ⟨min ε₁ ε₂, min (min R₁ R₂) (1 / 4), lt_min h1 h3, lt_min (lt_min h2 h4) (by norm_num), ?_⟩
  intro T N O Zs j θ L a S s ρ₀ ε ε' e R f Ψ hθ c2 c3 hRd h ha hS hs hρ hcut hR0 hε hε1 hε' hε0 he hL hZ apart φ hφ
  have hR : 0 < R := by rw [hRd]; positivity
  have r1 : R ≤ R₁ := hR0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : R ≤ R₂ := hR0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : R ≤ 1 / 4 := hR0.trans (min_le_right _ _)
  have c0 : 0 < filledDoublingC T.d := by linarith
  have hRc : 37 / 20 * R ≤ filledDoublingC T.d * Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨C, eN⟩ := H _ θ L N _ a S s ρ₀ ε ε' e R f Ψ c2 c3 hRd h ha hS hs hρ hcut r1 hε hε1 hε' (hε0.trans (min_le_left _ _)) (he.trans (min_le_left _ _)) hL hZ φ hφ
  have g0 : cutChange L a s R (Zs (.inr j)) (0, φ) = (s * S, φ) := C.cut.self_of_nhds rfl
  have ny {ψ : ℝ} : ‖polarPoint R (0, ψ)‖ = R := by rw [norm_polarPoint hR]; simp
  have ry {x : Pl} (hx : |x.2| < Real.pi / 2) : 0 < (polarPoint R x).re := by
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hx).1, (abs_lt.mp hx).2⟩))
  have sZ := cutChart_interior hZ hR hφ
  have cl := K ε' e _ R θ L _ c2 c3 hR r2 hε' (hε0.trans (min_le_right _ _)) (he.trans (min_le_right _ _)) hL hZ (polarPoint R (0, φ)) (ry hφ) (by rw [ny]; linarith) (by rw [ny]; linarith)
  have imm := collar_immersion hR (x₀ := polarPoint R (0, φ)) (by rw [ny]; linarith) (h.cut _ (ry (x := (0, φ)) hφ).le ((ny (ψ := φ)).trans hRd)) sZ cl
  -- a neighbourhood of the point
  have near : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| < Real.pi / 2 := (isOpen_lt (by fun_prop : Continuous fun x : Pl => |x.2|) continuous_const).mem_nhds hφ
  have ce : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ) := by fun_prop
  have e1 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Real.exp x.1 < 7 / 4 := ce.eventually (gt_mem_nhds (by simp; norm_num))
  have e2 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 3 / 4 < Real.exp x.1 := ce.eventually (lt_mem_nhds (by simp; norm_num))
  have glued : ∀ᶠ x in 𝓝 ((0, φ) : Pl), gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs (cutPoint (filledDoublingC T.d) (T.θH j) R x) = cutChart R (Zs (.inr j)) x := by
    filter_upwards [e1] with x hx
    exact gluedChart_cutPoint apart c0 hR hRc (j := .inr j) rfl (filledDoublingScale_side T.pole.le T.le_half) (by linarith)
  have jac := C.jacobian.self_of_nhds
  have sN : ContDiffAt ℝ 3 N (cutChange L a s R (Zs (.inr j)) (0, φ)) := smooth_of_comp C.smooth jac eN sZ
  have iN := immersion_of_comp eN (sN.differentiableAt (by norm_num)) (C.smooth.differentiableAt (by norm_num)) imm
  rw [g0] at sN iN
  refine ⟨C, eN, sN, iN, glued, ?_, ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr glued, sZ.eventually (by simp)] with x a b
    exact smooth_of_comp (cutPoint_contDiff _ _ _).contDiffAt (cutPoint_jacobian c0.ne' hR _ x) a b
  · filter_upwards [near, e1, e2] with x a b c
    refine collar_exterior hRd h (by linarith) (ry a).le ?_ ?_
    · change _ < ‖polarPoint R x‖; rw [norm_polarPoint hR]; nlinarith
    · change ‖polarPoint R x‖ < _; rw [norm_polarPoint hR]; nlinarith
  · filter_upwards [near, e1] with x a b c
    exact cutPoint_outside hR hRc apart j c (by linarith) a


end Steklov.Realization.Nonlinear.Wide
