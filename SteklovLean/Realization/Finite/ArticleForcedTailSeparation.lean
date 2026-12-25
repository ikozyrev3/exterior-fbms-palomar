module

public import SteklovLean.Realization.Finite.ArticleBridgeAngularDerivative
public import SteklovLean.Realization.Finite.ArticleForcedHalfBridgeCuts
public import SteklovLean.Realization.Finite.ArticleForcedHalfBridgeSeam
public import SteklovLean.Realization.Finite.ArticlePregluingGraphPatch
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound

@[expose] public section

/-! Quantitative ordering of the forced half-bridge tails in the inner
interpolation annulus, and separation of the opposing interpolated edges. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c φ ρ R α : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (B : ℝ → ℝ → ℝ)

def ray (φ r : ℝ) := (r * Real.cos φ, r * Real.sin φ)

/-- The vertical and radial corrections have the same normal coefficient,
including the first harmonic. -/
theorem forced_vertical_identity (χ : ℝ → ℝ) (a k c s φ : ℝ) (B : ℝ → ℝ → ℝ) :
    forcedHalf χ a k c B s φ 2 =
      a*s + Function.uncurry B (ray φ (a * Real.cosh s)) +
        (a * Real.cosh s - forcedFactor χ a k c s φ) * Real.sinh s := by
  simp only [forcedHalf, forceVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    articleBridgeNormal_coord2, articleHalfBridgeRaw_coord2, ray, Function.uncurry,
    forcedFactor, articleHalfBridgeXFactor, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos s).ne']
  ring

theorem ray_bound (φ r : ℝ) : ‖ray φ r‖ ≤ |r| := by
  apply (norm_prod_le_iff).mpr
  simp only [ray, Real.norm_eq_abs, abs_mul]
  exact ⟨mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _),
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)⟩

variable (hR : 0 < R) (hRs : R ≤ 1/64)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hzero : fderiv ℝ (Function.uncurry B) 0 = 0)

include hR hB hM hzero in
theorem middle_ray_shift (φ : ℝ) {t u : ℝ} (ht : |t| < R) (hu : |u| < R) :
    |Function.uncurry B (ray φ t) - Function.uncurry B (ray φ u)| ≤ 1/64 * |t-u| := by
  let U := Metric.ball (0 : ℝ × ℝ) R
  have hd (x : ℝ × ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (Function.uncurry B) x :=
    ((hB.2.2.2.1 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hg (x : ℝ × ℝ) (hx : x ∈ U) : ‖fderiv ℝ (Function.uncurry B) x‖ ≤ 1/64 := by
    refine (articleBridgeMiddleGraph_fderiv_norm_le_of_order_six_and_vanishing
      R α _ x hR hB hzero hx).trans ?_
    have hxR : ‖x‖ ≤ R := by simpa [U,Metric.mem_ball] using (Metric.mem_ball.mp hx).le
    refine (mul_le_mul_of_nonneg_left hxR (div_nonneg
      (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _) (sq_nonneg _))).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hR)]
    linarith [mul_le_mul_of_nonneg_right hM hR.le]
  have hmem (r : ℝ) (h : |r| < R) : ray φ r ∈ U := by
    simpa [U,Metric.mem_ball] using (ray_bound φ r).trans_lt h
  have H := (convex_ball (0 : ℝ × ℝ) R).norm_image_sub_le_of_norm_fderiv_le
    hd hg (hmem u hu) (hmem t ht)
  rw [Real.norm_eq_abs, show ray φ t - ray φ u = ray φ (t-u) by
    ext <;> simp [ray,sub_mul]] at H
  exact H.trans (mul_le_mul_of_nonneg_left (ray_bound _ _) (by norm_num))

include hc he hs hn hm ha hk hb hR hB hM hzero in
theorem forced_height_error {s : ℝ} (hφ : |φ| ≤ Real.pi/2)
    (hw : a*Real.cosh s < R) (hsmall : (10 + |k|/4) * R + 2 * |c| * Real.cosh s ≤ 1/4)
    (hu : |forcedFactor χ a k c s φ| < R) :
    |forcedHalf χ a k c B s φ 2 -
      Function.uncurry B (ray φ (forcedFactor χ a k c s φ)) - a*s| ≤ a/2 := by
  have hrad := forced_deviation hc he hs hn hm ha hk hb s hφ
  have hpos : 0 < a * Real.cosh s := by positivity
  have hg := middle_ray_shift B hR hB hM hzero φ
    (by rwa [abs_of_pos hpos] : |a*Real.cosh s| < R) hu
  rw [abs_sub_comm] at hrad
  have hshift : |a * Real.cosh s - forcedFactor χ a k c s φ| ≤
      a^2*(10+|k|/4) + 2*a*|c| := by
    rw [abs_sub_comm]
    change |forcedRadius true χ a k 0 c φ s - _| ≤ _
    unfold forcedRadius
    rw [sub_right_comm]
    simpa only [abs_zero,zero_add] using (abs_sub _ _).trans
      (add_le_add (raw_radius_error true a k s φ (fun _ => hφ))
        (force_radial_shift hc he hs hn hm ha 0 c s φ))
  have hsinh : |Real.sinh s| ≤ Real.cosh s := by
    apply abs_le.mpr
    have H := Real.sinh_lt_cosh (-s)
    rw [Real.sinh_neg,Real.cosh_neg] at H
    exact ⟨by linarith,(Real.sinh_lt_cosh s).le⟩
  have hv : |(a * Real.cosh s - forcedFactor χ a k c s φ) * Real.sinh s| ≤ a/4 := by
    rw [abs_mul]
    refine (mul_le_mul hshift hsinh (abs_nonneg _) (by positivity)).trans ?_
    have H := mul_le_mul_of_nonneg_left hw.le (show 0 ≤ a*(10+|k|/4) by positivity)
    linarith [mul_le_mul_of_nonneg_left hsmall ha.le]
  rw [forced_vertical_identity]
  have hbg := hg.trans (mul_le_mul_of_nonneg_left hrad (by norm_num : (0:ℝ) ≤ 1/64))
  apply abs_le.mpr
  constructor <;> nlinarith [(abs_le.mp hv).1,(abs_le.mp hv).2,
    (abs_le.mp hbg).1,(abs_le.mp hbg).2]

variable (hmatch : R = 5/2 * ρ) (hkB : k = articleBridgeMiddleGraphTraceFreeCoefficient B)
    (hca : |c| * R ≤ a/64)

include hc he hs hn hm ha hr hRs hB hM hzero hmatch hkB hca in
theorem forced_tail_gap {r : ℝ} (hφ : |φ| ≤ Real.pi/2) (ht : r ∈ Icc ρ (2*ρ)) :
    forcedHalf χ a k c B (tailParam χ a k c (-1) r φ) φ 2 + a <
    forcedHalf χ a k c B (tailParam χ a k c 1 r φ) φ 2 := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hR' : 0 < R := by linarith
  have hK : |k| * R ≤ 3/64 := by
    rw [hkB]
    refine (mul_le_mul_of_nonneg_right
      (articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six
        R α B hR' hB) hR'.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hR')]
    change 3 * ScaledHolder.scaledHolderNorm _ _ _ _ (Function.uncurry B) * R ≤ _
    linarith [mul_le_mul_of_nonneg_right hM hR'.le]
  have hwaist : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  have haw : a ≤ R/5 := by linarith
  have hk' : a*(14+3*|k|/4) ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_left haw (abs_nonneg k)]
  have hb' : |c| ≤ 1/24 := by
    apply le_of_mul_le_mul_right _ hR'
    linarith
  have H (sign : ℝ) (hsg : |sign| = 1) :
      let s := tailParam χ a k c sign r φ
      1 < sign*s ∧
      |forcedHalf χ a k c B s φ 2 - Function.uncurry B (ray φ r) - a*s| ≤ a/2 := by
    intro s
    obtain ⟨h1,h2,_⟩ := tailParam_spec hc he hs hn hm ha hk' hb'
      (hr.trans ht.1) hsg hφ
    change forcedFactor χ a k c s φ = r at h2
    have hd := forced_deviation hc he hs hn hm ha hk' hb' s hφ
    rw [h2] at hd
    have hw : a*Real.cosh s < R := by linarith [(abs_le.mp hd).1,ht.2]
    have hsmall : (10+|k|/4)*R + 2*|c| *Real.cosh s ≤ 1/4 := by
      have H : |c| * Real.cosh s ≤ 1/64 := by
        apply le_of_mul_le_mul_left _ ha
        linarith [mul_le_mul_of_nonneg_left hw.le (abs_nonneg c)]
      linarith
    have hu : |forcedFactor χ a k c s φ| < R := by
      rw [h2,abs_of_pos (hρ.trans_le ht.1)]
      linarith [ht.2]
    have he' := forced_height_error hc he hs hn hm ha hk' hb' B hR' hB hM hzero
      hφ hw hsmall hu
    rw [h2] at he'
    exact ⟨h1,he'⟩
  obtain ⟨hl,hleft⟩ := H (-1) (by norm_num)
  obtain ⟨hu,hright⟩ := H 1 (by norm_num)
  linarith [(abs_le.mp hleft).2,(abs_le.mp hright).1,
    mul_lt_mul_of_pos_left hl ha,mul_lt_mul_of_pos_left hu ha]

theorem blend_order {u v : ℝ} {f g F G : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : f x < F x) (hg : g x < G x) :
    articlePregluingGraphBlend u v f g x < articlePregluingGraphBlend u v F G x := by
  obtain ⟨h0,h1⟩ := articlePregluingRadialWeight_mem_Icc (r₀ := u) (r₁ := v) x
  unfold articlePregluingGraphBlend
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simpa using hg
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hf h)
      (mul_le_mul_of_nonneg_left hg.le (sub_nonneg.mpr h1))

include hc he hs hn hm ha hr hRs hB hM hzero hmatch hkB hca in
theorem interpolated_order (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) (hφ : |articlePregluingHalfAngle x| ≤ Real.pi / 2)
    (hx : articlePregluingRadiusSq x ∈ Icc (ρ^2) ((4*ρ)^2))
    (hg : 0 < gap x)
    (ho : (3*ρ)^2 ≤ articlePregluingRadiusSq x → outer (-1) x < outer 1 x) :
    let F := fun sign => articlePregluingThreeStageInterpolation ρ
      (tailHeight χ a k c sign B) (articlePregluingPlateauGraph sign (Function.uncurry B) gap)
      (outer sign)
    F (-1) x < F 1 x := by
  intro F
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hplate : articlePregluingPlateauGraph (-1) (Function.uncurry B) gap x <
      articlePregluingPlateauGraph 1 (Function.uncurry B) gap x := by
    unfold articlePregluingPlateauGraph
    linarith
  have hout : articlePregluingOuterInterpolation ρ
      (articlePregluingPlateauGraph (-1) (Function.uncurry B) gap) (outer (-1)) x <
      articlePregluingOuterInterpolation ρ
      (articlePregluingPlateauGraph 1 (Function.uncurry B) gap) (outer 1) x := by
    rcases le_total (articlePregluingRadiusSq x) ((3*ρ)^2) with h | h
    · rw [articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h,
        articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h]
      exact hplate
    · exact blend_order hplate (ho h)
  unfold F
  rcases le_total ((2*ρ)^2) (articlePregluingRadiusSq x) with h | h
  · rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ h,
      articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ h]
    exact hout
  · have hr' : Real.sqrt (articlePregluingRadiusSq x) ∈ Icc ρ (2*ρ) :=
      ⟨(Real.le_sqrt hp.le ((sq_nonneg _).trans hx.1)).mpr hx.1,
        (Real.sqrt_le_iff).mpr ⟨by positivity,h⟩⟩
    have hh := forced_tail_gap hc he hs hn hm ha hr B hRs hB hM hzero hmatch hkB hca hφ hr'
    exact blend_order (lt_of_le_of_lt (le_add_of_nonneg_right ha.le) hh) hout

theorem half_angle_bound {x : ℝ × ℝ} (hx : 0 ≤ x.1) :
    |articlePregluingHalfAngle x| ≤ Real.pi/2 := by
  rcases hx.eq_or_lt with h | h
  · rcases x with ⟨x,y⟩
    change 0 = x at h
    subst x
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [articlePregluingHalfAngle_eq_neg_pi_div_two_of_secondCoord_neg hy,abs_neg,
        abs_of_pos (by positivity : 0 < Real.pi/2)]
    · simp [articlePregluingHalfAngle]; positivity
    · rw [articlePregluingHalfAngle_eq_pi_div_two_of_secondCoord_pos hy,
        abs_of_pos (by positivity : 0 < Real.pi/2)]
  · rw [articlePregluingHalfAngle_eq_arctan_of_firstCoord_pos h, abs_le]
    have H := Real.arctan_lt_pi_div_two (-(x.2/x.1))
    rw [Real.arctan_neg] at H
    exact ⟨by linarith,(Real.arctan_lt_pi_div_two _).le⟩

def halfCollar (ρ : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ articlePregluingRadiusSq x ∈ Icc (ρ^2) ((4*ρ)^2)}

def interpolant (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) (sign : ℝ) :=
  articlePregluingThreeStageInterpolation ρ (tailHeight χ a k c sign B)
    (articlePregluingPlateauGraph sign (Function.uncurry B) gap) (outer sign)

def collarImage (ρ : ℝ) (f : ℝ × ℝ → ℝ) :=
  (fun x => sphereChart (articlePregluingVerticalGraphPoint f x)) '' halfCollar ρ

theorem recover_collar (hρ : 0 < ρ) (hsmall : 4*ρ < 1)
    (f : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    sphereChartInverse (sphereChart (articlePregluingVerticalGraphPoint f x)) =
      articlePregluingVerticalGraphPoint f x := by
  have h := hx.2.2
  unfold articlePregluingRadiusSq at h
  have h1 : x.1 < 1 := by nlinarith [sq_nonneg x.2]
  apply sphereChartInverse_leftInverse_of_denom_pos
  unfold sphereChartDenom
  rw [articlePregluingVerticalGraphPoint_coord0]
  linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint f x‖]

variable (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)
    (hg : ∀ x ∈ halfCollar ρ, 0 < gap x)
    (ho : ∀ x ∈ halfCollar ρ, (3*ρ)^2 ≤ articlePregluingRadiusSq x → outer (-1) x < outer 1 x)

include hc he hs hn hm ha hr hRs hB hM hzero hmatch hkB hca hg ho in
theorem collar_disjoint :
    Disjoint (collarImage ρ (interpolant χ a k c ρ B gap outer (-1)))
      (collarImage ρ (interpolant χ a k c ρ B gap outer 1)) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hsmall : 4*ρ < 1 := by linarith
  apply disjoint_left.mpr
  rintro y ⟨x,hx,hx'⟩ ⟨z,hz,hz'⟩
  have H := congrArg sphereChartInverse (hx'.trans hz'.symm)
  dsimp only at H
  rw [recover_collar hp hsmall _ hx,recover_collar hp hsmall _ hz] at H
  have hcoord (i : Fin 3) := congrArg (fun Y : ExteriorAmbient => Y i) H
  have heq : x = z := Prod.ext (by simpa using hcoord 0) (by simpa using hcoord 1)
  subst z
  have H' : interpolant χ a k c ρ B gap outer (-1) x =
      interpolant χ a k c ρ B gap outer 1 x := by simpa using hcoord 2
  exact (interpolated_order hc he hs hn hm ha hr B hRs hB hM hzero hmatch hkB hca
    gap outer x (half_angle_bound hx.1) hx.2 (hg x hx) (ho x hx)).ne H'


end SteklovLean.Realization.Finite.BridgeScale
