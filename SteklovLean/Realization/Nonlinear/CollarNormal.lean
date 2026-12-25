module

public import SteklovLean.Realization.Nonlinear.CutOrientation
public import SteklovLean.Realization.Nonlinear.CutSheet

@[expose] public section

/-! **The normal of a collar chart turns by `O(1/R)`.** `collar_normal`: near a half cut of radius `R` the unit normal `n` of the chart `cutChart R Z` satisfies `‖dn‖ ≤ (K/R) ‖dX‖`, with one constant for the family. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "Pl" => ℝ × ℝ

/-- The derivatives of `v ↦ F (q + s v)`. -/
theorem fderiv_affine {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Pl → W} (s : ℝ) (q : Pl) {v : Pl} (h : DifferentiableAt ℝ F (q + s • v)) (a : Pl) : fderiv ℝ (fun v => F (q + s • v)) v a = s • fderiv ℝ F (q + s • v) a := by
  have dl : HasFDerivAt (fun v : Pl => q + s • v) (s • ContinuousLinearMap.id ℝ Pl) v := ((hasFDerivAt_id v).const_smul s).const_add q
  refine (congrArg (fun T : Pl →L[ℝ] W => T a) (h.hasFDerivAt.comp v dl).fderiv).trans ?_
  simp

theorem fderiv2_affine {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Pl → W} (s : ℝ) (q : Pl) {v : Pl} (h : ContDiffAt ℝ 2 F (q + s • v)) (a b : Pl) :
    fderiv ℝ (fderiv ℝ fun v => F (q + s • v)) v a b = (s * s) • fderiv ℝ (fderiv ℝ F) (q + s • v) a b := by
  have c : ContinuousAt (fun v : Pl => q + s • v) v := by fun_prop
  have e : fderiv ℝ (fun v => F (q + s • v)) =ᶠ[𝓝 v] fun v => s • fderiv ℝ F (q + s • v) := by
    filter_upwards [c.eventually (h.eventually (by simp))] with w hw
    exact ContinuousLinearMap.ext fun a => fderiv_affine s q (hw.differentiableAt (by norm_num)) a
  have d : DifferentiableAt ℝ (fderiv ℝ F) (q + s • v) := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d' : DifferentiableAt ℝ (fun v => fderiv ℝ F (q + s • v)) v := DifferentiableAt.comp v (g := fderiv ℝ F) d (by fun_prop)
  rw [e.fderiv_eq, fderiv_fun_const_smul d', mul_smul]
  change s • fderiv ℝ (fun v => fderiv ℝ F (q + s • v)) v a b = _
  rw [fderiv_affine s q d]
  rfl

/-- The second derivative of the catenoid. -/
theorem catPos_second {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (q v w : Pl) : ‖fderiv ℝ (fderiv ℝ (catPos c)) q v w‖ ≤ 8 * annulusRadius c q.1 * (‖v‖ * ‖w‖) := by
  have n0 := (neckScale_pos hc hc1).le
  have d : HasFDerivAt (fderiv ℝ (catPos c)) (fderiv ℝ (fderiv ℝ (catPos c)) q) (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((((catPos_contDiff c).contDiffAt (x := q)).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have l : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have k := (d.comp_hasDerivAt (0 : ℝ) l).clm_apply (hasDerivAt_const (0 : ℝ) w)
  simp only [map_zero, add_zero] at k
  have t : HasDerivAt (fun s : ℝ => q.1 + s * v.1) v.1 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
  have θ : HasDerivAt (fun s : ℝ => q.2 + s * v.2) v.2 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2
  have e (i : Fin 3) : HasDerivAt (fun s : ℝ => ((fderiv ℝ (catPos c) ∘ fun s : ℝ => q + s • v) s w) i) (fderiv ℝ (fderiv ℝ (catPos c)) q v w i) 0 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 k
  have f (s : ℝ) : (fderiv ℝ (catPos c) ∘ fun s : ℝ => q + s • v) s w = w.1 • annulusTimeVector c (q.1 + s * v.1) (q.2 + s * v.2) + w.2 • annulusAngleVector c (q.1 + s * v.1) (q.2 + s * v.2) := catPos_fderiv c _ w
  simp only [f] at e
  have sh := t.sinh; have ch := t.cosh; have sn := θ.sin; have cs := θ.cos
  simp only [zero_mul, add_zero] at sh ch sn cs
  have a0 : fderiv ℝ (fderiv ℝ (catPos c)) q v w 0 = neckScale c * (w.1 * (Real.cosh q.1 * v.1 * Real.cos q.2 + Real.sinh q.1 * (-Real.sin q.2 * v.2)) - w.2 * (Real.sinh q.1 * v.1 * Real.sin q.2 + Real.cosh q.1 * (Real.cos q.2 * v.2))) := by
    refine (e 0).unique ((((((sh.mul cs).const_mul (neckScale c * w.1)).sub ((ch.mul sn).const_mul (neckScale c * w.2)))).congr_deriv (by simp only [zero_mul, add_zero]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [annulusTimeVector, annulusAngleVector, annulusRadius]; ring
  have a1 : fderiv ℝ (fderiv ℝ (catPos c)) q v w 1 = neckScale c * (w.1 * (Real.cosh q.1 * v.1 * Real.sin q.2 + Real.sinh q.1 * (Real.cos q.2 * v.2)) + w.2 * (Real.sinh q.1 * v.1 * Real.cos q.2 + Real.cosh q.1 * (-Real.sin q.2 * v.2))) := by
    refine (e 1).unique ((((((sh.mul sn).const_mul (neckScale c * w.1)).add ((ch.mul cs).const_mul (neckScale c * w.2)))).congr_deriv (by simp only [zero_mul, add_zero]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [annulusTimeVector, annulusAngleVector, annulusRadius]; ring
  have a2 : fderiv ℝ (fderiv ℝ (catPos c)) q v w 2 = 0 := by
    refine (e 2).unique ((hasDerivAt_const (0 : ℝ) (w.1 * neckScale c)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [annulusTimeVector, annulusAngleVector]
  have C0 := Real.cosh_pos q.1
  have sc : |Real.sinh q.1| ≤ Real.cosh q.1 := abs_le.mpr ⟨by linarith [Real.exp_pos q.1, Real.cosh_add_sinh q.1], (Real.sinh_lt_cosh q.1).le⟩
  have cc : |Real.cosh q.1| ≤ Real.cosh q.1 := (abs_of_pos C0).le
  have s1 := Real.abs_sin_le_one q.2
  have c1 := Real.abs_cos_le_one q.2
  have v1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have v2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  have w1 : |w.1| ≤ ‖w‖ := norm_fst_le w
  have w2 : |w.2| ≤ ‖w‖ := norm_snd_le w
  have term {x y z u : ℝ} (hx : |x| ≤ Real.cosh q.1) (hy : |y| ≤ ‖v‖) (hz : |z| ≤ 1) (hu : |u| ≤ ‖w‖) : |u * (x * y * z)| ≤ Real.cosh q.1 * (‖v‖ * ‖w‖) := by
    rw [abs_mul, abs_mul, abs_mul]
    calc |u| * (|x| * |y| * |z|) ≤ ‖w‖ * (Real.cosh q.1 * ‖v‖ * 1) := by gcongr
      _ = _ := by ring
  set P := Real.cosh q.1 * (‖v‖ * ‖w‖) with hP
  have P0 : 0 ≤ P := by positivity
  have b0 : |fderiv ℝ (fderiv ℝ (catPos c)) q v w 0| ≤ neckScale c * (4 * P) := by
    rw [a0, abs_mul, abs_of_nonneg n0]
    refine mul_le_mul_of_nonneg_left ?_ n0
    have h1 := abs_le.mp (term cc v1 c1 w1); have h2 := abs_le.mp (term sc v2 s1 w1); have h3 := abs_le.mp (term sc v1 s1 w2); have h4 := abs_le.mp (term cc v2 c1 w2)
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have b1 : |fderiv ℝ (fderiv ℝ (catPos c)) q v w 1| ≤ neckScale c * (4 * P) := by
    rw [a1, abs_mul, abs_of_nonneg n0]
    refine mul_le_mul_of_nonneg_left ?_ n0
    have h1 := abs_le.mp (term cc v1 s1 w1); have h2 := abs_le.mp (term sc v2 c1 w1); have h3 := abs_le.mp (term sc v1 c1 w2); have h4 := abs_le.mp (term cc v2 s1 w2)
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  refine le_of_sq_le_sq ?_ (by rw [annulusRadius]; positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, a2, Real.norm_eq_abs, Real.norm_eq_abs, norm_zero]
  have q0 := pow_le_pow_left₀ (abs_nonneg _) b0 2
  have q1 := pow_le_pow_left₀ (abs_nonneg _) b1 2
  have e : 8 * annulusRadius c q.1 * (‖v‖ * ‖w‖) = 2 * (neckScale c * (4 * P)) := by rw [hP, annulusRadius]; ring
  rw [e]
  nlinarith [sq_nonneg (neckScale c * (4 * P))]

/-- The jet of the collar chart in real coordinates: it is close to the catenoid with two derivatives. -/
theorem halfPiece_jet {ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece (1 / 20) ε c θ R Z) (c2 : 1 / 2 ≤ c) (c3 : c ≤ 3 / 4) (hR : 0 < R) (R1 : R ≤ 1 / 2) (hε : 0 ≤ ε) {q : Pl} (y0 : 0 < (Jets.planeC q).re) (y1 : 3 / 4 * R < ‖Jets.planeC q‖)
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
theorem collar_normal : ∃ ε₀ K₀ : ℝ, 0 < ε₀ ∧ 0 ≤ K₀ ∧ ∀ (ε c θ R : ℝ) (Z : ℂ → ExteriorAmbient), 1 / 2 ≤ c → c ≤ 3 / 4 → 0 < R → R ≤ 1 / 2 → 0 ≤ ε → ε ≤ ε₀ → HalfPiece (1 / 20) ε c θ R Z →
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


end Steklov.Realization.Nonlinear
