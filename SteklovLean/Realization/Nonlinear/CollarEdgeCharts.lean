module

public import SteklovLean.Realization.Nonlinear.CollarRegular
public import SteklovLean.Realization.Nonlinear.DoublingAwayCharts
public import SteklovLean.Realization.Nonlinear.HalfSpaceExtension

@[expose] public section

/-! **lem:nonlinear, first assertion: the collar charts are charts with edge.** Near a centre the chart of a sheet is `Z ∘ centreCoord`, where `Z` is close to the critical catenoid (`ChartPiece`). `collar_patch` gives its smoothness and the distance of the derivatives,
`collar_interior_edgeChart` the chart at the points with `t > artanh c`, and `collar_edge_edgeChart` the chart at the edge of a half centre. The lower bound of the derivative is `λ(t)/2`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar
open Analytic.Jets (C3Bound)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The critical catenoid in the coordinates `(t, θ)`. -/
def catPos (c : ℝ) (q : ℝ × ℝ) : ExteriorAmbient := annulusPosition c q.1 q.2

theorem catPos_contDiff (c : ℝ) : ContDiff ℝ ∞ (catPos c) := (SteklovLean.Realization.Finite.StackOuter.normalPhase_contDiff c).fst

theorem catPos_fderiv (c : ℝ) (q w : ℝ × ℝ) : fderiv ℝ (catPos c) q w = w.1 • annulusTimeVector c q.1 q.2 + w.2 • annulusAngleVector c q.1 q.2 := by
  have d := ((catPos_contDiff c).differentiable (by simp) q).hasFDerivAt
  have h1 : fderiv ℝ (catPos c) q (1, 0) = annulusTimeVector c q.1 q.2 :=
    (d.comp_hasDerivAt (f := fun u : ℝ => (u, q.2)) q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _))).unique (annulus_time_derivative c q.1 q.2)
  have h2 : fderiv ℝ (catPos c) q (0, 1) = annulusAngleVector c q.1 q.2 :=
    (d.comp_hasDerivAt (f := fun u : ℝ => (q.1, u)) q.2 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id q.2))).unique (annulus_angle_derivative c q.1 q.2)
  rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem catPos_fderiv_norm (c : ℝ) (q w : ℝ × ℝ) : ‖fderiv ℝ (catPos c) q w‖ ^ 2 = annulusRadius c q.1 ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
  rw [catPos_fderiv, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, annulusTimeVector, annulusAngleVector, annulusRadius, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (neckScale c ^ 2 * (w.1 ^ 2 * Real.sinh q.1 ^ 2 + w.2 ^ 2 * Real.cosh q.1 ^ 2)) * Real.sin_sq_add_cos_sq q.2 - (neckScale c ^ 2 * w.1 ^ 2) * Real.cosh_sq q.1

theorem catPos_lower {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (q w : ℝ × ℝ) : annulusRadius c q.1 * ‖w‖ ≤ ‖fderiv ℝ (catPos c) q w‖ := by
  have l0 := annulusRadius_pos hc hc1 q.1
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [catPos_fderiv_norm, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_cases |w.1| |w.2| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, sq_abs] <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]

/-- The radial growth of the critical catenoid is at least `c`. -/
theorem catPos_radial {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {q : ℝ × ℝ} (hq : Real.artanh c ≤ q.1) : c ≤ inner ℝ (catPos c q) (fderiv ℝ (catPos c) q (1, 0)) := by
  have p : 0 < 1 - c ^ 2 := by nlinarith
  have s0 := Real.sqrt_pos.mpr p
  have s2 := Real.sq_sqrt p.le
  have n0 := neckScale_pos hc hc1
  have en : neckScale c = c * Real.sqrt (1 - c ^ 2) := rfl
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.le
  have eb : neckScale c * Real.cosh (Real.artanh c) = c := annulusRadius_boundary hc hc1
  have es : neckScale c * Real.sinh (Real.artanh c) = c ^ 2 := by
    have h1 : (neckScale c * Real.sinh (Real.artanh c)) ^ 2 = (c ^ 2) ^ 2 := by
      have := Real.cosh_sq (Real.artanh c)
      have e2 : (neckScale c * Real.cosh (Real.artanh c)) ^ 2 = c ^ 2 := by rw [eb]
      have e3 : neckScale c ^ 2 = c ^ 2 * (1 - c ^ 2) := by rw [en, mul_pow, s2]
      rw [mul_pow, this] at e2
      rw [mul_pow]
      linear_combination e2 - e3
    exact (pow_left_inj₀ (mul_nonneg n0.le (Real.sinh_nonneg_iff.mpr a0)) (by positivity) two_ne_zero).mp h1
  have m1 : c ≤ neckScale c * Real.cosh q.1 := by
    refine eb.ge.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans hq)]; exact hq)) n0.le
  have m2 : c ^ 2 ≤ neckScale c * Real.sinh q.1 := by
    refine es.ge.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hq) n0.le
  have e : inner ℝ (catPos c q) (fderiv ℝ (catPos c) q (1, 0)) = neckScale c * Real.sinh q.1 * (neckScale c * Real.cosh q.1) + neckScale c * (Real.sqrt (1 - c ^ 2) + neckScale c * (q.1 - Real.artanh c)) := by
    rw [catPos_fderiv]
    simp only [catPos, PiLp.inner_apply, Fin.sum_univ_three, annulusPosition, annulusCoordinates, annulusTimeVector, annulusAngleVector, annulusRadius, annulusHeight, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, one_mul, add_zero, RCLike.inner_apply, conj_trivial]
    linear_combination (neckScale c ^ 2 * Real.cosh q.1 * Real.sinh q.1) * Real.sin_sq_add_cos_sq q.2
  rw [e]
  have m3 := mul_le_mul m2 m1 hc.le (le_trans (by positivity) m2)
  have m4 : 0 ≤ neckScale c * (neckScale c * (q.1 - Real.artanh c)) := by have := sub_nonneg.mpr hq; positivity
  have m5 : neckScale c * Real.sqrt (1 - c ^ 2) = c * (1 - c ^ 2) := by rw [en, mul_assoc, ← sq, s2]
  nlinarith

theorem catPos_shift (c a b : ℝ) (n : ℤ) : catPos c (a, b - 2 * Real.pi * n) = catPos c (a, b) := by
  have e : b - 2 * Real.pi * n = b - n * (2 * Real.pi) := by ring
  simp only [catPos, annulusPosition, annulusCoordinates, e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

/-- Near a point the coordinate of a centre is affine. -/
theorem centreCoord_eventually {t θ l : ℝ} {q : ℝ × ℝ} (hw : |wrap (q.2 - θ)| < Real.pi) : ∀ᶠ p in 𝓝 q, centreCoord t θ l p = centreCoord t θ l q + l • Jets.planeC (p - q) := by
  have h := (show Continuous fun p : ℝ × ℝ => p.2 - θ by fun_prop).continuousAt.eventually (wrap_eventually hw : ∀ᶠ y in 𝓝 (q.2 - θ), _)
  filter_upwards [h] with p hp
  have h0 := h.self_of_nhds
  rw [Jets.planeC_apply]
  apply Complex.ext <;> simp only [centreCoord, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Prod.fst_sub, Prod.snd_sub]
  · ring
  · rw [hp, h0]; ring

theorem wrap_small {t θ l R : ℝ} (hl : 0 < l) (hRl : R ≤ l) {q : ℝ × ℝ} (h : ‖centreCoord t θ l q‖ < 7 / 4 * R) : |wrap (q.2 - θ)| < Real.pi := by
  have h1 := (Complex.abs_im_le_norm (centreCoord t θ l q)).trans_lt h
  change |l * wrap (q.2 - θ)| < _ at h1
  rw [abs_mul, abs_of_pos hl] at h1
  have h2 : l * |wrap (q.2 - θ)| < l * (7 / 4) := by linarith
  linarith [lt_of_mul_lt_mul_left h2 hl.le, Real.pi_gt_three]

/-- **The chart in the collar and the critical catenoid.** -/
theorem collar_patch {ε c t θ l R : ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (hZ : ChartPiece (1 / 20) ε (Real.artanh c) c t θ l R O Z) (hc : 0 < c) (hc1 : c < 1) (hl : 0 < l) (hR : 0 < R) (hRl : R ≤ l) {q : ℝ × ℝ}
    (hq : Real.artanh c < q.1) (h1 : 17 / 20 * R ≤ ‖centreCoord t θ l q‖) (h2 : ‖centreCoord t θ l q‖ < 7 / 4 * R) :
    let Y := fun p => Z (centreCoord t θ l p)
    ContDiffAt ℝ 2 Y q ∧ ‖fderiv ℝ Y q - fderiv ℝ (catPos c) q‖ ≤ ε * annulusRadius c q.1 ∧ ‖Y q - catPos c q‖ ≤ ε * annulusRadius c q.1 * (1 / 20) := by
  intro Y
  let y := centreCoord t θ l q
  let s := R / 20
  let r := s / l
  have s0 : 0 < s := by positivity
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 / 20 := by simp only [r, s]; rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have rl : l * r = s := mul_div_cancel₀ _ hl.ne'
  have ey : t + y.re / l = q.1 := by change t + l * (q.1 - t) / l = _; field_simp; ring
  have ev (v : ℝ × ℝ) : t + (y + s • Jets.planeC v).re / l = q.1 + r * v.1 := by
    have : (y + s • Jets.planeC v).re = y.re + s * v.1 := by rw [Jets.planeC_apply]; simp
    rw [this, add_div, ← add_assoc, ey]; simp only [r]; ring
  let D : Set (ℝ × ℝ) := ball 0 (1 / 2) ∩ {v | Real.artanh c < q.1 + r * v.1}
  have hD : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hDc : Convex ℝ D := by
    refine (convex_ball _ _).inter ?_
    have : {v : ℝ × ℝ | Real.artanh c < q.1 + r * v.1} = (r • ContinuousLinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioi (Real.artanh c - q.1) := by
      ext v; simp [sub_lt_iff_lt_add']
    rw [this]
    exact (convex_Ioi _).linear_preimage (r • ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap
  have h0 : (0 : ℝ × ℝ) ∈ D := ⟨mem_ball_self (by norm_num), by simpa using hq⟩
  have np (v : ℝ × ℝ) (hv : v ∈ ball (0 : ℝ × ℝ) 1) : ‖s • Jets.planeC v‖ ≤ 2 * s := by
    rw [norm_smul, Real.norm_of_nonneg s0.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ s0.le
    have a := Complex.norm_le_abs_re_add_abs_im (Jets.planeC v)
    have b := (norm_fst_le v).trans (mem_ball_zero_iff.mp hv).le
    have c := (norm_snd_le v).trans (mem_ball_zero_iff.mp hv).le
    rw [Real.norm_eq_abs] at b c
    change _ ≤ |v.1| + |v.2| at a
    linarith
  have cc := (hZ.patches 1 s y D zero_le_one le_rfl (by simp only [s]; linarith) (by simp only [s]; linarith) (by rw [ey]; exact hq.le) hD hDc inter_subset_left (fun v hv => by rw [ev]; exact hv.2)
    fun v hv => by
      have n := np v hv
      have a := norm_sub_norm_le y (-(s • Jets.planeC v))
      have b := norm_add_le y (s • Jets.planeC v)
      rw [sub_neg_eq_add, norm_neg] at a
      change 17 / 20 * R ≤ ‖y‖ at h1
      change ‖y‖ < 7 / 4 * R at h2
      have es : s = R / 20 := rfl
      constructor <;> linarith).2.2.1
  rw [ey] at cc
  set F : ℝ × ℝ → ExteriorAmbient := fun v => Z (y + s • Jets.planeC v) - (normalPhase c (Jets.centreMark t θ l (y + s • Jets.planeC v))).1 with hF
  have b0 : ‖F 0‖ ≤ ε * (annulusRadius c q.1 * r) := by have := cc.bound 0 (by norm_num) 0 h0; rwa [norm_iteratedFDeriv_zero] at this
  have b1 : ‖fderiv ℝ F 0‖ ≤ ε * (annulusRadius c q.1 * r) := by have := cc.bound 1 (by norm_num) 0 h0; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have sF : ContDiffAt ℝ 3 F 0 := cc.smooth.contDiffAt (hD.mem_nhds h0)
  let back : ℝ × ℝ → ℝ × ℝ := fun p => r⁻¹ • (p - q)
  have bq : back q = 0 := by simp [back]
  have bd : HasFDerivAt back (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const q).const_smul r⁻¹
  have bs : ContDiff ℝ 3 back := (contDiff_id.sub contDiff_const).const_smul _
  have loc : Y =ᶠ[𝓝 q] fun p => catPos c p + F (back p) := by
    filter_upwards [centreCoord_eventually (t := t) (l := l) (wrap_small hl hRl h2)] with p hp
    have e : y + s • Jets.planeC (back p) = centreCoord t θ l p := by
      rw [hp]
      congr 1
      rw [Jets.planeC_apply, Jets.planeC_apply]
      apply Complex.ext <;> simp only [back, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [← rl] <;> field_simp <;> ring
    have k : (normalPhase c (Jets.centreMark t θ l (centreCoord t θ l p))).1 = catPos c p := by
      rw [centreMark_centreCoord hl]
      exact catPos_shift c p.1 p.2 _
    simp only [hF, e, k, Y]
    abel
  have dF : HasFDerivAt F (fderiv ℝ F 0) (back q) := by rw [bq]; exact (sF.differentiableAt (by norm_num)).hasFDerivAt
  have dC := ((catPos_contDiff c).differentiable (by simp) q).hasFDerivAt
  have dY := (dC.add (dF.comp q bd)).congr_of_eventuallyEq loc
  refine ⟨((((catPos_contDiff c).contDiffAt.of_le (by simp)).add (ContDiffAt.comp q (g := F) (f := back) (by rw [bq]; exact sF.of_le (by norm_num)) (bs.contDiffAt.of_le (by norm_num))))).congr_of_eventuallyEq loc, ?_, ?_⟩
  · rw [dY.fderiv, add_sub_cancel_left, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr r0.le), inv_mul_le_iff₀ r0]
    linarith
  · have e := loc.self_of_nhds
    dsimp only at e
    rw [e, bq, add_sub_cancel_left]
    refine b0.trans ?_
    have := mul_le_mul_of_nonneg_left r1 ((norm_nonneg _).trans b1 |> fun h => by
      have : 0 ≤ ε * annulusRadius c q.1 * r := by linarith
      exact nonneg_of_mul_nonneg_left this r0)
    linarith

theorem collar_lower {ε c t θ l R : ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (hZ : ChartPiece (1 / 20) ε (Real.artanh c) c t θ l R O Z) (hc : 0 < c) (hc1 : c < 1) (hl : 0 < l) (hR : 0 < R) (hRl : R ≤ l) (hε : ε ≤ 1 / 20) {q : ℝ × ℝ}
    (hq : Real.artanh c < q.1) (h1 : 17 / 20 * R ≤ ‖centreCoord t θ l q‖) (h2 : ‖centreCoord t θ l q‖ < 7 / 4 * R) : LowerAt (fun p => Z (centreCoord t θ l p)) (1 / 2 * annulusRadius c q.1) q := by
  obtain ⟨a1, a2, -⟩ := collar_patch hZ hc hc1 hl hR hRl hq h1 h2
  have l0 := annulusRadius_pos hc hc1 q.1
  refine ⟨a1, fun w => ?_⟩
  have b1 := catPos_lower hc hc1 q w
  have b2 := (fderiv ℝ (fun p => Z (centreCoord t θ l p)) q - fderiv ℝ (catPos c) q).le_of_opNorm_le a2 w
  have b3 := norm_sub_norm_le (fderiv ℝ (catPos c) q w) (fderiv ℝ (fun p => Z (centreCoord t θ l p)) q w)
  rw [norm_sub_rev] at b3
  change ‖fderiv ℝ (fun p => Z (centreCoord t θ l p)) q w - fderiv ℝ (catPos c) q w‖ ≤ _ at b2
  have b4 : ε * annulusRadius c q.1 * ‖w‖ ≤ 1 / 20 * (annulusRadius c q.1 * ‖w‖) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hε (by positivity)
  have b5 : 0 ≤ annulusRadius c q.1 * ‖w‖ := by positivity
  linarith

/-- **The chart in a collar at a point of the interior.** -/
theorem collar_interior_edgeChart {ε c t θ l R : ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (hZ : ChartPiece (1 / 20) ε (Real.artanh c) c t θ l R O Z) (hc : 1 / 2 ≤ c) (hc1 : c < 1) (hl : 0 < l) (hR : 0 < R) (hRl : R ≤ l)
    (hε : ε ≤ 1 / 20) {q : ℝ × ℝ} (hq : Real.artanh c < q.1) (h1 : 17 / 20 * R ≤ ‖centreCoord t θ l q‖) (h2 : ‖centreCoord t θ l q‖ < 7 / 4 * R) {M : Set ExteriorAmbient} (ext : ∀ X ∈ M, 1 ≤ ‖X‖)
    (into : ∀ᶠ p in 𝓝[{p | Real.artanh c ≤ p.1}] q, Z (centreCoord t θ l p) ∈ M) :
    EdgeChart M {p | Real.artanh c ≤ p.1} (1, 0) (1 / 2 * annulusRadius c q.1) (fun p => Z (centreCoord t θ l p)) q := by
  have c0 : 0 < c := by linarith
  have low := collar_lower hZ c0 hc1 hl hR hRl hε hq h1 h2
  obtain ⟨a1, a2, a3⟩ := collar_patch hZ c0 hc1 hl hR hRl hq h1 h2
  set Y := fun p => Z (centreCoord t θ l p)
  have l0 := annulusRadius_pos c0 hc1 q.1
  refine ⟨hq.le, into, Y, a1, EventuallyEq.rfl, low.2, fun n => ?_⟩
  exfalso
  have nb : 𝓝[{p : ℝ × ℝ | Real.artanh c ≤ p.1}] q = 𝓝 q := nhdsWithin_eq_nhds.mpr (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hq) fun p (hp : Real.artanh c < p.1) => hp.le)
  rw [nb] at into
  have dY := (a1.differentiableAt (by norm_num)).hasFDerivAt
  have mn : IsLocalMin (fun p => ‖Y p‖ ^ 2) q := by
    filter_upwards [into] with p hp
    change ‖Y q‖ ^ 2 ≤ ‖Y p‖ ^ 2
    rw [n]
    exact pow_le_pow_left₀ zero_le_one (ext _ hp) 2
  have z := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (mn.hasFDerivAt_eq_zero dY.norm_sq)
  have z' : inner ℝ (Y q) (fderiv ℝ Y q (1, 0)) = 0 := by simpa using z
  have rad := catPos_radial c0 hc1 hq.le
  let A := fderiv ℝ (catPos c) q (1, 0)
  have nA : ‖A‖ = annulusRadius c q.1 := by
    have := catPos_fderiv_norm c q (1, 0)
    norm_num at this
    exact (pow_left_inj₀ (norm_nonneg _) l0.le two_ne_zero).mp this
  have nd : ‖A - fderiv ℝ Y q (1, 0)‖ ≤ 1 / 20 * annulusRadius c q.1 := by
    have := (fderiv ℝ Y q - fderiv ℝ (catPos c) q).le_of_opNorm_le a2 (1, 0)
    rw [norm_sub_rev]
    refine this.trans ?_
    have e : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    rw [e, mul_one]
    exact mul_le_mul_of_nonneg_right hε l0.le
  have np : ‖catPos c q - Y q‖ ≤ 1 / 400 * annulusRadius c q.1 := by
    rw [norm_sub_rev]
    refine a3.trans ?_
    have := mul_le_mul_of_nonneg_right hε l0.le
    linarith
  have lr : annulusRadius c q.1 ≤ ‖catPos c q‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, catPos, annulusPosition, annulusCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq q.2, sq_nonneg (annulusHeight c q.1)]
  have l1 : annulusRadius c q.1 ≤ 101 / 100 := by
    have := norm_sub_norm_le (catPos c q) (Y q)
    linarith
  have split : inner ℝ (catPos c q) A = inner ℝ (catPos c q - Y q) A + inner ℝ (Y q) (A - fderiv ℝ Y q (1, 0)) := by
    rw [inner_sub_left, inner_sub_right, z']; ring
  have e1 := real_inner_le_norm (catPos c q - Y q) A
  have e2 := real_inner_le_norm (Y q) (A - fderiv ℝ Y q (1, 0))
  rw [nA] at e1
  rw [n, one_mul] at e2
  change c ≤ inner ℝ (catPos c q) A at rad
  have e3 := mul_le_mul_of_nonneg_right np l0.le
  nlinarith

/-- **The chart in the collar of a half centre at a point of the edge.** -/
theorem collar_edge_edgeChart {ε c θ R : ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (hZ : ChartPiece (1 / 20) ε (Real.artanh c) c (Real.artanh c) θ c R O Z) (hO : EdgeOrthogonal R Z) (hS : EdgeSmooth R Z) (hc : 1 / 2 ≤ c) (hc1 : c < 1)
    (hR : 0 < R) (hRl : R ≤ c) (hε : ε ≤ 1 / 20) {q : ℝ × ℝ} (hq : q.1 = Real.artanh c) (h1 : 9 / 10 * R ≤ ‖centreCoord (Real.artanh c) θ c q‖) (h2 : ‖centreCoord (Real.artanh c) θ c q‖ < 7 / 4 * R) {M : Set ExteriorAmbient}
    (into : ∀ᶠ p in 𝓝[{p | Real.artanh c ≤ p.1}] q, Z (centreCoord (Real.artanh c) θ c p) ∈ M) :
    EdgeChart M {p | Real.artanh c ≤ p.1} (1, 0) (1 / 2 * annulusRadius c q.1) (fun p => Z (centreCoord (Real.artanh c) θ c p)) q := by
  have c0 : 0 < c := by linarith
  set T := Real.artanh c
  let y := centreCoord T θ c q
  have y0 : y.re = 0 := by change c * (q.1 - T) = 0; rw [hq]; ring
  obtain ⟨n1, D, m, m0, dZ, hD⟩ := hO y y0 (by linarith) h2
  have es : side true = {x : ℂ | 0 ≤ Complex.reCLM x} := rfl
  obtain ⟨E, sE, eE⟩ := half_space_extension (ℓ := Complex.reCLM) (e := (1 : ℂ)) (by simp) (f := Z) (x₀ := y) (by simpa using y0) (by rw [← es]; exact hS y y0 (by linarith) h2)
  have ys : y ∈ side true := by change 0 ≤ y.re; rw [y0]
  let P : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have eP (v : ℝ × ℝ) : P v = Jets.planeC v := rfl
  let g : ℝ × ℝ → ℂ := fun p => y + c • P (p - q)
  have gq : g q = y := by simp [g]
  have dg : HasFDerivAt g (c • P) q := by
    have h := (P.hasFDerivAt.comp q ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const q)).const_smul c |>.const_add y
    rwa [ContinuousLinearMap.comp_id] at h
  have sg : ContDiff ℝ 2 g := contDiff_const.add ((P.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul c)
  have near := centreCoord_eventually (t := T) (l := c) (wrap_small c0 hRl h2)
  have sEg : ContDiffAt ℝ 2 (E ∘ g) q := ContDiffAt.comp q (by rw [gq]; exact sE) sg.contDiffAt
  have eq : (fun p => Z (centreCoord T θ c p)) =ᶠ[𝓝[{p | T ≤ p.1}] q] E ∘ g := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hpT
    have e : centreCoord T θ c p = g p := by rw [hp]; simp only [g, eP]; rfl
    change _ = E (g p)
    rw [← e]
    exact (eE _ (mul_nonneg c0.le (sub_nonneg.mpr hpT))).symm
  have cn : ContinuousAt (fun p => ‖centreCoord T θ c p‖) q :=
    ((show Continuous fun p => ‖g p‖ from sg.continuous.norm).continuousAt).congr (by filter_upwards [near] with p hp; rw [hp]; simp only [g, eP]; rfl)
  refine ⟨hq.ge, into, E ∘ g, sEg, eq, lower_of_interior (g := annulusRadius c) (by unfold annulusRadius; fun_prop) hq.ge sEg eq ?_, fun _ => ⟨c * m, by positivity, ?_⟩⟩
  · filter_upwards [cn.eventually (lt_mem_nhds (show 17 / 20 * R < ‖centreCoord T θ c q‖ by linarith)), cn.eventually (gt_mem_nhds h2)] with p p1 p2 p3
    exact collar_lower hZ c0 hc1 c0 hR hRl hε p3 p1.le p2
  · have d1 : HasFDerivWithinAt Z (fderiv ℝ E y) (side true) y :=
      (sE.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.congr (fun x hx => (eE x hx).symm) (eE y ys).symm
    have ud : UniqueDiffWithinAt ℝ (side true) y := by
      refine uniqueDiffWithinAt_convex (side_convex true) ⟨1, mem_interior.mpr ⟨{x : ℂ | 0 < x.re}, fun x (hx : 0 < x.re) => hx.le, isOpen_lt continuous_const Complex.continuous_re, by simp⟩⟩ (subset_closure ys)
    have e1 : fderiv ℝ E y = D := ud.eq d1 dZ
    have h := HasFDerivAt.comp q (g := E) (f := g) (by rw [gq]; exact (sE.differentiableAt (by norm_num)).hasFDerivAt) dg
    have e2 : (c • P) ((1, 0) : ℝ × ℝ) = c • (1 : ℂ) := by
      change c • P (1, 0) = _
      rw [eP]; congr 1
    rw [h.fderiv]
    change fderiv ℝ E y ((c • P) (1, 0)) = (c * m) • E (g q)
    rw [e2, map_smul, e1, hD, smul_smul, gq, eE y ys]


end Steklov.Realization.Nonlinear
