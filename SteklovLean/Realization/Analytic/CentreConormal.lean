module

public import SteklovLean.Realization.Analytic.CircleTraceMap
public import SteklovLean.Realization.Analytic.CutChartHeight
public import SteklovLean.Realization.Analytic.FullCut

@[expose] public section

/-! **prop:operator, the full cuts against the flat derivative.** `centre_cut_aux`: the auxiliary conormal of a catenoid in the logarithmic polar chart of a cut about any centre. At a full centre of
the doubling the catenoid is far from the sphere, where `Ω = 1`, and the factor `λ(t₀) / λ(t₀ + R cos φ / λ(t₀))` differs from `1` by `C R` in `C^{1,α}` (`exists_full_factor`).
`FullPiece.exists_flat_perturbation`: the derivative along the auxiliary conormal of the surface, multiplied by `R`, minus `∂_ρ u` is a bounded map of norm at most `C (ε + R)`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_653bc60c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The auxiliary conormal of the catenoid** in the chart of a cut about any centre, at any scale `l`: it is conformal, so `con₂ = 0` and `R con₁/Ω = l / (λ Ω)`. -/
theorem centre_cut_aux {c R l : ℝ} (c0 : 0 < c) (c1 : c < 1) (hR : 0 < R) (hl0 : 0 < l) (t₀ θ₀ φ : ℝ) :
    let a := chartEntries (cutChart R fun y => (normalPhase c (centreMark t₀ θ₀ l y)).1) (0, φ)
    R * aux1 a = l * (annulusRadius c (t₀ + R * Real.cos φ / l))⁻¹ * (articleAuxiliaryRadialOmegaAmbient (annulusPosition c (t₀ + R * Real.cos φ / l) (θ₀ + R * Real.sin φ / l)))⁻¹ ∧ aux2 a = 0 := by
  intro a
  set t := t₀ + R * Real.cos φ / l with ht
  set ψ := θ₀ + R * Real.sin φ / l with hψ
  -- the chart as a composition
  let q : ℝ × ℝ → ℝ × ℝ := fun x => (t₀ + R * (Real.exp x.1 * Real.cos x.2) / l, θ₀ + R * (Real.exp x.1 * Real.sin x.2) / l)
  have eq : (cutChart R fun y => (normalPhase c (centreMark t₀ θ₀ l y)).1) = fun x => annulusPosition c (q x).1 (q x).2 := by
    funext x
    have e : (R : ℂ) * Complex.exp (Jets.planeC x) = ((R * (Real.exp x.1 * Real.cos x.2) : ℝ) : ℂ) + ((R * (Real.exp x.1 * Real.sin x.2) : ℝ) : ℂ) * Complex.I := by
      rw [Jets.planeC_apply, Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.exp_mul_I]
      push_cast
      ring
    change annulusPosition c (centreMark t₀ θ₀ l _).1 (centreMark t₀ θ₀ l _).2 = _
    rw [centreMark, e, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  have q0 : q (0, φ) = (t, ψ) := by simp [q, ht, hψ]
  have cp : ContDiff ℝ ∞ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  have cq : ContDiff ℝ ∞ q := by
    simp only [q]
    fun_prop
  have dp := (cp.differentiable (by simp) (t, ψ)).hasFDerivAt
  have dY := ((cp.comp cq).differentiable (by simp) (0, φ)).hasFDerivAt
  have p1 : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) (t, ψ) (1, 0) = annulusTimeVector c t ψ := by
    have l : HasDerivAt (fun u : ℝ => (u, ψ)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t ψ)
    have e := dp.comp_hasDerivAt t l
    exact e.unique (annulus_time_derivative c t ψ)
  have p2 : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) (t, ψ) (0, 1) = annulusAngleVector c t ψ :=
    (dp.comp_hasDerivAt ψ ((hasDerivAt_const ψ t).prodMk (hasDerivAt_id ψ))).unique (annulus_angle_derivative c t ψ)
  have pl (A B : ℝ) : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) (t, ψ) (A, B) = A • annulusTimeVector c t ψ + B • annulusAngleVector c t ψ := by
    rw [← p1, ← p2, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have dq : HasFDerivAt (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) (fderiv ℝ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) (t, ψ)) (q (0, φ)) := by
    rw [q0]
    exact dp
  set k := R / l with hk
  have k0 : 0 < k := by positivity
  have y1 : fderiv ℝ ((fun x : ℝ × ℝ => annulusPosition c x.1 x.2) ∘ q) (0, φ) (1, 0) = (k * Real.cos φ) • annulusTimeVector c t ψ + (k * Real.sin φ) • annulusAngleVector c t ψ := by
    have l : HasDerivAt (fun ρ : ℝ => q (ρ, φ)) (k * Real.cos φ, k * Real.sin φ) 0 := by
      have e1 := (((Real.hasDerivAt_exp 0).mul_const (Real.cos φ)).const_mul R).div_const l |>.const_add t₀
      have e2 := (((Real.hasDerivAt_exp 0).mul_const (Real.sin φ)).const_mul R).div_const l |>.const_add θ₀
      refine (e1.prodMk e2).congr_deriv ?_
      rw [Real.exp_zero, hk]
      ext <;> dsimp only <;> ring
    rw [← pl]
    have l' : HasDerivAt (fun ρ : ℝ => (ρ, φ)) ((1 : ℝ), (0 : ℝ)) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) φ)
    have e1 := dY.comp_hasDerivAt (0 : ℝ) l'
    have e2 := dq.comp_hasDerivAt (0 : ℝ) l
    exact e1.unique e2
  have y2 : fderiv ℝ ((fun x : ℝ × ℝ => annulusPosition c x.1 x.2) ∘ q) (0, φ) (0, 1) = (-(k * Real.sin φ)) • annulusTimeVector c t ψ + (k * Real.cos φ) • annulusAngleVector c t ψ := by
    have l : HasDerivAt (fun s : ℝ => q (0, s)) (-(k * Real.sin φ), k * Real.cos φ) φ := by
      have e1 := (((Real.hasDerivAt_cos φ).const_mul (Real.exp 0)).const_mul R).div_const l |>.const_add t₀
      have e2 := (((Real.hasDerivAt_sin φ).const_mul (Real.exp 0)).const_mul R).div_const l |>.const_add θ₀
      refine (e1.prodMk e2).congr_deriv ?_
      rw [Real.exp_zero, hk]
      ext <;> dsimp only <;> ring
    rw [← pl]
    have l' : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) φ := (hasDerivAt_const φ (0 : ℝ)).prodMk (hasDerivAt_id φ)
    have e1 := dY.comp_hasDerivAt φ l'
    have e2 := dq.comp_hasDerivAt φ l
    exact e1.unique e2
  -- the metric
  have ip (x y : ExteriorAmbient) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  set ell := annulusRadius c t with hl
  have l0 : 0 < ell := annulusRadius_pos c0 c1 t
  have m1 := annulus_time_metric c0 c1 t ψ
  have m2 := annulus_angle_metric c0 c1 t ψ
  have m3 := annulus_metric_orthogonal c0 c1 t ψ
  have m4 : inner ℝ (annulusAngleVector c t ψ) (annulusTimeVector c t ψ) = 0 := by rw [real_inner_comm]; exact m3
  have cs := Real.cos_sq_add_sin_sq φ
  have ae0 (i : Fin 3) : a (.inl (i, 0)) = ((k * Real.cos φ) • annulusTimeVector c t ψ + (k * Real.sin φ) • annulusAngleVector c t ψ) i := by
    rw [← y1]
    change (fderiv ℝ (cutChart R _) (0, φ) (1, 0)) i = _
    rw [eq]
    rfl
  have ae1 (i : Fin 3) : a (.inl (i, 1)) = ((-(k * Real.sin φ)) • annulusTimeVector c t ψ + (k * Real.cos φ) • annulusAngleVector c t ψ) i := by
    rw [← y2]
    change (fderiv ℝ (cutChart R _) (0, φ) (0, 1)) i = _
    rw [eq]
    rfl
  have d00 : dot a 0 0 = (k * ell) ^ 2 := by
    simp only [dot, ae0]
    rw [← ip, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, m1, m2, m3, m4]
    linear_combination k ^ 2 * ell ^ 2 * cs
  have d11 : dot a 1 1 = (k * ell) ^ 2 := by
    simp only [dot, ae1]
    rw [← ip, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, m1, m2, m3, m4]
    linear_combination k ^ 2 * ell ^ 2 * cs
  have d01 : dot a 0 1 = 0 := by
    simp only [dot, ae0, ae1]
    rw [← ip, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, m1, m2, m3, m4]
    ring
  have kl : 0 < k * ell := by positivity
  have hi : i11 a = ((k * ell)⁻¹) ^ 2 := by
    simp only [i11, gdet, d00, d11, d01]
    field_simp
    ring
  have hi2 : i12 a = 0 := by simp only [i12, d01]; ring
  have hc : con1 a = (k * ell)⁻¹ := by rw [con1, hi, Real.sqrt_sq (inv_nonneg.mpr kl.le)]
  have hw : a (.inr 0) = articleAuxiliaryRadialOmegaAmbient (annulusPosition c t ψ) := by
    have h2 : a (.inr 0) = articleAuxiliaryRadialOmegaAmbient (cutChart R (fun y => (normalPhase c (centreMark t₀ θ₀ l y)).1) (0, φ)) := by
      simp [a, chartEntries, entries, scalarJet, jetOf, scalarEmb]
    rw [h2, eq]
    dsimp only
    rw [q0]
  constructor
  · rw [aux1, hc, hw, hk, mul_inv, inv_div]
    field_simp
  · rw [aux2, con2, hi2]
    ring

/-- **The factor at a full centre is close to `1`** in `C^{1,α}` of the circle. -/
theorem exists_full_factor {c R t₀ θ₀ : ℝ} (c0 : 0 < c) (c1 : c < 1) (hR : 0 < R) (hl : 12 ≤ annulusRadius c t₀) (hRl : 4 * R ≤ annulusRadius c t₀) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    ∃ F : ℝ → ℝ, HB1 univ α (24 * R) F ∧ ∀ φ, let a := chartEntries (cutChart R fun y => (normalPhase c (centreMark t₀ θ₀ (annulusRadius c t₀) y)).1) (0, φ)
      R * aux1 a = 1 + F φ ∧ R * aux2 a = 0 := by
  set l := annulusRadius c t₀ with el
  have l0 : 0 < l := by linarith
  set r := R / l with hr
  have r0 : 0 < r := by positivity
  have r4 : r ≤ 1 / 4 := by rw [hr, div_le_iff₀ l0]; linarith
  have rR : r ≤ R := by rw [hr]; exact div_le_self hR.le (by linarith)
  let g : ℝ → ℝ := fun s => l * (annulusRadius c (t₀ + s))⁻¹
  let h : ℝ → ℝ := fun s => Real.sinh (t₀ + s) / Real.cosh (t₀ + s)
  have gp (s : ℝ) : 0 < g s := mul_pos l0 (inv_pos.mpr (annulusRadius_pos c0 c1 _))
  have g2 (s : ℝ) (hs : |s| ≤ 1 / 2) : g s ≤ 2 := by
    have := annulusRadius_half_le c0 c1 t₀ s hs
    change l * (annulusRadius c (t₀ + s))⁻¹ ≤ 2
    rw [← div_eq_mul_inv, div_le_iff₀ (annulusRadius_pos c0 c1 _)]
    linarith
  have h1 (s : ℝ) : |h s| ≤ 1 := by
    change |Real.sinh (t₀ + s) / Real.cosh (t₀ + s)| ≤ 1
    rw [← Real.tanh_eq_sinh_div_cosh]
    exact (Real.abs_tanh_lt_one _).le
  have dg (s : ℝ) : HasDerivAt g (-(g s * h s)) s := by
    have e := ((annulusRadius_derivative c (t₀ + s)).comp_const_add t₀ s).inv (annulusRadius_pos c0 c1 _).ne' |>.const_mul l
    refine e.congr_deriv ?_
    have k0 := (neckScale_pos c0 c1).ne'
    have k1 := (Real.cosh_pos (t₀ + s)).ne'
    simp only [g, h, annulusRadius]
    field_simp
  have dh (s : ℝ) : HasDerivAt h (1 - h s ^ 2) s := by
    have e := ((Real.hasDerivAt_sinh (t₀ + s)).comp_const_add t₀ s).div ((Real.hasDerivAt_cosh (t₀ + s)).comp_const_add t₀ s) (Real.cosh_pos _).ne'
    refine e.congr_deriv ?_
    have k1 := (Real.cosh_pos (t₀ + s)).ne'
    simp only [h]
    field_simp
  have dg2 (s : ℝ) : HasDerivAt (fun s => -(g s * h s)) (g s * (2 * h s ^ 2 - 1)) s := ((dg s).mul (dh s)).neg.congr_deriv (by ring)
  have b1 (s : ℝ) (hs : |s| ≤ 1 / 2) : |-(g s * h s)| ≤ 2 := by
    rw [abs_neg, abs_mul, abs_of_pos (gp s)]
    exact (mul_le_mul (g2 s hs) (h1 s) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have b2 (s : ℝ) (hs : |s| ≤ 1 / 2) : |g s * (2 * h s ^ 2 - 1)| ≤ 2 := by
    have q := sq_le_one_iff_abs_le_one (h s) |>.mpr (h1 s)
    rw [abs_mul, abs_of_pos (gp s)]
    exact (mul_le_mul (g2 s hs) (abs_le.mpr ⟨by linarith [sq_nonneg (h s)], by linarith⟩ : |2 * h s ^ 2 - 1| ≤ 1) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have g0 : g 0 = 1 := by simp only [g, add_zero]; exact mul_inv_cancel₀ l0.ne'
  have small (φ : ℝ) : |r * Real.cos φ| ≤ r := by rw [abs_mul, abs_of_pos r0]; exact mul_le_of_le_one_right r0.le (Real.abs_cos_le_one φ)
  have small' (φ : ℝ) : |r * -Real.sin φ| ≤ r := by rw [abs_mul, abs_of_pos r0, abs_neg]; exact mul_le_of_le_one_right r0.le (Real.abs_sin_le_one φ)
  let F : ℝ → ℝ := fun φ => g (r * Real.cos φ) - 1
  let F' : ℝ → ℝ := fun φ => -(g (r * Real.cos φ) * h (r * Real.cos φ)) * (r * -Real.sin φ)
  let F'' : ℝ → ℝ := fun φ => g (r * Real.cos φ) * (2 * h (r * Real.cos φ) ^ 2 - 1) * (r * -Real.sin φ) * (r * -Real.sin φ) + -(g (r * Real.cos φ) * h (r * Real.cos φ)) * (r * -Real.cos φ)
  have d1 (φ : ℝ) : HasDerivAt F (F' φ) φ := ((dg _).comp φ ((Real.hasDerivAt_cos φ).const_mul r)).sub_const _
  have d2 (φ : ℝ) : HasDerivAt F' (F'' φ) φ := ((dg2 _).comp φ ((Real.hasDerivAt_cos φ).const_mul r)).mul ((Real.hasDerivAt_sin φ).neg.const_mul r)
  have half (φ : ℝ) : |r * Real.cos φ| ≤ 1 / 2 := (small φ).trans (by linarith)
  have f0 (φ : ℝ) : |F φ| ≤ 4 * r := by
    have e := (convex_Icc (-(1 / 2) : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (dg s).hasDerivWithinAt) (fun s hs => b1 s (abs_le.mpr hs)) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
      (abs_le.mp (half φ))
    rw [g0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at e
    exact e.trans (by linarith [small φ])
  have f1 (φ : ℝ) : |F' φ| ≤ 4 * r := by
    simp only [F']
    rw [abs_mul]
    exact (mul_le_mul (b1 _ (half φ)) (small' φ) (abs_nonneg _) (by norm_num)).trans (by linarith)
  have f2 (φ : ℝ) : |F'' φ| ≤ 4 * r := by
    have a1 : |g (r * Real.cos φ) * (2 * h (r * Real.cos φ) ^ 2 - 1) * (r * -Real.sin φ) * (r * -Real.sin φ)| ≤ 2 * r * r := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (b2 _ (half φ)) (small' φ) (abs_nonneg _) (by norm_num)) (small' φ) (abs_nonneg _) (by positivity)
    have a2 : |-(g (r * Real.cos φ) * h (r * Real.cos φ)) * (r * -Real.cos φ)| ≤ 2 * r := by
      rw [abs_mul]
      refine mul_le_mul (b1 _ (half φ)) ?_ (abs_nonneg _) (by norm_num)
      rw [mul_neg, abs_neg]
      exact small φ
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have lip {f f' : ℝ → ℝ} (d : ∀ φ, HasDerivAt f (f' φ) φ) (k0 : ∀ φ, |f φ| ≤ 4 * r) (k1 : ∀ φ, |f' φ| ≤ 4 * r) : HB univ (hd α) (24 * R) f := by
    refine ⟨fun φ _ => (k0 φ).trans (by linarith), fun x _ y _ => ?_⟩
    have e (x y : ℝ) : ‖f x - f y‖ ≤ 4 * r * dist x y :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (d s).hasDerivWithinAt) (fun s _ => k1 s) (mem_univ y) (mem_univ x)
    have := normed_bounded_lipschitz_holder hα1 f (by positivity) (by positivity) k0 e x y
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hd_nonneg _ _ _))
  refine ⟨F, ⟨lip d1 f0 f1, F', fun φ _ => (d1 φ).hasDerivWithinAt, lip d2 f1 f2⟩, fun φ => ?_⟩
  obtain ⟨k1, k2⟩ := centre_cut_aux c0 c1 hR l0 t₀ θ₀ φ
  dsimp only at k1 k2 ⊢
  have e : R * Real.cos φ / l = r * Real.cos φ := by rw [hr]; ring
  have far : 3 ≤ ‖annulusPosition c (t₀ + r * Real.cos φ) (θ₀ + R * Real.sin φ / l)‖ := by
    have q1 := annulusRadius_half_le c0 c1 t₀ _ (half φ)
    have q2 := annulusPosition_norm_sq c c0 c1 (t₀ + r * Real.cos φ) (θ₀ + R * Real.sin φ / l)
    have q3 : annulusRadius c (t₀ + r * Real.cos φ) ^ 2 ≤ ‖annulusPosition c (t₀ + r * Real.cos φ) (θ₀ + R * Real.sin φ / l)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [annulusPosition, annulusCoordinates, Real.norm_eq_abs, sq_abs]
      change _ ≤ (annulusRadius c _ * Real.cos _) ^ 2 + (annulusRadius c _ * Real.sin _) ^ 2 + (annulusHeight c _) ^ 2
      nlinarith [Real.cos_sq_add_sin_sq (θ₀ + R * Real.sin φ / l), sq_nonneg (annulusHeight c (t₀ + r * Real.cos φ))]
    have q4 := (sq_le_sq₀ (annulusRadius_pos c0 c1 _).le (norm_nonneg _)).mp q3
    linarith
  have om := articleOmega_far far
  rw [articleOmega_eq_auxiliary] at om
  rw [k1, k2, e, om, inv_one, mul_one]
  exact ⟨by simp only [F, g]; ring, mul_zero _⟩

/-- **The flat coordinates agree** at any centre. -/
theorem ray_eq_centreMark (l t₀ θ₀ x r : ℝ) :
    filledPhysicalRadialCurve l (t₀, θ₀) (x : AddCircle (2 * Real.pi)) r = centreMark t₀ θ₀ l ((r : ℂ) * Complex.exp (Jets.planeC (0, x))) := by
  change (t₀ + r * 1 * circleCosine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / _, θ₀ + r * 1 * circleSine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / _) = _
  rw [circleFirstCosine_real, circleFirstSine_real]
  have e : (r : ℂ) * Complex.exp (Jets.planeC (0, x)) = ((r * Real.cos x : ℝ) : ℂ) + ((r * Real.sin x : ℝ) : ℂ) * Complex.I := by
    rw [Jets.planeC_apply, Complex.mk_eq_add_mul_I]
    push_cast
    rw [zero_add, Complex.exp_mul_I]
    ring
  rw [e, centreMark, re_ofReal_add_mul_I, im_ofReal_add_mul_I, mul_one]

/-- A height in the logarithmic polar chart of a cut about any centre. -/
def centreHeight (t₀ θ₀ l R : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := u (centreMark t₀ θ₀ l ((R : ℂ) * Complex.exp (Jets.planeC x)))

section
variable {T : ReferenceSheet} {R : ℝ} {α : ℝ≥0} {u : ℝ × ℝ → ℝ} {Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j} {W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j}

/-- **The derivative trace at a full cut is `-∂_ρ u`.** -/
theorem ReferenceSheet.HasTraces.full_radial (h : T.HasTraces R u Y W) (hR : 0 < R) (j : Fin T.γ) (x : ℝ) :
    HasDerivWithinAt (fun ρ => centreHeight (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R u (ρ, x)) (-Holder.values (fullDerivativeAt j W).val.1 (x : AddCircle (2 * Real.pi))) (Ici 0) 0 := by
  have h1 := (h.differentiable (.inl j) (x : AddCircle (2 * Real.pi))).hasDerivWithinAt
  have h2 : -R * derivWithin (fun r => u (filledPhysicalRadialCurve (filledDoublingScale T.d (T.tF j).val) ((T.tF j).val, T.θF j) (x : AddCircle (2 * Real.pi)) r)) (Ici R) R =
      Holder.values (fullDerivativeAt j W).val.1 (x : AddCircle (2 * Real.pi)) := h.normal (.inl j) (x : AddCircle (2 * Real.pi))
  have h3 : HasDerivWithinAt (fun r => u (filledPhysicalRadialCurve (filledDoublingScale T.d (T.tF j).val) ((T.tF j).val, T.θF j) (x : AddCircle (2 * Real.pi)) r))
      (derivWithin (fun r => u (filledPhysicalRadialCurve (filledDoublingScale T.d (T.tF j).val) ((T.tF j).val, T.θF j) (x : AddCircle (2 * Real.pi)) r)) (Ici R) R) (Ici R) (R * Real.exp 0) := by
    rw [Real.exp_zero, mul_one]
    exact h1
  have h4 : HasDerivWithinAt (fun ρ => R * Real.exp ρ) (R * Real.exp 0) (Ici 0) 0 := ((Real.hasDerivAt_exp 0).const_mul R).hasDerivWithinAt
  have h5 := h3.comp (0 : ℝ) h4 fun ρ (hρ : 0 ≤ ρ) => (le_mul_of_one_le_right hR.le (Real.one_le_exp hρ) : R ≤ R * Real.exp ρ)
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_) ?_
  · rw [← h2, Real.exp_zero]
    ring
  all_goals
    change u _ = u _
    rw [polar_scale, ← ray_eq_centreMark]

/-- **The value trace at a full cut** and its derivative. -/
theorem ReferenceSheet.HasTraces.full_angular (h : T.HasTraces R u Y W) (j : Fin T.γ) (x : ℝ) :
    HasDerivAt (fun φ => centreHeight (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R u (0, φ)) ((fullValueAt j Y).val.2.1 (x : AddCircle (2 * Real.pi))) x := by
  have key (φ : ℝ) : centreHeight (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R u (0, φ) = (fullValueAt j Y).val.1 (φ : AddCircle (2 * Real.pi)) := by
    have h1 : u (filledPhysicalRadialCurve (filledDoublingScale T.d (T.tF j).val) ((T.tF j).val, T.θF j) (φ : AddCircle (2 * Real.pi)) R) = (fullValueAt j Y).val.1 (φ : AddCircle (2 * Real.pi)) :=
      h.values (.inl j) (φ : AddCircle (2 * Real.pi))
    rw [ray_eq_centreMark] at h1
    exact h1
  rw [show (fun φ => centreHeight (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R u (0, φ)) = fun φ : ℝ => (fullValueAt j Y).val.1 (φ : AddCircle (2 * Real.pi)) from funext key]
  exact circleC2Jet_first_hasDerivAt (fullValueAt j Y) x
end

/-- **The auxiliary conormal of the surface against the flat derivative of the reference operator, at a full cut.** The centre is at a point where the catenoid has radius at least `12`, as for the
full centres of the doubling. `p` and `q` are the derivatives `∂_ρ u` and `∂_φ u` at the point `x` of the cut. No normalizing constant is needed, since `Ω = 1` there. -/
theorem FullPiece.exists_flat_perturbation : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (σ ε : ℝ) (H : SheetHeightData), 0 < (H.α : ℝ) → (H.α : ℝ) ≤ 1 → ∀ K : ℝ, (∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val) →
    SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K → ∀ (j : Fin H.T.γ) (Z : ℂ → ExteriorAmbient), σ ≤ 1 / 5 → 0 ≤ ε → ε ≤ ε₀ →
      let l := filledDoublingScale H.T.d (H.T.tF j).val
      12 ≤ l → 4 * H.R ≤ l → FullPiece σ ε (filledDoublingC H.T.d) (H.T.tF j).val (H.T.θF j) l H.R Z →
      ∃ L : H.Space →L[ℝ] CircleC1Jet H.α, (∀ (v : H.Space) (x p q : ℝ),
          HasDerivWithinAt (fun ρ => centreHeight (H.T.tF j).val (H.T.θF j) l H.R (H.toFun v) (ρ, x)) p (Ici 0) 0 →
          HasDerivAt (fun φ => centreHeight (H.T.tF j).val (H.T.θF j) l H.R (H.toFun v) (0, φ)) q x →
          values (L v).val.1 (x : AddCircle (2 * Real.pi)) = H.R * (aux1 (chartEntries (cutChart H.R Z) (0, x)) * p + aux2 (chartEntries (cutChart H.R Z) (0, x)) * q) - p) ∧
        ‖L‖ ≤ C * (ε + H.R) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := full_cut_coefficients
  refine ⟨ε₀, 48 * (C + 24) * 3, h0, by positivity, ?_⟩
  intro σ ε H hα hα1 K hfar hr j Z hσ hε hε0 l hl hRl hZ
  have R0 := H.pos
  have c0 : 0 < filledDoublingC H.T.d := by linarith [filledDoublingC_lower H.T.le_half]
  have c1 : filledDoublingC H.T.d < 1 := lt_of_le_of_lt (filledDoublingC_upper H.T.pole.le) (by norm_num)
  obtain ⟨m1, m2⟩ := main σ ε _ (H.T.tF j).val (H.T.θF j) H.R Z hσ c0 c1 R0 hRl (hfar j) hε hε0 hZ H.α hα.le hα1
  obtain ⟨F, hF, eF⟩ := exists_full_factor (θ₀ := H.T.θF j) c0 c1 R0 hl hRl hα1
  dsimp only at m1 m2 eF
  have z := cutChart_aux_periodic H.R Z
  have b1 : C * ε + 24 * H.R ≤ (C + 24) * (ε + H.R) := by nlinarith [mul_nonneg hC R0.le]
  have b2 : C * ε ≤ (C + 24) * (ε + H.R) := by nlinarith [mul_nonneg hC R0.le]
  have k1 : HB1 univ H.α ((C + 24) * (ε + H.R)) fun φ => 1 - H.R * aux1 (chartEntries (cutChart H.R Z) (0, φ)) :=
    ((m1.add hF.neg).mono' b1).congr_on fun φ _ => by rw [(eF φ).1]; ring
  have k2 : HB1 univ H.α ((C + 24) * (ε + H.R)) fun φ => -(H.R * aux2 (chartEntries (cutChart H.R Z) (0, φ))) :=
    (m2.mono' b2).congr_on fun φ _ => by rw [(eF φ).2]; ring
  obtain ⟨P, Q, hP, hQ, hh⟩ := H.exists_full_trace_maps hα hα1 hfar hr j
  obtain ⟨P', Q', h'⟩ := H.exists_trace_maps hα hα1 hfar hr
  obtain ⟨L, l1, l2⟩ := exists_circle_trace_product hα hα1 (by norm_num : (0 : ℝ) ≤ 3) P Q hP hQ k1 k2 (fun φ => congrArg (fun a => 1 - H.R * a) (z.1 φ)) fun φ => congrArg (fun a => -(H.R * a)) (z.2 φ)
  refine ⟨L, fun v x p q hp hq => ?_, l2.trans_eq (by ring)⟩
  have tr := (h' v).1
  have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hp (tr.full_radial R0 j x)
  have e2 := hq.unique (tr.full_angular j x)
  rw [(hh v _ _ tr).2] at e1
  rw [(hh v _ _ tr).1] at e2
  rw [l1 v x, e1, e2]
  ring


end Steklov.Realization.Analytic
