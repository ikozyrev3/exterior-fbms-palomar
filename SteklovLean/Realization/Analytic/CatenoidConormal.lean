module

public import SteklovLean.Realization.Analytic.CatenoidChartOperator
public import SteklovLean.Realization.Analytic.CutChartHeight
public import SteklovLean.Realization.Analytic.CutEnds
public import SteklovLean.Realization.Analytic.CutTraceMap

@[expose] public section

/-! **prop:operator, the auxiliary conormal of the critical catenoid at a half cut.** The chart of the catenoid is conformal, so in the logarithmic polar coordinates of the cut the conormal is a multiple
of `∂_ρ`: `R con₁/Ω = Φ(T₀ + R cos φ / c)` with `Φ = c / (λ Ω)`, and `con₂ = 0` (`catenoid_cut_aux`). At the flat side `Φ = 1` and `Φ' = 0`, because the catenoid meets the sphere orthogonally. Hence
the factor differs from `1` by an element of `T¹` of size `C R` (`exists_catenoid_factor`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_9747a0a4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- **Functions of `R cos φ`**: a smooth function with zero derivative at `0` gives elements of `T¹` of size `C R`. -/
theorem exists_inT1_cos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : deriv g 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) ≤ 1 →
    InT1 α (C * R) fun φ => g (R * Real.cos φ) - g 0 := by
  have g1 := (contDiff_infty_iff_deriv.mp hg)
  have g2 := (contDiff_infty_iff_deriv.mp g1.2)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) g1.2.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) g2.2.continuous.continuousOn
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have M₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 z)
  have M₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 z)
  refine ⟨4 * (M₁ + M₂), by positivity, fun R hR hR1 α hα hα1 => ?_⟩
  have co (φ) (hφ : φ ∈ HalfAngle) : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ
  have mem (φ) (hφ : φ ∈ HalfAngle) : R * Real.cos φ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hR.le (co φ hφ), mul_le_one₀ hR1 (co φ hφ) (Real.cos_le_one φ)⟩
  have B0 : 0 ≤ (M₁ + M₂) * R := by positivity
  have d1 (φ : ℝ) : HasDerivAt (fun φ => g (R * Real.cos φ) - g 0) (deriv g (R * Real.cos φ) * (R * -Real.sin φ)) φ :=
    ((g1.1 _).hasDerivAt.comp φ ((Real.hasDerivAt_cos φ).const_mul R)).sub_const _
  have d2 (φ : ℝ) : HasDerivAt (fun φ => deriv g (R * Real.cos φ) * (R * -Real.sin φ))
      (deriv (deriv g) (R * Real.cos φ) * (R * -Real.sin φ) * (R * -Real.sin φ) + deriv g (R * Real.cos φ) * (R * -Real.cos φ)) φ :=
    ((g2.1 _).hasDerivAt.comp φ ((Real.hasDerivAt_cos φ).const_mul R)).mul ((Real.hasDerivAt_sin φ).neg.const_mul R)
  have s1 (φ : ℝ) : |R * -Real.sin φ| ≤ R := by
    rw [abs_mul, abs_neg, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_sin_le_one φ)
  have s2 (φ : ℝ) : |R * -Real.cos φ| ≤ R := by
    rw [abs_mul, abs_neg, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_cos_le_one φ)
  have b0 (φ) (hφ : φ ∈ HalfAngle) : |g (R * Real.cos φ) - g 0| ≤ (M₁ + M₂) * R := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (fun x _ => g1.1 x) hM₁ z (mem φ hφ)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mem φ hφ).1] at h
    refine h.trans (mul_le_mul (by linarith) (mul_le_of_le_one_right hR.le (Real.cos_le_one φ)) (mem φ hφ).1 (by positivity))
  have b1 (φ) (hφ : φ ∈ HalfAngle) : |deriv g (R * Real.cos φ) * (R * -Real.sin φ)| ≤ (M₁ + M₂) * R := by
    rw [abs_mul]
    exact mul_le_mul ((hM₁ _ (mem φ hφ)).trans (by linarith)) (s1 φ) (abs_nonneg _) (by positivity)
  have b2 (φ) (hφ : φ ∈ HalfAngle) : |deriv (deriv g) (R * Real.cos φ) * (R * -Real.sin φ) * (R * -Real.sin φ) + deriv g (R * Real.cos φ) * (R * -Real.cos φ)| ≤ (M₁ + M₂) * R := by
    have h1 : |deriv (deriv g) (R * Real.cos φ) * (R * -Real.sin φ) * (R * -Real.sin φ)| ≤ M₂ * R := by
      rw [abs_mul, abs_mul, mul_assoc]
      refine mul_le_mul (hM₂ _ (mem φ hφ)) ?_ (by positivity) M₂0
      exact (mul_le_mul (s1 φ) (s1 φ) (abs_nonneg _) hR.le).trans (mul_le_of_le_one_right hR.le hR1)
    have h2 : |deriv g (R * Real.cos φ) * (R * -Real.cos φ)| ≤ M₁ * R := by
      rw [abs_mul]
      exact mul_le_mul (hM₁ _ (mem φ hφ)) (s2 φ) (abs_nonneg _) M₁0
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [mul_assoc 4]
  exact ⟨_, fun t _ => (d1 t).hasDerivWithinAt, HB_of_deriv hα hα1 B0 (fun t _ => (d1 t).hasDerivWithinAt) b0 b1, HB_of_deriv hα hα1 B0 (fun t _ => (d2 t).hasDerivWithinAt) b1 b2,
    by simp [h0], by simp [h0]⟩

/-- `Φ = c / (λ Ω)` for the critical catenoid `c = 4/5`. -/
def catenoidFactor (t : ℝ) : ℝ := 4 / 5 * Real.exp (filledDoublingGlobalLogWeight (-(7 / 25)) t) * (annulusRadius (4 / 5) t)⁻¹

theorem annulusRadius_stacking_pos (t : ℝ) : 0 < annulusRadius (4 / 5) t := annulusRadius_pos (by norm_num) (by norm_num) t

theorem contDiff_catenoidFactor : ContDiff ℝ ∞ catenoidFactor := by
  have h1 := contDiff_filledDoublingGlobalLogWeight filledRange_stacking (by norm_num)
  have h2 : ContDiff ℝ ∞ (annulusRadius (4 / 5)) := contDiff_const.mul Real.contDiff_cosh
  exact (contDiff_const.mul h1.exp).mul (h2.inv fun t => (annulusRadius_stacking_pos t).ne')

theorem filledDoublingA_stacking : filledDoublingA (-(7 / 25)) = T₀ := by rw [filledDoublingA, filledDoublingC_stacking]

theorem annulusRadius_side : annulusRadius (4 / 5) T₀ = 4 / 5 := by
  have h := filledDoublingScale_side filledRange_stacking (by norm_num)
  rw [filledDoublingA_stacking, filledDoublingC_stacking] at h
  rw [filledDoublingScale, filledDoublingC_stacking] at h
  exact h

/-- **The free boundary condition for the factor**: `Φ = 1` and `Φ' = 0` at the flat side. -/
theorem catenoidFactor_side : catenoidFactor T₀ = 1 ∧ deriv catenoidFactor T₀ = 0 := by
  have hd : (-(7 / 25) : ℝ) ≤ 1 / 2 := by norm_num
  have eL (t : ℝ) : filledDoublingArticleOmega (-(7 / 25)) (t, 0) = Real.exp (-filledDoublingGlobalLogWeight (-(7 / 25)) t) :=
    filledDoublingArticleOmega_eq_exp_globalLogWeight filledRange_stacking hd (t, 0)
  have o1 := filledDoublingArticleOmega_boundary filledRange_stacking hd 0
  have o2 := filledDoublingArticleOmega_boundary_hasDerivAt filledRange_stacking hd 0
  rw [filledDoublingA_stacking] at o1 o2
  rw [filledDoublingC_stacking] at o2
  have L0 : filledDoublingGlobalLogWeight (-(7 / 25)) T₀ = 0 := by
    rw [eL] at o1
    have := Real.exp_eq_one_iff _ |>.mp o1
    linarith
  have dL := ((contDiff_filledDoublingGlobalLogWeight filledRange_stacking hd).differentiable (by simp) T₀).hasDerivAt
  have dL' : deriv (filledDoublingGlobalLogWeight (-(7 / 25))) T₀ = 4 / 5 := by
    have h1 := dL.neg.exp
    have h2 : (fun t => filledDoublingArticleOmega (-(7 / 25)) (t, 0)) = fun t => Real.exp ((-filledDoublingGlobalLogWeight (-(7 / 25))) t) := funext eL
    rw [h2] at o2
    have h3 := h1.unique o2
    simp only [Pi.neg_apply, L0, neg_zero, Real.exp_zero, one_mul] at h3
    linarith
  have dr := annulusRadius_derivative (4 / 5) T₀
  have sh : neckScale (4 / 5) * Real.sinh T₀ = 16 / 25 := by
    have h1 : Real.sinh T₀ = 4 / 5 * Real.cosh T₀ := by
      have h := Real.tanh_artanh (x := 4 / 5) (by constructor <;> norm_num)
      rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos _).ne'] at h
      exact h
    have h2 : neckScale (4 / 5) * Real.cosh T₀ = 4 / 5 := annulusRadius_side
    rw [h1]
    linear_combination (4 / 5 : ℝ) * h2
  constructor
  · rw [catenoidFactor, L0, annulusRadius_side, Real.exp_zero]
    norm_num
  · have h := ((dL.exp).const_mul (4 / 5)).mul (dr.inv (annulusRadius_stacking_pos _).ne')
    refine (h.deriv).trans ?_
    rw [dL', L0, sh, annulusRadius_side, Real.exp_zero]
    norm_num [annulusRadius_side]

/-- **The auxiliary conormal of the catenoid** in the chart of the cut. -/
theorem catenoid_cut_aux {R : ℝ} (hR : 0 < R) (θ φ : ℝ) :
    let a := chartEntries (cutChart R fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1) (0, φ)
    R * aux1 a = catenoidFactor (T₀ + R * Real.cos φ / (4 / 5)) ∧ aux2 a = 0 := by
  intro a
  have c0 : (0 : ℝ) < 4 / 5 := by norm_num
  have c1 : (4 / 5 : ℝ) < 1 := by norm_num
  set t := T₀ + R * Real.cos φ / (4 / 5) with ht
  set ψ := θ + R * Real.sin φ / (4 / 5) with hψ
  -- the chart as a composition
  let q : ℝ × ℝ → ℝ × ℝ := fun x => (T₀ + R * (Real.exp x.1 * Real.cos x.2) / (4 / 5), θ + R * (Real.exp x.1 * Real.sin x.2) / (4 / 5))
  have eq : (cutChart R fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1) = fun x => annulusPosition (4 / 5) (q x).1 (q x).2 := by
    funext x
    have e : (R : ℂ) * Complex.exp (Jets.planeC x) = ((R * (Real.exp x.1 * Real.cos x.2) : ℝ) : ℂ) + ((R * (Real.exp x.1 * Real.sin x.2) : ℝ) : ℂ) * Complex.I := by
      rw [Jets.planeC_apply, Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.exp_mul_I]
      push_cast
      ring
    change annulusPosition (4 / 5) (markPoint (4 / 5) θ _).1 (markPoint (4 / 5) θ _).2 = _
    rw [markPoint, e, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  have q0 : q (0, φ) = (t, ψ) := by simp [q, ht, hψ]
  have cp : ContDiff ℝ ∞ (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  have cq : ContDiff ℝ ∞ q := by
    simp only [q]
    fun_prop
  have dp := (cp.differentiable (by simp) (t, ψ)).hasFDerivAt
  have dY := ((cp.comp cq).differentiable (by simp) (0, φ)).hasFDerivAt
  have p1 : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) (t, ψ) (1, 0) = annulusTimeVector (4 / 5) t ψ :=
    (dp.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t ψ))).unique (annulus_time_derivative (4 / 5) t ψ)
  have p2 : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) (t, ψ) (0, 1) = annulusAngleVector (4 / 5) t ψ :=
    (dp.comp_hasDerivAt ψ ((hasDerivAt_const ψ t).prodMk (hasDerivAt_id ψ))).unique (annulus_angle_derivative (4 / 5) t ψ)
  have pl (A B : ℝ) : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) (t, ψ) (A, B) = A • annulusTimeVector (4 / 5) t ψ + B • annulusAngleVector (4 / 5) t ψ := by
    rw [← p1, ← p2, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have dq : HasFDerivAt (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) (fderiv ℝ (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) (t, ψ)) (q (0, φ)) := by
    rw [q0]
    exact dp
  set k := R / (4 / 5) with hk
  have k0 : 0 < k := by positivity
  have y1 : fderiv ℝ ((fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) ∘ q) (0, φ) (1, 0) = (k * Real.cos φ) • annulusTimeVector (4 / 5) t ψ + (k * Real.sin φ) • annulusAngleVector (4 / 5) t ψ := by
    have l : HasDerivAt (fun ρ : ℝ => q (ρ, φ)) (k * Real.cos φ, k * Real.sin φ) 0 := by
      have e1 := (((Real.hasDerivAt_exp 0).mul_const (Real.cos φ)).const_mul R).div_const (4 / 5) |>.const_add T₀
      have e2 := (((Real.hasDerivAt_exp 0).mul_const (Real.sin φ)).const_mul R).div_const (4 / 5) |>.const_add θ
      refine (e1.prodMk e2).congr_deriv ?_
      rw [Real.exp_zero, hk]
      ext <;> dsimp only <;> ring
    rw [← pl]
    have l' : HasDerivAt (fun ρ : ℝ => (ρ, φ)) ((1 : ℝ), (0 : ℝ)) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) φ)
    have e1 := dY.comp_hasDerivAt (0 : ℝ) l'
    have e2 := dq.comp_hasDerivAt (0 : ℝ) l
    exact e1.unique e2
  have y2 : fderiv ℝ ((fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) ∘ q) (0, φ) (0, 1) = (-(k * Real.sin φ)) • annulusTimeVector (4 / 5) t ψ + (k * Real.cos φ) • annulusAngleVector (4 / 5) t ψ := by
    have l : HasDerivAt (fun s : ℝ => q (0, s)) (-(k * Real.sin φ), k * Real.cos φ) φ := by
      have e1 := (((Real.hasDerivAt_cos φ).const_mul (Real.exp 0)).const_mul R).div_const (4 / 5) |>.const_add T₀
      have e2 := (((Real.hasDerivAt_sin φ).const_mul (Real.exp 0)).const_mul R).div_const (4 / 5) |>.const_add θ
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
  set ell := annulusRadius (4 / 5) t with hl
  have l0 : 0 < ell := annulusRadius_stacking_pos t
  have m1 := annulus_time_metric c0 c1 t ψ
  have m2 := annulus_angle_metric c0 c1 t ψ
  have m3 := annulus_metric_orthogonal c0 c1 t ψ
  have m4 : inner ℝ (annulusAngleVector (4 / 5) t ψ) (annulusTimeVector (4 / 5) t ψ) = 0 := by rw [real_inner_comm]; exact m3
  have cs := Real.cos_sq_add_sin_sq φ
  have ae0 (i : Fin 3) : a (.inl (i, 0)) = ((k * Real.cos φ) • annulusTimeVector (4 / 5) t ψ + (k * Real.sin φ) • annulusAngleVector (4 / 5) t ψ) i := by
    rw [← y1]
    change (fderiv ℝ (cutChart R _) (0, φ) (1, 0)) i = _
    rw [eq]
    rfl
  have ae1 (i : Fin 3) : a (.inl (i, 1)) = ((-(k * Real.sin φ)) • annulusTimeVector (4 / 5) t ψ + (k * Real.cos φ) • annulusAngleVector (4 / 5) t ψ) i := by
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
  have hw : a (.inr 0) = Real.exp (-filledDoublingGlobalLogWeight (-(7 / 25)) t) := by
    have h1 := omega_annulus (d := -(7 / 25)) (t, ψ)
    rw [filledDoublingC_stacking, filledDoublingArticleOmega_eq_exp_globalLogWeight filledRange_stacking (by norm_num)] at h1
    rw [← h1]
    have h2 : a (.inr 0) = articleAuxiliaryRadialOmegaAmbient (cutChart R (fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1) (0, φ)) := by
      simp [a, chartEntries, entries, scalarJet, jetOf, scalarEmb]
    rw [h2, eq]
    dsimp only
    rw [q0]
  constructor
  · rw [aux1, hc, hw, catenoidFactor, ← hl, Real.exp_neg, inv_inv, hk]
    field_simp
  · rw [aux2, con2, hi2]
    ring

/-- **The factor of the catenoid is close to `1` in `T¹`.** -/
theorem exists_catenoid_factor : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) ≤ 1 → ∀ θ : ℝ, ∃ F : ℝ → ℝ, InT1 α (C * R) F ∧
    ∀ φ, let a := chartEntries (cutChart R fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1) (0, φ)
      R * aux1 a = 1 + F φ ∧ R * aux2 a = 0 := by
  let g : ℝ → ℝ := fun s => catenoidFactor (T₀ + s / (4 / 5))
  have hg : ContDiff ℝ ∞ g := contDiff_catenoidFactor.comp (contDiff_const.add (contDiff_id.div_const _))
  have g0 : g 0 = 1 := by simp only [g, zero_div, add_zero]; exact catenoidFactor_side.1
  have g1 : deriv g 0 = 0 := by
    have h1 : HasDerivAt catenoidFactor 0 (T₀ + 0 / (4 / 5)) := by
      rw [zero_div, add_zero, ← catenoidFactor_side.2]
      exact (contDiff_catenoidFactor.differentiable (by simp) T₀).hasDerivAt
    have h2 := h1.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).div_const (4 / 5)).const_add T₀)
    rw [zero_mul] at h2
    exact h2.deriv
  obtain ⟨C, hC, h⟩ := exists_inT1_cos hg g1
  refine ⟨C, hC, fun R hR hR1 α hα hα1 θ => ⟨_, h R hR hR1 α hα hα1, fun φ => ?_⟩⟩
  obtain ⟨h1, h2⟩ := catenoid_cut_aux hR θ φ
  dsimp only at h1 h2 ⊢
  rw [h1, h2, g0]
  exact ⟨by simp only [g]; ring, mul_zero _⟩

theorem Jets.InT1.sub {α A B : ℝ} {f g : ℝ → ℝ} (hf : InT1 α A f) (hg : InT1 α B g) : InT1 α (A + B) fun t => f t - g t := by
  obtain ⟨f', d1, a1, a2, z1, z2⟩ := hf
  obtain ⟨g', d2, b1, b2, w1, w2⟩ := hg
  exact ⟨fun t => f' t - g' t, fun t ht => (d1 t ht).sub (d2 t ht), (a1.add b1.neg).congr fun t _ => sub_eq_add_neg _ _, (a2.add b2.neg).congr fun t _ => sub_eq_add_neg _ _,
    by simp only [z1, w1, sub_zero], by simp only [z2, w2, sub_zero]⟩

/-- **The auxiliary conormal of the surface against the flat derivative of the reference operator**, at a half cut of the stacking: for the heights of a sheet with `c = 4/5` and `R = (5/2)√τ`, the
derivative along the auxiliary conormal of the surface, multiplied by `R`, minus `∂_ρ u` is a bounded linear map from the height space to `T¹` of norm at most `C √τ |log τ|`. -/
theorem CollarPiece.exists_flat_perturbation {σ C₁ : ℝ} (hσ : σ ≤ 1 / 5) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (H : SheetHeightData), H.T.d = -(7 / 25) → H.R = 5 / 2 * Real.sqrt τ →
    0 < (H.α : ℝ) → (H.α : ℝ) ≤ 1 → ∀ K : ℝ, (∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val) →
      SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K → ∀ (j : Fin H.T.β) (u : stackCylinder → ℝ) (Z : ℂ → ExteriorAmbient),
      CollarPiece σ C₁ τ (H.T.θH j) u Z →
      ∃ L : H.Space →L[ℝ] HalfNeumannC1Jet H.α, (∀ (v : H.Space) (x : NeckHalfAngle), |x.val| < Real.pi / 2 → ∀ p q : ℝ,
          HasDerivWithinAt (fun ρ => chartHeight (4 / 5) H.R (H.T.θH j) (H.toFun v) (ρ, x.val)) p (Ici 0) 0 →
          HasDerivWithinAt (fun φ => chartHeight (4 / 5) H.R (H.T.θH j) (H.toFun v) (0, φ)) q HalfAngle x.val →
          (L v).val.val.1 x = H.R * (aux1 (chartEntries (cutChart H.R Z) (0, x.val)) * p + aux2 (chartEntries (cutChart H.R Z) (0, x.val)) * q) - p) ∧
        ‖L‖ ≤ C * (Real.sqrt τ * |Real.log τ|) := by
  obtain ⟨C, hC, main⟩ := CollarPiece.closed_cut_coefficients hσ hC₁
  obtain ⟨C', hC', cat⟩ := exists_catenoid_factor
  have small : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ ∧ τ < 1 / 9 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))] with τ h1 h2 using ⟨h1, h2⟩
  refine ⟨32 * (C + C' * (5 / 2)) * 3, by positivity, ?_⟩
  filter_upwards [main, small] with τ main ⟨τ0, τ1⟩
  intro H hd hR hα hα1 K hfar hr j u Z hZ
  have sq0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr τ0
  have sq1 : Real.sqrt τ ≤ 1 / 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have lg : 1 ≤ |Real.log τ| := by
    have h1 : Real.log τ ≤ -1 := by
      rw [Real.log_le_iff_le_exp τ0, Real.exp_neg]
      have h2 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      have h3 := inv_anti₀ (Real.exp_pos 1) h2
      linarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  have R0 : 0 < 5 / 2 * Real.sqrt τ := by positivity
  have hh := hd_nonneg (Y := ℝ) (H.α : ℝ)
  set S := Real.sqrt τ * |Real.log τ| with hS
  have S1 : Real.sqrt τ ≤ S := le_mul_of_one_le_right sq0.le lg
  have S0 : 0 ≤ S := sq0.le.trans S1
  have hB : C * S + C' * (5 / 2 * Real.sqrt τ) ≤ (C + C' * (5 / 2)) * S := by nlinarith
  obtain ⟨F₁, F₂, i1, i2, z1, z2, r1, r2⟩ := main (H.T.θH j) u Z hZ H.α hα hα1
  obtain ⟨F, hF, eF⟩ := cat _ R0 (by linarith) H.α hα hα1 (H.T.θH j)
  have i3 := i1.sub hF
  have i4 : InT1 H.α ((C + C' * (5 / 2)) * S) fun t => F₁ t - F t := by
    obtain ⟨f', d1, a1, a2, w1, w2⟩ := i3
    exact ⟨f', d1, a1.mono hh hB, a2.mono hh hB, w1, w2⟩
  have i5 : HB1 HalfAngle H.α ((C + C' * (5 / 2)) * S) F₂ := by
    obtain ⟨a1, f', d1, a2⟩ := i2
    have h : C * S ≤ (C + C' * (5 / 2)) * S := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC' (by norm_num : (0 : ℝ) ≤ 5 / 2)]) S0
    exact ⟨a1.mono hh h, f', d1, a2.mono hh h⟩
  dsimp only at r1 r2 eF
  have coef : ∃ G₁ G₂ : ℝ → ℝ, InT1 H.α ((C + C' * (5 / 2)) * S) G₁ ∧ HB1 HalfAngle H.α ((C + C' * (5 / 2)) * S) G₂ ∧ G₂ (Real.pi / 2) = 0 ∧ G₂ (-(Real.pi / 2)) = 0 ∧
      (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 5 / 2 * Real.sqrt τ * (5 / 2 * Real.sqrt τ)⁻¹ - 5 / 2 * Real.sqrt τ * aux1 (chartEntries (cutChart (5 / 2 * Real.sqrt τ) Z) (0, φ)) = G₁ φ) ∧
      ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 5 / 2 * Real.sqrt τ * 0 - 5 / 2 * Real.sqrt τ * aux2 (chartEntries (cutChart (5 / 2 * Real.sqrt τ) Z) (0, φ)) = G₂ φ := by
    refine ⟨_, F₂, i4, i5, z1, z2, fun φ hφ => ?_, fun φ hφ => ?_⟩
    · have h1 := r1 φ hφ
      rw [(eF φ).1] at h1
      rw [mul_inv_cancel₀ R0.ne']
      linarith
    · have h1 := r2 φ hφ
      rw [(eF φ).2] at h1
      rw [mul_zero]
      exact h1
  have fin' (A p q : ℝ) : A - H.R * (H.R⁻¹ * p + 0 * q) = A - p := by
    rw [zero_mul, add_zero, mul_inv_cancel_left₀ H.pos.ne']
  have e : 32 * ((C + C' * (5 / 2)) * S) * 3 = 32 * (C + C' * (5 / 2)) * 3 * S := by ring
  exact (H.exists_half_trace_maps hα hα1 hfar hr j).elim fun P h' => h'.elim fun Q h =>
    (exists_trace_difference hα hα1 (by norm_num : (0 : ℝ) ≤ 3) P Q h.1 h.2.1 coef).imp fun L hL =>
      ⟨fun v x hx p q hp hq => (H.conormal_apply (N := fun v => L v) (f₁ := fun R _ => R⁻¹) (f₂ := fun _ _ => 0) (g₁ := fun R φ => aux1 (chartEntries (cutChart R Z) (0, φ)))
        (g₂ := fun R φ => aux2 (chartEntries (cutChart R Z) (0, φ))) hα hα1 hfar hr hd hR.symm j
        (fun v Y W hv => IsTraceDifference.of_eq (fun x hx => hL.1 v x hx) (h.2.2 v Y W hv).1 (h.2.2 v Y W hv).2) v x hx p q hp hq).trans (fin' _ p q), hL.2.trans e.le⟩


end Steklov.Realization.Analytic
