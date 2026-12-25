module

public import SteklovLean.Realization.Analytic.CatenoidConormal
public import SteklovLean.Realization.Analytic.CentreConormal
public import SteklovLean.Realization.Analytic.HalfCut

@[expose] public section

/-! **prop:operator, the half cuts against the flat derivative, uniformly in `d`.** The factor `Φ = c / (λ Ω)` of the auxiliary conormal of the critical catenoid is `1` with zero derivative at the flat
side, and its derivatives are bounded uniformly in `d` (`halfFactor_*`), so on a half cut it differs from `1` by an element of `T¹` of size `C R` (`exists_half_factor`).
`HalfPiece.exists_flat_perturbation`: `R` times the derivative along the auxiliary conormal of the surface, minus `∂_ρ u`, is a bounded map into `T¹` of norm at most `C (ε + R)`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_f8179b87_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **Functions of `R cos φ`** with explicit bounds of two derivatives. -/
theorem inT1_cos_of_bounds {g g' g'' : ℝ → ℝ} {M R : ℝ} (g1 : ∀ s, HasDerivAt g (g' s) s) (g2 : ∀ s, HasDerivAt g' (g'' s) s) (h0 : g' 0 = 0) (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |g' s| ≤ M)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M) (hR : 0 < R) (hR1 : R ≤ 1) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) : InT1 α (8 * M * R) fun φ => g (R * Real.cos φ) - g 0 := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM₁ 0 z)
  have co (φ) (hφ : φ ∈ HalfAngle) : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ
  have mem (φ) (hφ : φ ∈ HalfAngle) : R * Real.cos φ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hR.le (co φ hφ), mul_le_one₀ hR1 (co φ hφ) (Real.cos_le_one φ)⟩
  have B0 : 0 ≤ 2 * M * R := by positivity
  have d1 (φ : ℝ) : HasDerivAt (fun φ => g (R * Real.cos φ) - g 0) (g' (R * Real.cos φ) * (R * -Real.sin φ)) φ :=
    ((g1 _).comp φ ((Real.hasDerivAt_cos φ).const_mul R)).sub_const _
  have d2 (φ : ℝ) : HasDerivAt (fun φ => g' (R * Real.cos φ) * (R * -Real.sin φ))
      (g'' (R * Real.cos φ) * (R * -Real.sin φ) * (R * -Real.sin φ) + g' (R * Real.cos φ) * (R * -Real.cos φ)) φ :=
    ((g2 _).comp φ ((Real.hasDerivAt_cos φ).const_mul R)).mul ((Real.hasDerivAt_sin φ).neg.const_mul R)
  have s1 (φ : ℝ) : |R * -Real.sin φ| ≤ R := by
    rw [abs_mul, abs_neg, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_sin_le_one φ)
  have s2 (φ : ℝ) : |R * -Real.cos φ| ≤ R := by
    rw [abs_mul, abs_neg, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_cos_le_one φ)
  have b0 (φ) (hφ : φ ∈ HalfAngle) : |g (R * Real.cos φ) - g 0| ≤ 2 * M * R := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (g1 x).hasDerivWithinAt) hM₁ z (mem φ hφ)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mem φ hφ).1] at h
    exact h.trans (mul_le_mul (by linarith) (mul_le_of_le_one_right hR.le (Real.cos_le_one φ)) (mem φ hφ).1 (by positivity))
  have b1 (φ) (hφ : φ ∈ HalfAngle) : |g' (R * Real.cos φ) * (R * -Real.sin φ)| ≤ 2 * M * R := by
    rw [abs_mul]
    exact mul_le_mul ((hM₁ _ (mem φ hφ)).trans (by linarith)) (s1 φ) (abs_nonneg _) (by positivity)
  have b2 (φ) (hφ : φ ∈ HalfAngle) : |g'' (R * Real.cos φ) * (R * -Real.sin φ) * (R * -Real.sin φ) + g' (R * Real.cos φ) * (R * -Real.cos φ)| ≤ 2 * M * R := by
    have h1 : |g'' (R * Real.cos φ) * (R * -Real.sin φ) * (R * -Real.sin φ)| ≤ M * R := by
      rw [abs_mul, abs_mul, mul_assoc]
      refine mul_le_mul (hM₂ _ (mem φ hφ)) ?_ (by positivity) M0
      exact (mul_le_mul (s1 φ) (s1 φ) (abs_nonneg _) hR.le).trans (mul_le_of_le_one_right hR.le hR1)
    have h2 : |g' (R * Real.cos φ) * (R * -Real.cos φ)| ≤ M * R := by
      rw [abs_mul]
      exact mul_le_mul (hM₁ _ (mem φ hφ)) (s2 φ) (abs_nonneg _) M0
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [show 8 * M * R = 4 * (2 * M * R) by ring]
  exact ⟨_, fun t _ => (d1 t).hasDerivWithinAt, HB_of_deriv hα hα1 B0 (fun t _ => (d1 t).hasDerivWithinAt) b0 b1, HB_of_deriv hα hα1 B0 (fun t _ => (d2 t).hasDerivWithinAt) b1 b2,
    by simp [h0], by simp [h0]⟩

/-- `Φ = c / (λ Ω)`. -/
def halfFactor (d t : ℝ) : ℝ := filledDoublingC d * Real.exp (filledDoublingGlobalLogWeight d t) * (annulusRadius (filledDoublingC d) t)⁻¹
/-- The logarithmic derivative of `Φ`. -/
def halfDrift (d t : ℝ) : ℝ := deriv (filledDoublingGlobalLogWeight d) t - Real.sinh t / Real.cosh t

section
variable {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
include hd0 hd

theorem halfC_pos : 0 < filledDoublingC d ∧ filledDoublingC d < 1 := ⟨filledDoublingC_pos hd, lt_of_le_of_lt (filledDoublingC_upper hd0) (by norm_num)⟩

theorem halfFactor_hasDerivAt (t : ℝ) : HasDerivAt (halfFactor d) (halfFactor d t * halfDrift d t) t := by
  obtain ⟨c0, c1⟩ := halfC_pos hd0 hd
  have dL := ((contDiff_filledDoublingGlobalLogWeight hd0 hd).differentiable (by simp) t).hasDerivAt
  have h := (dL.exp.const_mul (filledDoublingC d)).mul ((annulusRadius_derivative (filledDoublingC d) t).inv (annulusRadius_pos c0 c1 t).ne')
  refine h.congr_deriv ?_
  have k0 := (neckScale_pos c0 c1).ne'
  have k1 := (Real.cosh_pos t).ne'
  simp only [halfFactor, halfDrift, Pi.inv_apply, annulusRadius]
  field_simp
  try ring

theorem halfDrift_hasDerivAt (t : ℝ) : HasDerivAt (halfDrift d) (deriv (deriv (filledDoublingGlobalLogWeight d)) t - (1 - (Real.sinh t / Real.cosh t) ^ 2)) t := by
  have h2 := ((contDiff_infty_iff_deriv.mp (contDiff_filledDoublingGlobalLogWeight hd0 hd)).2.differentiable (by simp) t).hasDerivAt
  refine h2.sub (((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').congr_deriv ?_)
  have k1 := (Real.cosh_pos t).ne'
  field_simp

theorem halfFactor_side : halfFactor d (filledDoublingA d) = 1 ∧ halfDrift d (filledDoublingA d) = 0 := by
  obtain ⟨c0, c1⟩ := halfC_pos hd0 hd
  have eL (t : ℝ) : filledDoublingArticleOmega d (t, 0) = Real.exp (-filledDoublingGlobalLogWeight d t) := filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd (t, 0)
  have o1 := filledDoublingArticleOmega_boundary hd0 hd 0
  have o2 := filledDoublingArticleOmega_boundary_hasDerivAt hd0 hd 0
  have L0 : filledDoublingGlobalLogWeight d (filledDoublingA d) = 0 := by
    rw [eL] at o1
    have := Real.exp_eq_one_iff _ |>.mp o1
    linarith
  have dL := ((contDiff_filledDoublingGlobalLogWeight hd0 hd).differentiable (by simp) (filledDoublingA d)).hasDerivAt
  have dL' : deriv (filledDoublingGlobalLogWeight d) (filledDoublingA d) = filledDoublingC d := by
    have h1 := dL.neg.exp
    have h2 : (fun t => filledDoublingArticleOmega d (t, 0)) = fun t => Real.exp ((-filledDoublingGlobalLogWeight d) t) := funext eL
    rw [h2] at o2
    have h3 := h1.unique o2
    simp only [Pi.neg_apply, L0, neg_zero, Real.exp_zero, one_mul] at h3
    linarith
  constructor
  · have e : annulusRadius (filledDoublingC d) (filledDoublingA d) = filledDoublingC d := filledDoublingScale_side hd0 hd
    rw [halfFactor, L0, e, Real.exp_zero, mul_one, mul_inv_cancel₀ c0.ne']
  · rw [halfDrift, dL', ← Real.tanh_eq_sinh_div_cosh, filledDoublingA, Real.tanh_artanh ⟨by linarith, c1⟩, sub_self]

theorem halfFactor_bounds {t : ℝ} (ht : filledDoublingA d ≤ t) : |halfFactor d t| ≤ 3 ∧ |halfDrift d t| ≤ articleOmegaLogProfileBound 1 + 1 ∧
    |deriv (deriv (filledDoublingGlobalLogWeight d)) t - (1 - (Real.sinh t / Real.cosh t) ^ 2)| ≤ articleOmegaLogProfileBound 2 + 2 * articleOmegaLogProfileBound 1 + 1 := by
  obtain ⟨c0, c1⟩ := halfC_pos hd0 hd
  have th : |Real.sinh t / Real.cosh t| ≤ 1 := by rw [← Real.tanh_eq_sinh_div_cosh]; exact (Real.abs_tanh_lt_one t).le
  have th2 := (sq_le_one_iff_abs_le_one _).mpr th
  refine ⟨?_, ?_, ?_⟩
  · have l0 := annulusRadius_pos c0 c1 t
    have e : annulusRadius (filledDoublingC d) (filledDoublingA d) = filledDoublingC d := filledDoublingScale_side hd0 hd
    have a0 := filledDoublingA_nonneg hd
    have mono : filledDoublingC d ≤ annulusRadius (filledDoublingC d) t := by
      have h : Real.cosh (filledDoublingA d) ≤ Real.cosh t := Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans ht)]; exact ht)
      exact e.symm.trans_le (mul_le_mul_of_nonneg_left h (neckScale_pos c0 c1).le)
    have q : filledDoublingC d * (annulusRadius (filledDoublingC d) t)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one l0]; exact mono
    have q0 : 0 ≤ filledDoublingC d * (annulusRadius (filledDoublingC d) t)⁻¹ := by positivity
    have ex := exp_logWeight_le hd0 hd ht
    rw [halfFactor, mul_right_comm, abs_of_nonneg (by positivity)]
    exact (mul_le_mul q ex (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  · exact (abs_sub _ _).trans (add_le_add (abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht) th)
  · exact (abs_sub _ _).trans (add_le_add (abs_second_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht) (abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (Real.sinh t / Real.cosh t)]⟩))
end

/-- **The factor of the catenoid is close to `1` in `T¹`**, uniformly in `d`. -/
theorem exists_half_factor : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, FilledRange d → d ≤ 1 / 2 → ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) ≤ 1 → ∀ θ : ℝ, ∃ F : ℝ → ℝ, InT1 α (C * R) F ∧
    ∀ φ, let a := chartEntries (cutChart R fun y => (normalPhase (filledDoublingC d) (markPoint (filledDoublingC d) θ y)).1) (0, φ)
      R * aux1 a = 1 + F φ ∧ R * aux2 a = 0 := by
  set K₁ := articleOmegaLogProfileBound 1 + 1 with hK₁
  set K₂ := articleOmegaLogProfileBound 2 + 2 * articleOmegaLogProfileBound 1 + 1 with hK₂
  have p1 := articleOmegaLogProfileBound_nonneg 1
  have p2 := articleOmegaLogProfileBound_nonneg 2
  have k1 : 0 ≤ K₁ := by positivity
  have k2 : 0 ≤ K₂ := by positivity
  set M := 12 * (K₁ + K₁ ^ 2 + K₂) with hM
  refine ⟨8 * M, by positivity, fun d hd0 hd R hR hR1 α hα hα1 θ => ?_⟩
  obtain ⟨c0, c1⟩ := halfC_pos hd0 hd
  have c2 := filledDoublingC_lower hd
  set c := filledDoublingC d with hc
  have ci : 0 ≤ c⁻¹ := by positivity
  have ci2 : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ c0 two_pos]; linarith
  have ci4 : c⁻¹ * c⁻¹ ≤ 4 := (mul_le_mul ci2 ci2 ci (by norm_num)).trans_eq (by norm_num)
  let T : ℝ → ℝ := fun s => filledDoublingA d + s / c
  have dT (s : ℝ) : HasDerivAt T c⁻¹ s := (((hasDerivAt_id s).div_const c).const_add _).congr_deriv (one_div c)
  let W : ℝ → ℝ := fun t => deriv (deriv (filledDoublingGlobalLogWeight d)) t - (1 - (Real.sinh t / Real.cosh t) ^ 2)
  let g' : ℝ → ℝ := fun s => halfFactor d (T s) * halfDrift d (T s) * c⁻¹
  let g'' : ℝ → ℝ := fun s => (halfFactor d (T s) * halfDrift d (T s) * halfDrift d (T s) + halfFactor d (T s) * W (T s)) * c⁻¹ * c⁻¹
  have g1 (s : ℝ) : HasDerivAt (fun s => halfFactor d (T s)) (g' s) s := (halfFactor_hasDerivAt hd0 hd (T s)).comp s (dT s)
  have g2 (s : ℝ) : HasDerivAt g' (g'' s) s := (((halfFactor_hasDerivAt hd0 hd (T s)).mul (halfDrift_hasDerivAt hd0 hd (T s))).comp s (dT s)).mul_const c⁻¹
  have T0 : T 0 = filledDoublingA d := by simp [T]
  obtain ⟨s1, s2⟩ := halfFactor_side hd0 hd
  have bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := halfFactor_bounds hd0 hd (t := T s) (le_add_of_nonneg_right (div_nonneg hs.1 c0.le))
  have b1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |g' s| ≤ M := by
    obtain ⟨a1, a2, -⟩ := bd s hs
    simp only [g']
    rw [abs_mul, abs_mul, abs_of_nonneg ci]
    refine (mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)) ci2 ci (by positivity)).trans ?_
    nlinarith [sq_nonneg K₁]
  have b2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |g'' s| ≤ M := by
    obtain ⟨a1, a2, a3⟩ := bd s hs
    simp only [g'']
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg ci ci)]
    have e1 : |halfFactor d (T s) * halfDrift d (T s) * halfDrift d (T s)| ≤ 3 * K₁ * K₁ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)) a2 (abs_nonneg _) (by positivity)
    have e2 : |halfFactor d (T s) * W (T s)| ≤ 3 * K₂ := by
      rw [abs_mul]
      exact mul_le_mul a1 a3 (abs_nonneg _) (by norm_num)
    refine (mul_le_mul ((abs_add_le _ _).trans (add_le_add e1 e2)) ci4 (mul_nonneg ci ci) (by positivity)).trans ?_
    nlinarith
  refine ⟨_, inT1_cos_of_bounds g1 g2 (by simp only [g', T0, s2, mul_zero, zero_mul]) b1 b2 hR hR1 hα hα1, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := centre_cut_aux c0 c1 hR c0 (filledDoublingA d) θ φ
  have h1' : R * aux1 (chartEntries (cutChart R fun y => (normalPhase c (markPoint c θ y)).1) (0, φ)) = _ := h1
  have h2' : aux2 (chartEntries (cutChart R fun y => (normalPhase c (markPoint c θ y)).1) (0, φ)) = 0 := h2
  dsimp only
  rw [h1', h2', T0, s1]
  refine ⟨?_, mul_zero _⟩
  have o1 := omega_annulus (d := d) (filledDoublingA d + R * Real.cos φ / c, θ + R * Real.sin φ / c)
  rw [filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd] at o1
  dsimp only at o1
  rw [← hc] at o1
  rw [o1, Real.exp_neg, inv_inv]
  simp only [T, halfFactor, ← hc]
  ring

/-- **The auxiliary conormal of the surface against the flat derivative of the reference operator, at a half cut**, for every parameter `d` in the range of the article. -/
theorem HalfPiece.exists_flat_perturbation : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (σ ε : ℝ) (H : SheetHeightData), 0 < (H.α : ℝ) → (H.α : ℝ) ≤ 1 → ∀ K : ℝ, (∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val) →
    SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K → ∀ (j : Fin H.T.β) (Z : ℂ → ExteriorAmbient), σ ≤ 1 / 5 → 0 ≤ ε → ε ≤ ε₀ → H.R ≤ 1 / 4 →
      HalfPiece σ ε (filledDoublingC H.T.d) (H.T.θH j) H.R Z →
      ∃ L : H.Space →L[ℝ] HalfNeumannC1Jet H.α, (∀ (v : H.Space) (x : NeckHalfAngle), |x.val| < Real.pi / 2 → ∀ p q : ℝ,
          HasDerivWithinAt (fun ρ => chartHeight (filledDoublingC H.T.d) H.R (H.T.θH j) (H.toFun v) (ρ, x.val)) p (Ici 0) 0 →
          HasDerivWithinAt (fun φ => chartHeight (filledDoublingC H.T.d) H.R (H.T.θH j) (H.toFun v) (0, φ)) q HalfAngle x.val →
          (L v).val.val.1 x = H.R * (aux1 (chartEntries (cutChart H.R Z) (0, x.val)) * p + aux2 (chartEntries (cutChart H.R Z) (0, x.val)) * q) - p) ∧
        ‖L‖ ≤ C * (ε + H.R) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := HalfPiece.closed_cut_coefficients
  obtain ⟨C', hC', cat⟩ := exists_half_factor
  refine ⟨ε₀, 32 * (C + C') * 3, h0, by positivity, ?_⟩
  intro σ ε H hα hα1 K hfar hr j Z hσ hε hε0 hR1 hZ
  have R0 := H.pos
  have hh := hd_nonneg (Y := ℝ) (H.α : ℝ)
  obtain ⟨F₁, F₂, i1, i2, z1, z2, r1, r2⟩ := main σ ε _ (H.T.θH j) H.R Z hσ (filledDoublingC_lower H.T.le_half) (halfC_pos H.T.pole.le H.T.le_half).2 R0 hR1 hε hε0 hZ H.α hα hα1
  obtain ⟨F, hF, eF⟩ := cat H.T.d H.T.pole.le H.T.le_half H.R R0 (by linarith) H.α hα hα1 (H.T.θH j)
  have hB : C * ε + C' * H.R ≤ (C + C') * (ε + H.R) := by nlinarith [mul_nonneg hC R0.le, mul_nonneg hC' hε]
  have i4 : InT1 H.α ((C + C') * (ε + H.R)) fun t => F₁ t - F t := by
    obtain ⟨f', d1, a1, a2, w1, w2⟩ := i1.sub hF
    exact ⟨f', d1, a1.mono hh hB, a2.mono hh hB, w1, w2⟩
  have i5 : HB1 HalfAngle H.α ((C + C') * (ε + H.R)) F₂ := i2.mono' (by nlinarith [mul_nonneg hC R0.le, mul_nonneg hC' hε, mul_nonneg hC' R0.le])
  dsimp only at r1 r2 eF
  have coef : ∃ G₁ G₂ : ℝ → ℝ, InT1 H.α ((C + C') * (ε + H.R)) G₁ ∧ HB1 HalfAngle H.α ((C + C') * (ε + H.R)) G₂ ∧ G₂ (Real.pi / 2) = 0 ∧ G₂ (-(Real.pi / 2)) = 0 ∧
      (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 1 - H.R * aux1 (chartEntries (cutChart H.R Z) (0, φ)) = G₁ φ) ∧
      ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 - H.R * aux2 (chartEntries (cutChart H.R Z) (0, φ)) = G₂ φ := by
    refine ⟨_, F₂, i4, i5, z1, z2, fun φ hφ => ?_, fun φ hφ => ?_⟩
    · have h1 := r1 φ hφ
      rw [(eF φ).1] at h1
      linarith
    · have h1 := r2 φ hφ
      rw [(eF φ).2] at h1
      exact h1
  have e : 32 * ((C + C') * (ε + H.R)) * 3 = 32 * (C + C') * 3 * (ε + H.R) := by ring
  refine (H.exists_half_trace_maps hα hα1 hfar hr j).elim fun P h' => h'.elim fun Q h => (H.exists_trace_maps hα hα1 hfar hr).elim fun P' k' => k'.elim fun Q' k =>
    (exists_trace_difference hα hα1 (by norm_num : (0 : ℝ) ≤ 3) P Q h.1 h.2.1 (a₁ := fun _ => 1) (b₁ := fun φ => H.R * aux1 (chartEntries (cutChart H.R Z) (0, φ))) (a₂ := fun _ => 0)
      (b₂ := fun φ => H.R * aux2 (chartEntries (cutChart H.R Z) (0, φ))) coef).imp fun L hL => ⟨fun v x hx p q hp hq => ?_, hL.2.trans e.le⟩
  have tr := (k v).1
  have hN : IsTraceDifference (fun _ => 1) (fun _ => 0) (fun φ => H.R * aux1 (chartEntries (cutChart H.R Z) (0, φ))) (fun φ => H.R * aux2 (chartEntries (cutChart H.R Z) (0, φ)))
      (halfValueAt j (P' v)) (halfDerivativeAt j (Q' v)) (L v) := IsTraceDifference.of_eq (fun x hx => hL.1 v x hx) (h.2.2 v _ _ tr).1 (h.2.2 v _ _ tr).2
  have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hp (tr.chart_radial R0 j x)
  have e2 := (uniqueDiffOn_Icc lt_halfAngle x.val x.property).eq_deriv _ hq (tr.chart_angular j x)
  refine (hN.apply x hx e1 e2).trans ?_
  ring


end Steklov.Realization.Analytic
