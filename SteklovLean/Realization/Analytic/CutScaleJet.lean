module

public import SteklovLean.Realization.Analytic.RadialCutTrace

@[expose] public section

/-! Multiplication of the derivative traces by the factor `λ(t)/λ(t₁)` on a cut of radius `R`: it changes a trace in `C^{1,α}` by at
most `C R` times its norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_6fd2b9d1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A function on the circle with two derivatives bounded by `M` is a `C^{1,α}` jet of norm at most `2 M`. -/
theorem exists_circleC1Jet_of_two_derivatives {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {F G H : AddCircle (2 * Real.pi) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hFc : Continuous F) (hGc : Continuous G)
    (hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => F (y : AddCircle (2 * Real.pi))) (G (x : AddCircle (2 * Real.pi))) x)
    (hG : ∀ x : ℝ, HasDerivAt (fun y : ℝ => G (y : AddCircle (2 * Real.pi))) (H (x : AddCircle (2 * Real.pi))) x)
    (h0 : ∀ θ, |F θ| ≤ M) (h1 : ∀ θ, |G θ| ≤ M) (h2 : ∀ θ, |H θ| ≤ M) :
    ∃ J : CircleC1Jet α, (∀ θ, values J.val.1 θ = F θ) ∧ ‖J‖ ≤ 2 * M := by
  have l1 := circle_lipschitz_of_derivative_bound F G hF h1
  have l2 := circle_lipschitz_of_derivative_bound G H hG h2
  let f := boundedLipschitzHolderSource (α := α) hα1 ⟨F, hFc⟩ M M h0 hM l1
  let g := boundedLipschitzHolderSource (α := α) hα1 ⟨G, hGc⟩ M M h1 hM l2
  have hm : max (2 * M) M ≤ 2 * M := max_le le_rfl (by linarith)
  refine ⟨⟨(f, g), (mem_circleC1JetSubmodule_iff_derivative _).mpr hF⟩, fun _ => rfl, max_le ?_ ?_⟩
  · exact (norm_boundedLipschitzHolderSource_le hα1 ⟨F, hFc⟩ M M hM h0 hM l1).trans hm
  · exact (norm_boundedLipschitzHolderSource_le hα1 ⟨G, hGc⟩ M M hM h1 hM l2).trans hm

theorem abs_cosh_add_mul_sinh_le {x T b : ℝ} (hT : |T| ≤ 1) (hx : |x| ≤ b) :
    |Real.cosh x + T * Real.sinh x| ≤ Real.exp b ∧ |Real.sinh x + T * Real.cosh x| ≤ Real.exp b ∧
      |Real.cosh x + T * Real.sinh x - 1| ≤ |x| * Real.exp b := by
  have hc := Real.cosh_pos x
  have e : Real.cosh x + |Real.sinh x| = Real.exp |x| := by
    rw [← Real.cosh_abs x, Real.abs_sinh, Real.cosh_add_sinh]
  have he := Real.exp_le_exp.mpr hx
  have hs := abs_nonneg (Real.sinh x)
  have a1 : |T * Real.sinh x| ≤ |Real.sinh x| := by rw [abs_mul]; exact mul_le_of_le_one_left hs hT
  have a2 : |T * Real.cosh x| ≤ Real.cosh x := by rw [abs_mul, abs_of_pos hc]; exact mul_le_of_le_one_left hc.le hT
  have h1 := Real.one_le_cosh x
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hc]
    linarith
  · refine (abs_add_le _ _).trans ?_
    linarith
  · have h2 : |Real.cosh x + T * Real.sinh x - 1| ≤ Real.exp |x| - 1 := by
      have h3 : Real.cosh x + T * Real.sinh x - 1 = (Real.cosh x - 1) + T * Real.sinh x := by ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
    have h4 : Real.exp |x| - 1 ≤ |x| * Real.exp |x| := by
      have h5 := Real.add_one_le_exp (-|x|)
      have h6 : Real.exp (-|x|) * Real.exp |x| = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos |x|]
    exact h2.trans (h4.trans (mul_le_mul_of_nonneg_left he (abs_nonneg x)))

theorem cutScaleFactor_eq {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t1 R : ℝ) (φ : AddCircle (2 * Real.pi)) :
    cutScaleFactor d t1 R φ = Real.cosh (R / filledDoublingScale d t1 * circleCosine (2 * Real.pi) 1 φ) +
      Real.tanh t1 * Real.sinh (R / filledDoublingScale d t1 * circleCosine (2 * Real.pi) 1 φ) := by
  have hk := (filledDoublingScale_pos_all hd0 hd t1).ne'
  have e : t1 + R * circleCosine (2 * Real.pi) 1 φ / filledDoublingScale d t1 =
      t1 + R / filledDoublingScale d t1 * circleCosine (2 * Real.pi) 1 φ := by ring
  unfold cutScaleFactor
  rw [e]
  generalize R / filledDoublingScale d t1 * circleCosine (2 * Real.pi) 1 φ = x
  have hc := (Real.cosh_pos t1).ne'
  unfold filledDoublingScale at hk ⊢
  have hk' := left_ne_zero_of_mul hk
  rw [mul_div_mul_left _ _ hk', Real.cosh_add, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- `λ(t)/λ(t₁) - 1` as a jet on the circle, of norm `O(R)`. -/
theorem exists_cutScaleJet {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {t1 R : ℝ}
    (ht : filledDoublingA d ≤ t1) (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    ∃ J : CircleC1Jet α, (∀ θ, values J.val.1 θ = cutScaleFactor d t1 R θ - 1) ∧ ‖J‖ ≤ 12 * Real.exp 2 * R := by
  set ρ := R / filledDoublingScale d t1 with hρ
  have hk := filledDoublingScale_pos hd0 hd ht
  have hlo : 1 / 2 ≤ filledDoublingScale d t1 := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd ht)
  have hρ0 : 0 ≤ ρ := div_nonneg hR hk.le
  have hρ1 : ρ ≤ 2 * R := (div_le_iff₀ hk).mpr (by nlinarith)
  have hT : |Real.tanh t1| ≤ 1 := (Real.abs_tanh_lt_one t1).le
  set T := Real.tanh t1
  let c := circleCosine (2 * Real.pi) 1
  let s := circleSine (2 * Real.pi) 1
  have hcs (θ : AddCircle (2 * Real.pi)) : |c θ| ≤ 1 ∧ |s θ| ≤ 1 := by
    have h := circleCosine_sq_add_circleSine_sq θ
    exact ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (s θ)]),
      abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (c θ)])⟩
  have hcc : Continuous c := continuous_circleCosine _ _
  have hsc : Continuous s := continuous_circleSine _ _
  have dc (x : ℝ) : HasDerivAt (fun y : ℝ => c (y : AddCircle (2 * Real.pi))) (-s (x : AddCircle (2 * Real.pi))) x := by
    simp only [c, s, circleFirstCosine_real, circleFirstSine_real]
    exact Real.hasDerivAt_cos x
  have ds (x : ℝ) : HasDerivAt (fun y : ℝ => s (y : AddCircle (2 * Real.pi))) (c (x : AddCircle (2 * Real.pi))) x := by
    simp only [c, s, circleFirstCosine_real, circleFirstSine_real]
    exact Real.hasDerivAt_sin x
  let F : AddCircle (2 * Real.pi) → ℝ := fun θ => Real.cosh (ρ * c θ) + T * Real.sinh (ρ * c θ) - 1
  let G : AddCircle (2 * Real.pi) → ℝ := fun θ => (Real.sinh (ρ * c θ) + T * Real.cosh (ρ * c θ)) * (-(ρ * s θ))
  let H : AddCircle (2 * Real.pi) → ℝ := fun θ => (Real.cosh (ρ * c θ) + T * Real.sinh (ρ * c θ)) * (ρ * s θ) ^ 2 -
    (Real.sinh (ρ * c θ) + T * Real.cosh (ρ * c θ)) * (ρ * c θ)
  have hx (θ : AddCircle (2 * Real.pi)) : |ρ * c θ| ≤ ρ ∧ |ρ * s θ| ≤ ρ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0]
    exact ⟨mul_le_of_le_one_right hρ0 (hcs θ).1, mul_le_of_le_one_right hρ0 (hcs θ).2⟩
  have hb (θ : AddCircle (2 * Real.pi)) := abs_cosh_add_mul_sinh_le (x := ρ * c θ) (b := 2) hT ((hx θ).1.trans (by linarith))
  have he := Real.exp_pos 2
  have hM : 0 ≤ 3 * Real.exp 2 * ρ := by positivity
  obtain ⟨J, hJ, hJn⟩ := exists_circleC1Jet_of_two_derivatives (F := F) (G := G) (H := H) (α := α) hα1 hM (by fun_prop) (by fun_prop)
    (fun x => by
      have h := (dc x).const_mul ρ
      have h' := (h.cosh.add (h.sinh.const_mul T)).sub_const 1
      refine h'.congr_deriv ?_
      simp only [G]
      ring)
    (fun x => by
      have h := (dc x).const_mul ρ
      have h' := (h.sinh.add (h.cosh.const_mul T)).mul ((ds x).const_mul ρ).neg
      refine h'.congr_deriv ?_
      simp only [H, Pi.add_apply, Pi.neg_apply]
      ring)
    (fun θ => by
      refine (hb θ).2.2.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (hx θ).1 he.le, mul_nonneg he.le hρ0])
    (fun θ => by
      simp only [G]
      rw [abs_mul, abs_neg]
      refine (mul_le_mul (hb θ).2.1 (hx θ).2 (abs_nonneg _) he.le).trans ?_
      nlinarith [mul_nonneg he.le hρ0])
    (fun θ => by
      simp only [H]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow]
      have h1 : |ρ * s θ| ^ 2 ≤ 2 * ρ := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hx θ).2 2
        nlinarith
      have h2 := mul_le_mul (hb θ).1 h1 (by positivity) he.le
      have h3 := mul_le_mul (hb θ).2.1 (hx θ).1 (abs_nonneg _) he.le
      linarith)
  refine ⟨J, fun θ => ?_, hJn.trans ?_⟩
  · rw [hJ, cutScaleFactor_eq hd0 hd]
  · nlinarith [mul_le_mul_of_nonneg_left hρ1 he.le]

/-- The product of a jet on the circle with a jet on the half interval. -/
theorem exists_halfC1Jet_product {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC1Jet α) (g : HalfIntervalC1Jet α) :
    ∃ h : HalfIntervalC1Jet α, (∀ x : NeckHalfAngle, h.val.1 x = values f.val.1 (x.val : AddCircle (2 * Real.pi)) * g.val.1 x) ∧
      ‖h‖ ≤ 6 * ‖f‖ * ‖g‖ := by
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hf0 := norm_nonneg f
  have hg0 := norm_nonneg g
  have g1 : ‖g.val.1‖ ≤ ‖g‖ := norm_fst_le g.val
  have g2 : ‖g.val.2‖ ≤ ‖g‖ := norm_snd_le g.val
  have hgb (x : NeckHalfAngle) : |g.val.1 x| ≤ ‖g‖ := (g.val.1.norm_coe_le_norm x).trans g1
  have hgl (x y : NeckHalfAngle) : |g.val.1 x - g.val.1 y| ≤ ‖g‖ * dist x y := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := intervalC1JetFunction g)
      (f' := fun t => intervalExtension hle (values g.val.2) t) (C := ‖g‖) (s := Icc (-(Real.pi / 2)) (Real.pi / 2))
      (fun t ht => by
        have h := intervalC1Jet_hasDerivWithinAt g ⟨t, ht⟩
        rwa [← intervalExtension_on_interval hle (values g.val.2) ⟨t, ht⟩] at h)
      (fun t ht => by
        have e := intervalExtension_on_interval hle (values g.val.2) ⟨t, ht⟩
        exact (congrArg norm e).trans_le ((abs_values_le_norm g.val.2 ⟨t, ht⟩).trans g2)) (convex_Icc _ _) y.property x.property
    have ex := intervalExtension_on_interval hle g.val.1 x
    have ey := intervalExtension_on_interval hle g.val.1 y
    have h' : ‖intervalExtension hle g.val.1 x.val - intervalExtension hle g.val.1 y.val‖ ≤ ‖g‖ * ‖x.val - y.val‖ := h
    rw [ex, ey] at h'
    exact h'
  let G0 : Source NeckHalfAngle α := boundedLipschitzHolderSource hα1 g.val.1.toContinuousMap ‖g‖ ‖g‖ hgb hg0 hgl
  have hG0 : ‖G0‖ ≤ 2 * ‖g‖ := (norm_boundedLipschitzHolderSource_le hα1 g.val.1.toContinuousMap ‖g‖ ‖g‖ hg0 hgb hg0 hgl).trans
    (max_le le_rfl (by linarith))
  let F0 := halfCircleSourceRestrictionCLM α f.val.1
  let F1 := halfCircleSourceRestrictionCLM α f.val.2
  have hF0 : ‖F0‖ ≤ ‖f‖ := (norm_nonexpandingSourcePullback_le halfAngleInclusionMap halfCircleInterval_isometry.lipschitzWith _).trans (norm_fst_le f.val)
  have hF1 : ‖F1‖ ≤ ‖f‖ := (norm_nonexpandingSourcePullback_le halfAngleInclusionMap halfCircleInterval_isometry.lipschitzWith _).trans (norm_snd_le f.val)
  let P : Source NeckHalfAngle α := sourceProduct F0 G0
  let Q : Source NeckHalfAngle α := sourceProduct F1 G0 + sourceProduct F0 g.val.2
  have hP : ‖P‖ ≤ 4 * ‖f‖ * ‖g‖ := (norm_sourceProduct_le _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hF0 zero_le_two) hG0
    (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hQ : ‖Q‖ ≤ 6 * ‖f‖ * ‖g‖ := by
    have q1 : ‖sourceProduct F1 G0‖ ≤ 4 * ‖f‖ * ‖g‖ := (norm_sourceProduct_le _ _).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hF1 zero_le_two) hG0 (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have q2 : ‖sourceProduct F0 g.val.2‖ ≤ 2 * ‖f‖ * ‖g‖ := (norm_sourceProduct_le _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hF0 zero_le_two) g2 (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans (by linarith)
  have hmem : ((values P, Q) : IntervalC1Ambient (-(Real.pi / 2)) (Real.pi / 2) α) ∈ intervalC1Submodule hle α := by
    intro x y
    change values f.val.1 (y.val : AddCircle (2 * Real.pi)) * g.val.1 y - values f.val.1 (x.val : AddCircle (2 * Real.pi)) * g.val.1 x =
      ∫ t in x.val..y.val, intervalExtension hle (values Q) t
    have ex : intervalC1JetFunction g x.val = g.val.1 x := intervalExtension_on_interval hle g.val.1 x
    have ey : intervalC1JetFunction g y.val = g.val.1 y := intervalExtension_on_interval hle g.val.1 y
    rw [← ex, ← ey]
    have hsub : uIcc x.val y.val ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) := uIcc_subset_Icc x.property y.property
    have hd (t : ℝ) (ht : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
        HasDerivWithinAt (fun t : ℝ => values f.val.1 (t : AddCircle (2 * Real.pi)) * intervalC1JetFunction g t)
          (intervalExtension hle (values Q) t) (Icc (-(Real.pi / 2)) (Real.pi / 2)) t := by
      have h := (circleC1Jet_hasDerivAt f t).hasDerivWithinAt.mul (intervalC1Jet_hasDerivWithinAt g ⟨t, ht⟩)
      refine h.congr_deriv ?_
      have e1 : intervalC1JetFunction g t = g.val.1 ⟨t, ht⟩ := intervalExtension_on_interval hle g.val.1 ⟨t, ht⟩
      have e2 := intervalExtension_on_interval hle (values Q) ⟨t, ht⟩
      rw [e1]
      exact e2.symm
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right (fun t ht => ((hd t (hsub ht)).continuousWithinAt).mono hsub)
      (fun t ht => ?_) ((continuous_intervalExtension hle (values Q)).intervalIntegrable _ _)).symm
    have ht1 : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨(le_min x.property.1 y.property.1).trans_lt ht.1, ht.2.trans_le (max_le x.property.2 y.property.2)⟩
    exact ((hd t (Ioo_subset_Icc_self ht1)).hasDerivAt (Icc_mem_nhds ht1.1 ht1.2)).hasDerivWithinAt
  refine ⟨⟨(values P, Q), hmem⟩, fun x => rfl, max_le ?_ hQ⟩
  have hv : ‖values P‖ ≤ ‖P‖ := (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => abs_values_le_norm P x
  exact (hv.trans hP).trans (by nlinarith [mul_nonneg hf0 hg0])

/-- Multiplication by the factor at a cut of either kind. -/
theorem exists_cutScale_mul {κF κH : Type} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {t1 R : ℝ}
    (ht : filledDoublingA d ≤ t1) (hR : 0 ≤ R) (hR1 : R ≤ 1) : ∀ (j : κF ⊕ κH) (W : MixW κF κH α j), ∃ W' : MixW κF κH α j,
      (∀ x, mixW α j W' x = cutScaleFactor d t1 R (mixArg j x) * mixW α j W x) ∧ ‖W' - W‖ ≤ 72 * Real.exp 2 * R * ‖W‖
  | .inl _ => fun (W : CircleC1Jet α) => by
    obtain ⟨J, hJ, hJn⟩ := exists_cutScaleJet (α := α) hα1 hd0 hd ht hR hR1
    refine ⟨(circleC1JetProduct J W + W : CircleC1Jet α), fun (x : AddCircle (2 * Real.pi)) => ?_, ?_⟩
    · change values J.val.1 x * values W.val.1 x + values W.val.1 x = cutScaleFactor d t1 R x * values W.val.1 x
      rw [hJ]
      ring
    · change ‖(circleC1JetProduct J W + W : CircleC1Jet α) - W‖ ≤ 72 * Real.exp 2 * R * ‖W‖
      rw [add_sub_cancel_right]
      have h := mul_le_mul_of_nonneg_right hJn (norm_nonneg W)
      have h' : 0 ≤ Real.exp 2 * R * ‖W‖ := by positivity
      exact (norm_circleC1JetProduct_le J W).trans (by linarith)
  | .inr _ => fun (W : HalfIntervalC1Jet α) => by
    obtain ⟨J, hJ, hJn⟩ := exists_cutScaleJet (α := α) hα1 hd0 hd ht hR hR1
    obtain ⟨Q, hQ, hQn⟩ := exists_halfC1Jet_product hα1 J W
    refine ⟨(Q + W : HalfIntervalC1Jet α), fun (x : NeckHalfAngle) => ?_, ?_⟩
    · change Q.val.1 x + W.val.1 x = cutScaleFactor d t1 R (x.val : AddCircle (2 * Real.pi)) * W.val.1 x
      rw [hQ, hJ]
      ring
    · change ‖(Q + W : HalfIntervalC1Jet α) - W‖ ≤ 72 * Real.exp 2 * R * ‖W‖
      rw [add_sub_cancel_right]
      have h := mul_le_mul_of_nonneg_right hJn (norm_nonneg W)
      exact hQn.trans (by linarith)


end Steklov.Realization.Analytic
