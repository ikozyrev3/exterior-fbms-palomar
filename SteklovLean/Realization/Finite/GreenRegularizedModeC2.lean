module

public import SteklovLean.Realization.Finite.GreenRegularizedModeC1

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The two original Green branches have the same second derivative at
the source because they solve the same Jacobi equation and agree there. -/
theorem robinGreenBranches_second_derivative_match (c : ℝ) (n : ℕ) (s : ℝ) :
    deriv (deriv (robinGreenLeftBranch c n s)) s =
      deriv (deriv (robinGreenRightBranch c n s)) s := by
  have hL := robinGreenLeftBranch_equation c n s s
  have hR := robinGreenRightBranch_equation c n s s
  have hval : robinGreenLeftBranch c n s s = robinGreenRightBranch c n s s := by
    rw [← robinGreenLeftBranch_agrees c n le_rfl, ← robinGreenRightBranch_agrees c n le_rfl]
  dsimp only [fourierJacobi, radialJacobi] at hL hR
  rw [hval] at hL
  linarith

/-- Branchwise second derivative after the direct logarithmic subtraction. -/
def greenRegularizedRadialSecond (c : ℝ) (n : ℕ) (s t : ℝ) : ℝ :=
  if t ≤ s then deriv (deriv (robinGreenLeftBranch c n s)) t +
    (n : ℝ)/2 * Real.exp ((n : ℝ)*(t-s))
  else deriv (deriv (robinGreenRightBranch c n s)) t +
    (n : ℝ)/2 * Real.exp (-(n : ℝ)*(t-s))

theorem greenRegularizedRadialSecond_continuous (c : ℝ) (n : ℕ) (s : ℝ) :
    Continuous (greenRegularizedRadialSecond c n s) := by
  have hL := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp
    (robinGreenLeftBranch_contDiff c n s)).2).2.continuous
  have hR := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp
    (robinGreenRightBranch_contDiff c n s)).2).2.continuous
  have heL : Continuous (fun t : ℝ => (n : ℝ)/2 * Real.exp ((n : ℝ)*(t-s))) := by fun_prop
  have heR : Continuous (fun t : ℝ => (n : ℝ)/2 * Real.exp (-(n : ℝ)*(t-s))) := by fun_prop
  unfold greenRegularizedRadialSecond
  apply continuous_if_le continuous_id continuous_const (hL.add heL).continuousOn (hR.add heR).continuousOn
  intro t ht
  change t = s at ht
  subst t
  change deriv (deriv (robinGreenLeftBranch c n s)) s + (n : ℝ)/2 * Real.exp ((n : ℝ)*(s-s)) =
    deriv (deriv (robinGreenRightBranch c n s)) s + (n : ℝ)/2 * Real.exp (-(n : ℝ)*(s-s))
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [robinGreenBranches_second_derivative_match]

/-- The two branch formulas for the derivative glue with their common
second derivative at the source. -/
theorem greenRegularizedRadialDerivative_hasDerivAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (n : ℕ) (s t : ℝ) :
    HasDerivAt (greenRegularizedRadialDerivative c n s)
      (greenRegularizedRadialSecond c n s t) t := by
  have hL : ∀ u ∈ Iic s, HasDerivWithinAt (greenRegularizedRadialDerivative c n s)
      (deriv (deriv (robinGreenLeftBranch c n s)) u +
        (n : ℝ)/2 * Real.exp ((n : ℝ)*(u-s))) (Iic s) u := by
    intro u hu
    have h1 := ((contDiff_infty_iff_deriv.mp (robinGreenLeftBranch_contDiff c n s)).2.differentiable (by simp) u).hasDerivAt
    have h2 := ((((hasDerivAt_id u).sub_const s).const_mul (n : ℝ)).exp).div_const 2
    apply ((h1.add h2).hasDerivWithinAt.congr_of_mem _ hu).congr_deriv
    · simp only [id_eq]; ring
    · intro v hv
      have hvle : v ≤ s := hv
      simp only [Pi.add_apply, id_eq, greenRegularizedRadialDerivative, if_pos hvle, abs_of_nonpos (sub_nonpos.mpr hvle), neg_mul_neg]
  have hR : ∀ u ∈ Ici s, HasDerivWithinAt (greenRegularizedRadialDerivative c n s)
      (deriv (deriv (robinGreenRightBranch c n s)) u +
        (n : ℝ)/2 * Real.exp (-(n : ℝ)*(u-s))) (Ici s) u := by
    intro u hu
    have h1 := ((contDiff_infty_iff_deriv.mp (robinGreenRightBranch_contDiff c n s)).2.differentiable (by simp) u).hasDerivAt
    have h2 := ((((hasDerivAt_id u).sub_const s).const_mul (-(n : ℝ))).exp).div_const 2
    apply ((h1.sub h2).hasDerivWithinAt.congr_of_mem _ hu).congr_deriv
    · simp only [id_eq]; ring
    · intro v hv
      have hvle : s ≤ v := hv
      by_cases heq : v = s
      · subst v
        simp only [Pi.sub_apply, id_eq, greenRegularizedRadialDerivative, le_refl, if_true, sub_self, abs_zero, mul_zero, Real.exp_zero]
        linarith [robinGreenBranches_derivative_jump hc hc1 hd n s]
      · have hv' : ¬ v ≤ s := not_le.mpr (lt_of_le_of_ne hvle (Ne.symm heq))
        simp only [Pi.sub_apply, id_eq, greenRegularizedRadialDerivative, if_neg hv', abs_of_nonneg (sub_nonneg.mpr hvle)]
  rcases lt_trichotomy t s with ht | rfl | ht
  · simpa [greenRegularizedRadialSecond, ht.le] using (hL t ht.le).hasDerivAt (Iic_mem_nhds ht)
  · have hl := hL t (by simp)
    have hr := hR t (by simp)
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hl hr
    rw [← robinGreenBranches_second_derivative_match c n t] at hr
    have hh := hl.union hr
    simpa [greenRegularizedRadialSecond] using hh
  · simpa [greenRegularizedRadialSecond, not_le.mpr ht] using (hR t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Every original positive regularized coefficient is C2 across its
source, including the exceptional first Fourier frequency. -/
theorem greenRegularizedCoefficient_contDiff_two {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ContDiff ℝ 2 (fun t => robinGreenDirectRegularizedCoefficient c n t s) := by
  have h1 : ContDiff ℝ 1 (greenRegularizedRadialDerivative c n s) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (greenRegularizedRadialDerivative_hasDerivAt hc hc1 hd n s t).differentiableAt, ?_⟩
    have he : deriv (greenRegularizedRadialDerivative c n s) = greenRegularizedRadialSecond c n s :=
      funext (fun t => (greenRegularizedRadialDerivative_hasDerivAt hc hc1 hd n s t).deriv)
    rw [he]
    exact greenRegularizedRadialSecond_continuous c n s
  have he : deriv (fun t => robinGreenDirectRegularizedCoefficient c n t s) =
      greenRegularizedRadialDerivative c n s :=
    funext (fun t => (greenRegularizedCoefficient_hasDerivAt hc hc1 hd hn s t).deriv)
  rw [show (2 : ℕ∞ω) = 1+1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (greenRegularizedCoefficient_hasDerivAt hc hc1 hd hn s t).differentiableAt, by simp, ?_⟩
  rwa [he]

/-- The two-variable original regularized mode is C2 through the pole. -/
theorem greenRegularizedHigherMode_contDiff_two {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ContDiff ℝ 2 (greenRegularizedHigherMode c n s) := by
  have hR : ContDiff ℝ 2 (fun x : ℝ × ℝ => robinGreenDirectRegularizedCoefficient c n x.1 s) :=
    (greenRegularizedCoefficient_contDiff_two hc hc1 hd hn s).comp contDiff_fst
  have hA : ContDiff ℝ 2 (fun x : ℝ × ℝ => Real.cos ((n : ℝ) * x.2)) := by fun_prop
  have hh := ((contDiff_const (c := (2 : ℝ))).mul hR).mul hA
  have he : greenRegularizedHigherMode c n s =
      (fun x : ℝ × ℝ => (2 : ℝ) * robinGreenDirectRegularizedCoefficient c n x.1 s *
        Real.cos ((n : ℝ) * x.2)) := by
    funext x
    unfold greenRegularizedHigherMode robinGreenDirectRegularizedCoefficient
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  exact hh

end SteklovLean.Realization.Finite


