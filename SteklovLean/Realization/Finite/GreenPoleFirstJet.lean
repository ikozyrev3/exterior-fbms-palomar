module

public import Mathlib.Analysis.Distribution.TestFunction
public import SteklovLean.Realization.Finite.RobinGreenClassicalBranches

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual absolute radial displacement has left derivative -1 on its
full left domain, including the source point. -/
theorem abs_sub_hasDerivWithinAt_left (s : ℝ) :
    HasDerivWithinAt (fun t : ℝ => |t - s|) (-1) (Iic s) s := by
  have hh := ((hasDerivAt_const s s).sub (hasDerivAt_id s)).hasDerivWithinAt (s := Iic s)
  simp only [zero_sub] at hh
  apply hh.congr_of_mem _ (Set.mem_Iic.mpr le_rfl)
  intro t ht
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  simp only [Pi.sub_apply, id_eq]
  ring

theorem abs_sub_hasDerivWithinAt_right (s : ℝ) :
    HasDerivWithinAt (fun t : ℝ => |t - s|) 1 (Ici s) s := by
  have hh := ((hasDerivAt_id s).sub_const s).hasDerivWithinAt (s := Ici s)
  apply hh.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
  intro t ht
  exact abs_of_nonneg (sub_nonneg.mpr ht)

/-- A unit Green jump is cancelled by the ACTUAL half absolute displacement.
The resulting derivative is the arithmetic mean of the two genuine traces. -/
theorem hasDerivAt_sub_half_abs_of_unit_jump {f : ℝ → ℝ} {l r s : ℝ}
    (hL : HasDerivWithinAt f l (Iic s) s) (hR : HasDerivWithinAt f r (Ici s) s)
    (hjump : r - l = 1) :
    HasDerivAt (fun t => f t - |t - s| / 2) ((l + r) / 2) s := by
  have hl := hL.sub ((abs_sub_hasDerivWithinAt_left s).div_const 2)
  have hr := hR.sub ((abs_sub_hasDerivWithinAt_right s).div_const 2)
  have hl' : HasDerivWithinAt (fun t => f t - |t - s| / 2) ((l + r) / 2) (Iic s) s :=
    hl.congr_deriv (by linarith)
  have hr' : HasDerivWithinAt (fun t => f t - |t - s| / 2) ((l + r) / 2) (Ici s) s :=
    hr.congr_deriv (by linarith)
  have hh := hl'.union hr'
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hh

/-- The extra exponential-vs-linear regularization has ACTUAL zero first
jet at the radial pole, despite the absolute value inside its formula. -/
theorem exp_abs_regularizer_hasDerivAt (a s : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun t => Real.exp (-a * |t - s|) / (2 * a) + |t - s| / 2) 0 s := by
  have hl := (((abs_sub_hasDerivWithinAt_left s).const_mul (-a)).exp.div_const (2 * a)).add
    ((abs_sub_hasDerivWithinAt_left s).div_const 2)
  have hr := (((abs_sub_hasDerivWithinAt_right s).const_mul (-a)).exp.div_const (2 * a)).add
    ((abs_sub_hasDerivWithinAt_right s).div_const 2)
  have hl' : HasDerivWithinAt (fun t => Real.exp (-a * |t - s|) / (2 * a) + |t - s| / 2) 0 (Iic s) s := by
    apply hl.congr_deriv
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul]
    field_simp
    ring
  have hr' : HasDerivWithinAt (fun t => Real.exp (-a * |t - s|) / (2 * a) + |t - s| / 2) 0 (Ici s) s := by
    apply hr.congr_deriv
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul]
    field_simp
    ring
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl'.union hr'

/-- The direct exponential logarithmic mode cancels a unit Green jump.
This proves an actual derivative, not a totalized deriv at a kink. -/
theorem hasDerivAt_add_direct_exponential_of_unit_jump {f : ℝ → ℝ} {l r s : ℝ}
    (hL : HasDerivWithinAt f l (Iic s) s) (hR : HasDerivWithinAt f r (Ici s) s)
    (hjump : r - l = 1) (a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun t => f t + Real.exp (-a * |t - s|) / (2 * a)) ((l + r) / 2) s := by
  have hh := (hasDerivAt_sub_half_abs_of_unit_jump hL hR hjump).add
    (exp_abs_regularizer_hasDerivAt a s ha)
  have he : (fun t => f t + Real.exp (-a * |t - s|) / (2 * a)) =
      (fun t => (f t - |t - s| / 2) +
        (Real.exp (-a * |t - s|) / (2 * a) + |t - s| / 2)) := by
    funext t
    ring
  rw [he]
  convert hh using 1 <;> first | rfl | simp only [add_zero]


/-- Original source coefficient plus only its direct logarithmic Fourier
mode. The reflected term is retained; no model coefficient is substituted. -/
def robinGreenDirectRegularizedCoefficient (c : ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  robinGreenCoefficient c n t s + Real.exp (-(n : ℝ) * |t - s|) / (2 * (n : ℝ))

/-- Every original POSITIVE frequency, including the exceptional n=1,
has an actual radial derivative THROUGH its pole after direct subtraction. -/
theorem robinGreenDirectRegularizedCoefficient_hasDerivAt_pole {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt (fun t => robinGreenDirectRegularizedCoefficient c n t s)
      ((deriv (robinGreenLeftBranch c n s) s + deriv (robinGreenRightBranch c n s) s) / 2) s := by
  apply hasDerivAt_add_direct_exponential_of_unit_jump
    (robinGreenCoefficient_hasDeriv_left c n s le_rfl)
    (robinGreenCoefficient_hasDeriv_right c n s le_rfl)
    (robinGreenBranches_derivative_jump hc hc1 hd n s) (n : ℝ)
  exact_mod_cast (show n ≠ 0 by omega)


/-- PROVED factorization of the actual diagonal and both actual smooth
branches, including the two exceptional frequencies. No kernel model is
introduced in place of the original source coefficient. -/
theorem robinGreenCoefficient_product_factorization (c : ℝ) (n : ℕ) :
    ∃ (a : ℝ) (u v : ℝ → ℝ), ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ t, robinGreenCoefficient c n t t = a * u t * v t) ∧
      (∀ s t, robinGreenLeftBranch c n s t = a * v s * u t) ∧
      (∀ s t, robinGreenRightBranch c n s t = a * u s * v t) := by
  cases n with
  | zero =>
    refine ⟨(criticality c)⁻¹, upsilon c, radialW, upsilon_contDiff c, radialW_contDiff, ?_, ?_, ?_⟩
    · intro t
      simp only [robinGreenCoefficient_zero, greenZeroKernel, min_self, max_self]
      ring
    · intro s t
      simp only [robinGreenLeftBranch]
      ring
    · intro s t
      simp only [robinGreenRightBranch]
      ring
  | succ n => cases n with
    | zero =>
      refine ⟨(-greenModeNu c 1)⁻¹, greenFirstRobin c, greenDecayingMode c 1,
        greenFirstRobin_contDiff c, greenDecayingMode_contDiff c 1, ?_, ?_, ?_⟩
      · intro t
        simp only [Nat.zero_add, robinGreenCoefficient_one, greenFirstKernel, min_self, max_self]
        ring
      · intro s t
        simp only [robinGreenLeftBranch]
        ring
      · intro s t
        simp only [robinGreenRightBranch]
        ring
    | succ n =>
      refine ⟨-(2 * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))⁻¹,
        greenRobinSolution c (n + 2), greenDecayingMode c (n + 2),
        greenRobinSolution_contDiff c (n + 2), greenDecayingMode_contDiff c (n + 2), ?_, ?_, ?_⟩
      · intro t
        simp only [robinGreenCoefficient_add_two, greenHigherKernel, min_self, max_self]
        ring
      · intro s t
        simp only [robinGreenLeftBranch]
        push_cast
        ring
      · intro s t
        simp only [robinGreenRightBranch]
        push_cast
        ring


/-- Differentiating the ACTUAL product diagonal gives the sum of the two
original branch derivatives, not an assumed half-diagonal principle. -/
theorem robinGreenCoefficient_diagonal_hasDerivAt (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => robinGreenCoefficient c n t t)
      (deriv (robinGreenLeftBranch c n s) s + deriv (robinGreenRightBranch c n s) s) s := by
  obtain ⟨a, u, v, hu, hv, hdiag, hleft, hright⟩ := robinGreenCoefficient_product_factorization c n
  have hL : robinGreenLeftBranch c n s = (fun t => (a * v s) * u t) := funext (hleft s)
  have hR : robinGreenRightBranch c n s = (fun t => (a * u s) * v t) := funext (hright s)
  rw [funext hdiag, hL, hR, deriv_const_mul_field, deriv_const_mul_field]
  have hh := ((((hu.differentiable (by simp)) s).hasDerivAt.const_mul a).mul
    (((hv.differentiable (by simp)) s).hasDerivAt))
  apply hh.congr_deriv
  ring


/-- Actual half-diagonal derivative for EACH original directly regularized
positive source mode, with no differentiability-of-the-sum assumption. -/
theorem robinGreenDirectRegularizedCoefficient_hasDerivAt_half_diagonal {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt (fun t => robinGreenDirectRegularizedCoefficient c n t s)
      ((1 / 2 : ℝ) * deriv (fun t => robinGreenCoefficient c n t t) s) s := by
  rw [(robinGreenCoefficient_diagonal_hasDerivAt c n s).deriv]
  exact (robinGreenDirectRegularizedCoefficient_hasDerivAt_pole hc hc1 hd hn s).congr_deriv (by ring)


/-- The two-variable first jet of EACH original directly regularized
Fourier mode. Both radial and angular approaches are covered by an actual
Frechet derivative; its angular component is proved zero. -/
theorem robinGreenDirectRegularizedMode_hasFDerivAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => robinGreenDirectRegularizedCoefficient c n x.1 s *
        Real.cos ((n : ℝ) * x.2))
      (((1 / 2 : ℝ) * deriv (fun t => robinGreenCoefficient c n t t) s) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  have hA := (robinGreenDirectRegularizedCoefficient_hasDerivAt_half_diagonal hc hc1 hd hn s).comp_hasFDerivAt (s, (0 : ℝ)) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hC : HasFDerivAt (fun x : ℝ × ℝ => Real.cos ((n : ℝ) * x.2))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (s, 0) := by
    have hh := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (s, (0 : ℝ)))).const_mul (n : ℝ)).cos
    change HasFDerivAt (fun x : ℝ × ℝ => Real.cos ((n : ℝ) * x.2))
      (-Real.sin ((n : ℝ) * 0) • ((n : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) at hh
    simpa only [mul_zero, Real.sin_zero, neg_zero, zero_smul] using hh
  have hh := hA.mul hC
  convert hh using 1 <;> first | rfl |
    simp only [Function.comp_def, mul_zero, Real.cos_zero, one_smul, smul_zero, zero_add]

/-- Exact positive-mode normalization appearing in the ORIGINAL pole field:
2G_n plus the direct exponential/n has the full diagonal derivative as its
radial first jet and zero angular first jet. -/
theorem robinGreenRenormalizedPoleMode_hasFDerivAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ =>
        (2 * robinGreenCoefficient c n x.1 s + Real.exp (-(n : ℝ) * |x.1 - s|) / (n : ℝ)) *
          Real.cos ((n : ℝ) * x.2))
      (deriv (fun t => robinGreenCoefficient c n t t) s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  have hh := (robinGreenDirectRegularizedMode_hasFDerivAt hc hc1 hd hn s).const_mul 2
  have he : (fun x : ℝ × ℝ =>
      (2 * robinGreenCoefficient c n x.1 s + Real.exp (-(n : ℝ) * |x.1 - s|) / (n : ℝ)) *
        Real.cos ((n : ℝ) * x.2)) =
      (fun x : ℝ × ℝ => 2 * (robinGreenDirectRegularizedCoefficient c n x.1 s *
        Real.cos ((n : ℝ) * x.2))) := by
    funext x
    unfold robinGreenDirectRegularizedCoefficient
    ring
  rw [he]
  convert hh using 1 <;> first | rfl |
    (simp only [smul_smul]; congr 1; ring)


end SteklovLean.Realization.Finite


