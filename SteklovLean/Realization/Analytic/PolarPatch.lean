module

public import SteklovLean.Realization.Analytic.NearIdentity
public import SteklovLean.Realization.Analytic.ReparametrizedPatch

@[expose] public section

/-! **Polar coordinates at a cut.** `polarMap φ` is the change of coordinates from the patch of size `R/5` at the point `R e^{iφ}` of the cut to the logarithmic polar coordinates of size `1/40`:
the point `v` is `R e^{iφ} e^{(v₁ + i v₂)/40}`. The line `{v₁ = 0}` is the cut. The bounds do not depend on `φ` and `R`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- `e^{(v₁ + i v₂)/40}`. -/
def polarExp (v : ℝ × ℝ) : ℂ := Complex.exp (((1 / 40 : ℝ) : ℂ) * planeC v)

def polarMap (φ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := Complex.equivRealProdCLM (Complex.exp (φ * Complex.I) * ((5 : ℂ) * (polarExp v - 1)))

/-- The point in the coordinate of the centre. -/
theorem polarMap_point (φ R : ℝ) (v : ℝ × ℝ) :
    (R : ℂ) * Complex.exp (φ * Complex.I) + (R / 5 : ℝ) • planeC (polarMap φ v) = (R : ℂ) * Complex.exp (φ * Complex.I) * polarExp v := by
  have e : planeC (polarMap φ v) = Complex.exp (φ * Complex.I) * ((5 : ℂ) * (polarExp v - 1)) := Complex.equivRealProdCLM.symm_apply_apply _
  rw [e, Complex.real_smul]
  push_cast
  ring

theorem norm_polarExp (v : ℝ × ℝ) : ‖polarExp v‖ = Real.exp (v.1 / 40) := by
  rw [polarExp, Complex.norm_exp, Complex.re_ofReal_mul]
  congr 1
  change 1 / 40 * v.1 = v.1 / 40
  ring

theorem contDiff_polarExp {n : WithTop ℕ∞} : ContDiff ℝ n polarExp :=
  (contDiff_const.mul planeC.contDiff).cexp

/-- The rotation, as a map to the plane of norm at most one. -/
def turn (φ : ℝ) : ℂ →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (φ * Complex.I)))

theorem turn_apply_norm (φ : ℝ) (z : ℂ) : ‖turn φ z‖ ≤ ‖z‖ := by
  have h : ‖Complex.exp (φ * Complex.I) * z‖ = ‖z‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← h]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem mapsTo_polarMap (φ : ℝ) : MapsTo (polarMap φ) (ball 0 1) (ball 0 (1 / 2)) := fun v hv => by
  have hv := mem_ball_zero_iff.mp hv
  have h1 : ‖((1 / 40 : ℝ) : ℂ) * planeC v‖ < 1 / 20 := by
    have := (planeC.le_opNorm v).trans (mul_le_mul_of_nonneg_right planeC_norm (norm_nonneg v))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h2 := Complex.norm_exp_sub_one_le (h1.le.trans (by norm_num))
  rw [mem_ball_zero_iff]
  refine (turn_apply_norm φ ((5 : ℂ) * (polarExp v - 1))).trans_lt ?_
  rw [norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
  change ‖polarExp v - 1‖ ≤ _ at h2
  linarith

theorem planeJac_polarMap (φ : ℝ) (v : ℝ × ℝ) : planeJac (polarMap φ) v = (Real.exp (v.1 / 40) / 8) ^ 2 := by
  let a := Complex.exp (φ * Complex.I) * (polarExp v / 8)
  have d (x : ℝ × ℝ) : fderiv ℝ (polarMap φ) v x = Complex.equivRealProdCLM (a * planeC x) := by
    have h0 : HasFDerivAt (fun v => ((1 / 40 : ℝ) : ℂ) * planeC v) (((1 / 40 : ℝ) : ℂ) • planeC) v := planeC.hasFDerivAt.const_mul _
    have h1 := ((((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp v h0).sub_const 1).const_mul (5 : ℂ)
    have h2 := (turn φ).hasFDerivAt.comp v h1
    have h3 : fderiv ℝ (polarMap φ) v = _ := h2.fderiv
    rw [h3]
    change Complex.equivRealProdCLM (Complex.exp (φ * Complex.I) * ((5 : ℂ) * ((((1 / 40 : ℝ) : ℂ) * planeC x) * polarExp v))) = _
    congr 1
    simp only [a]
    push_cast
    ring
  have n : a.re * a.re + a.im * a.im = (Real.exp (v.1 / 40) / 8) ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    simp only [a]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_polarExp]
    norm_num
  rw [← n, planeJac, d, d]
  change (a * planeC (1, 0)).re * (a * planeC (0, 1)).im - (a * planeC (1, 0)).im * (a * planeC (0, 1)).re = _
  simp only [Complex.mul_re, Complex.mul_im, planeC_apply]
  ring

/-- **The bounds of the polar coordinates**, with one constant for all points of all cuts. -/
theorem polarMap_bounds : ∃ B : ℝ, 1 ≤ B ∧ ∀ φ : ℝ, C3Bound (ball 0 1) B (polarMap φ) ∧ ∀ p ∈ ball (0 : ℝ × ℝ) 1, 1 ≤ B * |planeJac (polarMap φ) p| := by
  let g := fun v => (5 : ℂ) * (polarExp v - 1)
  have cg : ContDiff ℝ 3 g := contDiff_const.mul (contDiff_polarExp.sub contDiff_const)
  have ex (j : ℕ) : ∃ K, ∀ v ∈ closedBall (0 : ℝ × ℝ) 1, j ≤ 3 → ‖iteratedFDeriv ℝ j g v‖ ≤ K := by
    by_cases hj : j ≤ 3
    · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn (cg.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj)).continuousOn
      exact ⟨K, fun v hv _ => hK v hv⟩
    · exact ⟨0, fun _ _ h => absurd h hj⟩
  choose K hK using ex
  have K0 (j) : 0 ≤ |K j| := abs_nonneg _
  let B := 100 + (|K 0| + |K 1| + |K 2| + |K 3|)
  have B64 : 100 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, by linarith, fun φ => ⟨?_, fun p hp => ?_⟩⟩
  · have : C3Bound (ball 0 1) B g := ⟨cg.contDiffOn, fun j hj v hv => (hK j v (ball_subset_closedBall hv) hj).trans ((le_abs_self _).trans (by
      have := K0 0; have := K0 1; have := K0 2; have := K0 3
      interval_cases j <;> simp only [B] <;> linarith))⟩
    exact this.clm isOpen_ball (turn φ) ((turn φ).opNorm_le_bound zero_le_one fun z => by rw [one_mul]; exact turn_apply_norm φ z)
  · rw [planeJac_polarMap, abs_of_nonneg (sq_nonneg _)]
    have h1 : -1 ≤ p.1 := (abs_le.mp ((norm_fst_le p).trans (mem_ball_zero_iff.mp hp).le)).1
    have h2 := Real.add_one_le_exp (p.1 / 40)
    have h3 : 1 / 10 ≤ Real.exp (p.1 / 40) / 8 := by linarith
    have h4 := pow_le_pow_left₀ (by norm_num) h3 2
    have h5 := mul_le_mul B64 h4 (by positivity) (by linarith)
    linarith

/-- **The comparison in polar coordinates at a cut.** If `Y'` is close to a patch of the critical catenoid on the part `E` of the unit patch, then the operators and the conormals along the arcs
`{v₁ = const}` are close, with a universal constant. -/
theorem closeCharts_polar : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (α c t θ r ε φ : ℝ) (Y' : ℝ × ℝ → ExteriorAmbient) (D E : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 →
    IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → 0 < c → c < 1 → (∀ v ∈ E, Real.artanh c ≤ t + r * v.1) → 0 ≤ α → α ≤ 1 → 0 < r → r ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → MapsTo (polarMap φ) D E →
    CloseCharts (annulusRadius c t * r) ε E (fun v => (patchPhase c t θ r v).1) Y' →
    ChartComparison α (annulusRadius c t * r) (C * ε) D (fun v => (patchPhase c t θ r (polarMap φ v)).1) (fun v => Y' (polarMap φ v)) ∧
    AuxComparison α (annulusRadius c t * r) (C * ε) D (fun v => (patchPhase c t θ r (polarMap φ v)).1) (fun v => Y' (polarMap φ v)) ∧
    RegularChart D (fun v => (patchPhase c t θ r (polarMap φ v)).1) ∧ RegularChart D fun v => Y' (polarMap φ v) := by
  obtain ⟨B, hB, bd⟩ := polarMap_bounds
  obtain ⟨ε₀, C, h0, hC, main⟩ := closeCharts_comp B hB
  refine ⟨ε₀, C, h0, hC, fun α c t θ r ε φ Y' D E hD hDc hDb hE hEc hEb c0 c1 hE' hα hα1 hr hr1 hε hε0 m h => ?_⟩
  obtain ⟨b1, b2⟩ := bd φ
  exact main α c t θ r ε Y' (polarMap φ) D E hD hDc hE hEc hEb c0 c1 hE' hα hα1 hr hr1 hε hε0 m ⟨b1.smooth.mono hDb, fun j hj p hp => b1.bound j hj p (hDb hp)⟩ (fun p hp => b2 p (hDb hp)) h


end Steklov.Realization.Analytic.Jets
