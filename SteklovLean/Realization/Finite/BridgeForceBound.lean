module

public import SteklovLean.Realization.Finite.ArticleBridgeEdgePositivity
public import SteklovLean.Realization.Finite.BridgeForceEdge

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1600000

theorem force_flux_bounds {χ : ℝ → ℝ} (hc : Continuous χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {s : ℝ} (h : 0 ≤ s) : 0 ≤ forceFlux χ s ∧ forceFlux χ s ≤ 1/(2*Real.pi) := by
  let f := fun x => forceSource χ x / Real.cosh x
  have hf : Continuous f := by
    unfold f forceSource
    fun_prop (disch := exact fun x => (Real.cosh_pos x).ne')
  have hp (x : ℝ) : 0 ≤ f x := by
    unfold f forceSource
    have := hn x
    positivity
  refine ⟨intervalIntegral.integral_nonneg h (fun x _ => hp x),?_⟩
  have ht := force_flux_tail hc he hs hm (le_max_left (1:ℝ) s)
  change (∫ x in (0:ℝ)..max 1 s, f x) = _ at ht
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s)
    (hf.intervalIntegrable s (max 1 s))] at ht
  exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg (le_max_right 1 s)
    (fun x _ => hp x))).trans_eq ht

theorem force_W_bound {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (σ : ℝ) : |4*Real.pi*forceW χ σ| ≤ 2*Real.cosh σ := by
  have he' : forceW χ |σ| = forceW χ σ := by
    rcases le_total 0 σ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,force_W_even he]
  rw [← he',← Real.cosh_abs σ]
  generalize hx : |σ| = s
  have h : 0 ≤ s := hx ▸ abs_nonneg σ
  let g := fun x => (Real.sinh x * Real.cosh x + x)/(4*Real.pi)
  let f := fun x => Real.cosh x ^ 2 * forceFlux χ x
  let u := fun x => Real.cosh x ^ 2 * (1/(2*Real.pi))
  have hf : Continuous f := (Real.continuous_cosh.pow 2).mul (force_flux_smooth hc).continuous
  have hu : Continuous u := (Real.continuous_cosh.pow 2).mul continuous_const
  have hd (x : ℝ) (_ : x ∈ uIcc 0 s) : HasDerivAt g (u x) x := by
    apply ((((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).add
      (hasDerivAt_id' x)).div_const (4*Real.pi)).congr_deriv
    unfold u
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have h0 : 0 ≤ forceNumerator χ s :=
    intervalIntegral.integral_nonneg h (fun x hx => mul_nonneg (sq_nonneg _)
      (force_flux_bounds hc.continuous he hs hn hm hx.1).1)
  have h1 : forceNumerator χ s ≤ g s := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hu.intervalIntegrable 0 s)
    rw [show g 0 = 0 by simp [g],sub_zero] at hi
    exact (intervalIntegral.integral_mono_on h (hf.intervalIntegrable 0 s)
      (hu.intervalIntegrable 0 s) (fun x hx => mul_le_mul_of_nonneg_left
        (force_flux_bounds hc.continuous he hs hn hm hx.1).2 (sq_nonneg _))).trans_eq hi
  have hp := Real.cosh_pos s
  unfold forceW
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi*(forceNumerator χ s / Real.cosh s))]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hp.le)
    (by positivity : 0 ≤ 4*Real.pi)).trans
  unfold g
  field_simp
  have hs' := (Real.sinh_lt_cosh s).le
  nlinarith [Real.self_le_sinh_iff.mpr h,Real.one_le_cosh s,
    mul_le_mul_of_nonneg_right hs' hp.le]

theorem force_radial_shift {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a : ℝ} (ha : 0 < a) (b c σ φ : ℝ) :
    |forceHeight χ a b c σ φ / Real.cosh σ| ≤ 2*a*(|b|+|c|) := by
  have hp := Real.cosh_pos σ
  have hl : |b*Real.cos φ+c*Real.sin φ| ≤ |b|+|c| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  unfold forceHeight forceAngle
  rw [show forceW χ σ * (4*Real.pi*a*(b*Real.cos φ+c*Real.sin φ)) =
    (4*Real.pi*forceW χ σ)*a*(b*Real.cos φ+c*Real.sin φ) by ring,
    abs_mul,abs_mul,abs_of_pos ha]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (force_W_bound hc he hs hn hm σ) ha.le)
    hl (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem forced_factor_bounds {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c σ φ : ℝ} (ha : 0 < a) (hk : a*(10+|k|/4) ≤ 1/2) (hb : |c| ≤ 1/8)
    (hφ : |φ| ≤ Real.pi/2) :
    a*Real.cosh σ/4 ≤ forcedFactor χ a k c σ φ ∧
      forcedFactor χ a k c σ φ ≤ 2*a*Real.cosh σ := by
  have hp := Real.cosh_pos σ
  have hd := (articleHalfBridge_half_angle_dimensionless_correction_le a k σ φ |k|
    ha le_rfl hφ).trans hk
  have hh := abs_le.mp (show |a*(Real.cosh σ)⁻¹^2*articleHalfBridgeNormalCoefficient k σ φ| ≤ 1/2 by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a*(Real.cosh σ)⁻¹^2)]
    exact hd)
  have hδ := force_radial_shift hc he hs hn hm ha 0 c σ φ
  rw [abs_zero,zero_add] at hδ
  have hh' := abs_le.mp (hδ.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
  unfold forcedFactor
  rw [articleHalfBridgeXFactor_eq_dimensionless_correction]
  have hl := mul_le_mul_of_nonneg_left hh.1 (mul_pos ha hp).le
  have hu := mul_le_mul_of_nonneg_left hh.2 (mul_pos ha hp).le
  constructor <;> nlinarith [Real.one_le_cosh σ,hh'.1,hh'.2]

end SteklovLean.Realization.Finite.BridgeScale


