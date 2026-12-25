module

public import SteklovLean.Realization.Finite.BridgeForceBound
public import SteklovLean.Realization.Finite.BridgeForcePhysical

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1800000

def forcedRadius (half : Bool) (χ : ℝ → ℝ) (a k b c φ σ : ℝ) :=
  rawRadius half a k σ φ - forceHeight χ a b c σ φ / Real.cosh σ

theorem raw_radius_smooth (half : Bool) (a k : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => rawRadius half a k z.1 z.2) := by
  cases half <;>
    simp only [rawRadius,ite_true,Bool.false_eq_true,ite_false,articleFullBridgeRadialCoefficient,
      articleHalfBridgeRawHorizontalRadius,articleBridgeSphereCorrection,articleBridgeHalfA,
      articleBridgeHalfE,← Real.Angle.coe_nsmul,Real.Angle.cos_coe,Real.tanh_eq_sinh_div_cosh] <;>
    fun_prop (disch := exact fun x => (Real.cosh_pos _).ne')

theorem raw_radius_deriv (half : Bool) (a k σ φ : ℝ) (hφ : half = true → |φ| ≤ Real.pi/2) :
    |deriv (fun s => rawRadius half a k s φ) σ - a*Real.sinh σ| ≤ a^2*(14+3*|k|/4) := by
  cases half
  · let K := k/4*Real.Angle.cos (2 • (φ : Real.Angle))
    have he : (fun s => rawRadius false a k s φ) =
        fun s => a*Real.cosh s - a^2*K*(Real.sinh s/Real.cosh s^2) := by
      funext s
      simp only [rawRadius,Bool.false_eq_true,ite_false,articleFullBridgeRadialCoefficient,
        Real.tanh_eq_sinh_div_cosh,K,div_eq_mul_inv]
      ring
    have hd := (Real.differentiableAt_sinh.div (Real.differentiableAt_cosh.pow 2)
      (pow_ne_zero 2 (Real.cosh_pos σ).ne')).hasDerivAt
    change HasDerivAt (fun s => Real.sinh s / Real.cosh s ^ 2)
      (deriv (fun s => Real.sinh s / Real.cosh s ^ 2) σ) σ at hd
    rw [articleHalfBridge_deriv_sinh_div_cosh_sq] at hd
    have hk : |K| ≤ |k|/4 := by
      unfold K
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact mul_le_of_le_one_right (by positivity) (by rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe]; exact Real.abs_cos_le_one _)
    erw [he,(((Real.hasDerivAt_cosh σ).const_mul a).sub (hd.const_mul (a^2*K))).deriv,
      sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hk (sq_nonneg a))
      (articleHalfBridge_sinh_cosh_ratio_deriv_abs_le σ) (abs_nonneg _) (by positivity)).trans
    nlinarith [sq_nonneg a]
  · exact articleHalfBridgeRawHorizontalRadius_tail_deriv_deviation_abs_le a k σ φ
      (by rw [neg_div]; exact abs_le.mp (hφ rfl))

theorem force_shift_deriv {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (a b c φ σ : ℝ) :
    HasDerivAt (fun s => forceHeight χ a b c s φ / Real.cosh s)
      (forceFlux χ σ * forceAngle a b c φ -
        2*Real.tanh σ*(forceHeight χ a b c σ φ / Real.cosh σ)) σ := by
  have hp := Real.cosh_pos σ
  apply (((force_W_deriv hc σ).mul_const (forceAngle a b c φ)).div
    (Real.hasDerivAt_cosh σ) hp.ne').congr_deriv
  unfold forceHeight
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem forced_radius_smooth {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (half : Bool) (a k b c : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => forcedRadius half χ a k b c z.2 z.1) :=
  (raw_radius_smooth half a k).sub ((force_height_smooth hc a b c).div
    (Real.contDiff_cosh.comp contDiff_fst) (fun z => (Real.cosh_pos z.1).ne'))

theorem forced_deriv_lower {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {half : Bool} {a k b c σ φ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hφ : half = true → |φ| ≤ Real.pi/2) (hσ : 1 ≤ σ) :
    a*Real.sinh σ/2 ≤ deriv (forcedRadius half χ a k b c φ) σ := by
  have hr : DifferentiableAt ℝ (fun s => rawRadius half a k s φ) σ :=
    ((raw_radius_smooth half a k).comp (contDiff_id.prodMk (contDiff_const (c := φ)))).differentiable
      (by simp) σ
  have h := hr.hasDerivAt.sub (force_shift_deriv hc a b c φ σ)
  change HasDerivAt (forcedRadius half χ a k b c φ) _ σ at h
  rw [h.deriv,force_flux_tail hc.continuous he hs hm hσ]
  have h1 := (abs_le.mp (raw_radius_deriv half a k σ φ hφ)).1
  have h2 := force_radial_shift hc he hs hn hm ha b c σ φ
  have h3 : |2*Real.tanh σ*(forceHeight χ a b c σ φ / Real.cosh σ)| ≤ 2*(2*a*(|b|+|c|)) := by
    rw [abs_mul,abs_mul,abs_of_pos two_pos]
    exact mul_le_mul (mul_le_of_le_one_right two_pos.le (Real.abs_tanh_lt_one σ).le)
      h2 (abs_nonneg _) two_pos.le
  have h4 : 1/(2*Real.pi)*forceAngle a b c φ ≤ 2*a*(|b|+|c|) := by
    rw [show 1/(2*Real.pi)*forceAngle a b c φ = 2*a*(b*Real.cos φ+c*Real.sin φ) by
      unfold forceAngle; field_simp; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    · exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have h5 : 1 ≤ Real.sinh σ := hσ.trans (Real.self_le_sinh_iff.mpr (by linarith))
  nlinarith [(abs_le.mp h3).1,mul_le_mul_of_nonneg_left hk ha.le,
    mul_le_mul_of_nonneg_left hb ha.le,mul_le_mul_of_nonneg_left h5 ha.le]

end SteklovLean.Realization.Finite.BridgeScale


