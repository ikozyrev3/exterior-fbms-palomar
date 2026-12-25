module

public import SteklovLean.Realization.Finite.AngularFourierCoefficients

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Periodicity of the actual scalar derivative follows by differentiating
the actual shift identity, with no endpoint condition as an input. -/
theorem scalar_periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  have he : (fun x : ℝ => f (x + T)) = f := funext hf
  intro x
  have hd := congrArg (fun g : ℝ → ℝ => deriv g x) he
  rwa [deriv_comp_add_const] at hd

/-- Actual second-derivative integration by parts on a full period.
All endpoint terms are derived from actual periodicity. -/
theorem periodic_second_deriv_pairing {f g : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : Function.Periodic f T) (hgp : Function.Periodic g T) :
    (∫ θ : ℝ in 0..T, deriv (deriv f) θ * g θ) =
      ∫ θ : ℝ in 0..T, f θ * deriv (deriv g) θ := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hdg := (contDiff_infty_iff_deriv.mp hg).2
  have hddf := (contDiff_infty_iff_deriv.mp hdf).2
  have hddg := (contDiff_infty_iff_deriv.mp hdg).2
  have hflux (θ : ℝ) : HasDerivAt (fun x => deriv f x * g x - f x * deriv g x)
      (deriv (deriv f) θ * g θ - f θ * deriv (deriv g) θ) θ := by
    convert (((hdf.differentiable (by simp) θ).hasDerivAt.mul
      (hg.differentiable (by simp) θ).hasDerivAt).sub
        ((hf.differentiable (by simp) θ).hasDerivAt.mul
          (hdg.differentiable (by simp) θ).hasDerivAt)) using 1 <;> first | rfl | ring
  have hleft : IntervalIntegrable (fun θ => deriv (deriv f) θ * g θ) volume 0 T :=
    (hddf.continuous.mul hg.continuous).intervalIntegrable 0 T
  have hright : IntervalIntegrable (fun θ => f θ * deriv (deriv g) θ) volume 0 T :=
    (hf.continuous.mul hddg.continuous).intervalIntegrable 0 T
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hflux θ) (hleft.sub hright)
  rw [intervalIntegral.integral_sub hleft hright] at hi
  have hfv : f T = f 0 := by simpa only [zero_add] using hfp 0
  have hgv : g T = g 0 := by simpa only [zero_add] using hgp 0
  have hfd : deriv f T = deriv f 0 := by simpa only [zero_add] using scalar_periodic_deriv hfp 0
  have hgd : deriv g T = deriv g 0 := by simpa only [zero_add] using scalar_periodic_deriv hgp 0
  rw [hfv, hgv, hfd, hgd] at hi
  linarith

/-- Actual angular partial derivative in direction (0,1). -/
def angularPartial (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ f x (0, 1)

theorem angularPartial_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularPartial f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem angularPartial_hasDerivAt {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    HasDerivAt (fun φ => f (t, φ)) (angularPartial f (t, θ)) θ := by
  have hline : HasDerivAt (fun φ : ℝ => (t, φ)) (0, 1) θ :=
    (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
  exact ((hf.differentiable (by simp) (t, θ)).hasFDerivAt.comp_hasDerivAt θ hline)

theorem angularPartial_periodic {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) :
    ∀ t, Function.Periodic (fun θ => angularPartial f (t, θ)) (2 * Real.pi) := by
  intro t
  have he : deriv (fun θ => f (t, θ)) = fun θ => angularPartial f (t, θ) := by
    funext θ
    exact (angularPartial_hasDerivAt hf t θ).deriv
  have hd := scalar_periodic_deriv (hp t)
  rwa [he] at hd

def angularFourierFrequency : Option (Bool × ℕ) → ℝ
  | none => 0
  | some (_, n) => (n + 1 : ℕ)

theorem angularFourierWeight_periodic (kind : Option (Bool × ℕ)) :
    Function.Periodic (angularFourierWeight kind) (2 * Real.pi) := by
  intro θ
  cases kind with
  | none => rfl
  | some kind =>
    rcases kind with ⟨b, n⟩
    have he : ((n + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
        ((n + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    cases b
    · dsimp only [angularFourierWeight]
      rw [he, Real.cos_add_nat_mul_two_pi]
    · dsimp only [angularFourierWeight]
      rw [he, Real.sin_add_nat_mul_two_pi]

theorem angularFourierWeight_second_deriv (kind : Option (Bool × ℕ)) (θ : ℝ) :
    deriv (deriv (angularFourierWeight kind)) θ =
      -(angularFourierFrequency kind) ^ 2 * angularFourierWeight kind θ := by
  cases kind with
  | none => simp [angularFourierWeight, angularFourierFrequency]
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · dsimp only [angularFourierWeight, angularFourierFrequency]
      rw [deriv_const_mul_field', deriv_const_mul_field, scaled_cosine_second_deriv]
      ring
    · dsimp only [angularFourierWeight, angularFourierFrequency]
      rw [deriv_const_mul_field', deriv_const_mul_field, scaled_sine_second_deriv]
      ring

/-- Exact eigenvalue identity for the ACTUAL coefficient integrals of
an arbitrary jointly smooth periodic test. -/
theorem angularFourierCoefficient_angular_second {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (kind : Option (Bool × ℕ)) (t : ℝ) :
    angularFourierCoefficient (angularPartial (angularPartial f)) kind t =
      -(angularFourierFrequency kind) ^ 2 * angularFourierCoefficient f kind t := by
  have hslice : ContDiff ℝ ∞ (fun θ => f (t, θ)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have he1 : deriv (fun θ => f (t, θ)) = fun θ => angularPartial f (t, θ) := by
    funext θ
    exact (angularPartial_hasDerivAt hf t θ).deriv
  have he2 : deriv (deriv (fun θ => f (t, θ))) = fun θ => angularPartial (angularPartial f) (t, θ) := by
    rw [he1]
    funext θ
    exact (angularPartial_hasDerivAt (angularPartial_contDiff hf) t θ).deriv
  have hi := periodic_second_deriv_pairing hslice (angularFourierWeight_contDiff kind) (hp t)
    (angularFourierWeight_periodic kind)
  rw [he2] at hi
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Icc_eq_integral_Ioc] at hi
  unfold angularFourierCoefficient
  rw [hi]
  have he : (fun θ : ℝ => f (t, θ) * deriv (deriv (angularFourierWeight kind)) θ) =
      fun θ : ℝ => (-(angularFourierFrequency kind) ^ 2) * (f (t, θ) * angularFourierWeight kind θ) := by
    funext θ
    rw [angularFourierWeight_second_deriv]
    ring
  rw [he, integral_const_mul]


/-- Fourth angular differentiation gives the exact n^4 coefficient factor. -/
theorem angularFourierCoefficient_angular_fourth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (kind : Option (Bool × ℕ)) (t : ℝ) :
    angularFourierCoefficient (angularPartial (angularPartial (angularPartial (angularPartial f)))) kind t =
      (angularFourierFrequency kind) ^ 4 * angularFourierCoefficient f kind t := by
  have hd := angularPartial_contDiff hf
  have hp1 := angularPartial_periodic hf hp
  have hdd := angularPartial_contDiff hd
  have hp2 := angularPartial_periodic hd hp1
  rw [angularFourierCoefficient_angular_second hdd hp2,
    angularFourierCoefficient_angular_second hf hp]
  ring

theorem angularFourierWeight_abs_bound (kind : Option (Bool × ℕ)) (θ : ℝ) :
    |angularFourierWeight kind θ| ≤ Real.pi⁻¹ := by
  cases kind with
  | none =>
    change |(2 * Real.pi)⁻¹| ≤ Real.pi⁻¹
    rw [abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))]
    exact inv_anti₀ Real.pi_pos (by linarith [Real.pi_pos])
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · change |Real.pi⁻¹ * Real.cos _| ≤ Real.pi⁻¹
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      exact mul_le_of_le_one_right (inv_pos.mpr Real.pi_pos).le (Real.abs_cos_le_one _)
    · change |Real.pi⁻¹ * Real.sin _| ≤ Real.pi⁻¹
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      exact mul_le_of_le_one_right (inv_pos.mpr Real.pi_pos).le (Real.abs_sin_le_one _)

/-- A uniform bound on an actual angular function bounds every normalized
coefficient, independently of frequency and harmonic kind. -/
theorem angularFourierCoefficient_abs_bound (f : ℝ × ℝ → ℝ) (kind : Option (Bool × ℕ)) (t : ℝ)
    {B : ℝ} (hB : ∀ θ ∈ Icc 0 (2 * Real.pi), |f (t, θ)| ≤ B) :
    |angularFourierCoefficient f kind t| ≤ 2 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  have hb : ∀ᵐ θ : ℝ ∂volume.restrict (Icc 0 (2 * Real.pi)),
      ‖f (t, θ) * angularFourierWeight kind θ‖ ≤ B * Real.pi⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB θ hθ) (angularFourierWeight_abs_bound kind θ) (abs_nonneg _) hB0
  have hi := norm_integral_le_of_norm_le (integrable_const (B * Real.pi⁻¹)) hb
  have hc : (∫ θ in Icc 0 (2 * Real.pi), B * Real.pi⁻¹) = 2 * B := by
    rw [setIntegral_const]
    simp only [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  rw [hc] at hi
  exact hi

/-- ACTUAL fourth-order Fourier decay, uniform in the radial parameter on
any compact interval, derived from the actual smooth periodic test. -/
theorem angularFourierCoefficient_uniform_fourth_decay {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ (harmonic : Bool) (n : ℕ),
      |angularFourierCoefficient f (some (harmonic, n)) t| ≤ M / (((n + 1 : ℕ) : ℝ) ^ 4) := by
  let g := angularPartial (angularPartial (angularPartial (angularPartial f)))
  have hg : ContDiff ℝ ∞ g := angularPartial_contDiff
    (angularPartial_contDiff (angularPartial_contDiff (angularPartial_contDiff hf)))
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hg.continuous.norm.continuousOn : ContinuousOn (fun x => ‖g x‖) (Icc a b ×ˢ Icc 0 (2 * Real.pi)))
  refine ⟨max 0 (2 * A), le_max_left _ _, ?_⟩
  intro t ht harmonic n
  have hbound : |angularFourierCoefficient g (some (harmonic, n)) t| ≤ 2 * A := by
    apply angularFourierCoefficient_abs_bound
    intro θ hθ
    exact hA (mem_image_of_mem _ ⟨ht, hθ⟩)
  have he := angularFourierCoefficient_angular_fourth hf hp (some (harmonic, n)) t
  change angularFourierCoefficient g (some (harmonic, n)) t =
    (((n + 1 : ℕ) : ℝ) ^ 4) * angularFourierCoefficient f (some (harmonic, n)) t at he
  rw [he, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)] at hbound
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 4)).mpr
  calc
    _ = (((n + 1 : ℕ) : ℝ) ^ 4) * |angularFourierCoefficient f (some (harmonic, n)) t| := mul_comm _ _
    _ ≤ 2 * A := hbound
    _ ≤ max 0 (2 * A) := le_max_right _ _


/-- Actual absolute summability after TWO angular derivatives, derived
from the proved fourth-order decay of the actual coefficient integrals. -/
theorem angularFourierCoefficient_twice_weighted_summable {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) (harmonic : Bool) :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2) *
      |angularFourierCoefficient f (some (harmonic, n)) t|) := by
  obtain ⟨M, hM0, hM⟩ := angularFourierCoefficient_uniform_fourth_decay hf hp t t
  have hP : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hb : Summable (fun n : ℕ => M / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using hP.mul_left M
  have hb' : Summable (fun n : ℕ => M / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    hb.comp_injective Nat.succ_injective
  apply hb'.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  have hcoef := hM t ⟨le_rfl, le_rfl⟩ harmonic n
  calc
    _ ≤ (((n + 1 : ℕ) : ℝ) ^ 2) * (M / (((n + 1 : ℕ) : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
    _ = M / (((n + 1 : ℕ) : ℝ) ^ 2) := by
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp

end SteklovLean.Realization.Finite


