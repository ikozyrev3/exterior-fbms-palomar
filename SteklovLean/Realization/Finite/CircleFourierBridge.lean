module

public import SteklovLean.CatenoidFourierSynthesis
public import SteklovLean.Realization.Finite.AngularFourierUniformSeries
public import SteklovLean.Realization.Finite.PolePairingContinuity

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual smooth periodic real test lifted to the NATIVE circle,
with complex values only to use Mathlib's Fourier reconstruction theorem. -/
def complexAngularCircle (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) :
    C(AddCircle (2 * Real.pi), ℂ) where
  toFun := (show Function.Periodic (fun θ : ℝ => (f (t, θ) : ℂ)) (2 * Real.pi) from
    fun θ => congrArg Complex.ofReal (hp t θ)).lift
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    change Continuous (fun θ : ℝ => (f (t, θ) : ℂ))
    exact Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_const.prodMk continuous_id))

@[simp] theorem complexAngularCircle_coe (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t θ : ℝ) :
    complexAngularCircle f hf hp t (θ : AddCircle (2 * Real.pi)) = (f (t, θ) : ℂ) := rfl

/-- Exact period-2π normalization of Mathlib's native Fourier character. -/
theorem native_fourier_two_pi (n : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- Mathlib's normalized native-circle coefficient is the literal angular
Lebesgue integral with 1/(2π), on the original actual periodic test. -/
theorem complexAngularCircle_fourierCoeff_integral (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) (n : ℤ) :
    fourierCoeff (complexAngularCircle f hf hp t) n =
      ((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in Icc 0 (2 * Real.pi),
        Complex.exp (((-(n : ℝ)) * θ : ℝ) * Complex.I) * (f (t, θ) : ℂ)) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, native_fourier_two_pi, complexAngularCircle_coe, Int.cast_neg,
    smul_eq_mul, one_div, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_Icc_eq_integral_Ioc]


/-- Explicit real and imaginary moments of the ACTUAL native coefficient. -/
theorem complexAngularCircle_fourierCoeff_formula (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) (n : ℤ) :
    fourierCoeff (complexAngularCircle f hf hp t) n = ((2 * Real.pi)⁻¹ : ℝ) •
      (((∫ θ in Icc 0 (2 * Real.pi), f (t, θ) * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) -
        ((∫ θ in Icc 0 (2 * Real.pi), f (t, θ) * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
  rw [complexAngularCircle_fourierCoeff_integral]
  have he : (fun θ : ℝ => Complex.exp (((-(n : ℝ)) * θ : ℝ) * Complex.I) * (f (t, θ) : ℂ)) =
      fun θ : ℝ => ((f (t, θ) * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) -
        ((f (t, θ) * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    funext θ
    rw [Complex.exp_ofReal_mul_I]
    simp only [neg_mul, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [he]
  have hbase : Continuous (fun θ : ℝ => f (t, θ)) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hc : Integrable (fun θ : ℝ => ((f (t, θ) * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ))
      (volume.restrict (Icc 0 (2 * Real.pi))) :=
    (Complex.continuous_ofReal.comp (hbase.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).integrableOn_Icc
  have hs : Integrable (fun θ : ℝ => ((f (t, θ) * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ))
      (volume.restrict (Icc 0 (2 * Real.pi))) :=
    (Complex.continuous_ofReal.comp (hbase.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).integrableOn_Icc
  rw [integral_sub hc (hs.mul_const Complex.I), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

theorem angularFourierCoefficient_cosine_integral (f : ℝ × ℝ → ℝ) (n : ℕ) (t : ℝ) :
    angularFourierCoefficient f (some (false, n)) t = Real.pi⁻¹ *
      ∫ θ in Icc 0 (2 * Real.pi), f (t, θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
  unfold angularFourierCoefficient angularFourierWeight
  have he : (fun θ : ℝ => f (t, θ) * (Real.pi⁻¹ * Real.cos (((n + 1 : ℕ) : ℝ) * θ))) =
      fun θ : ℝ => Real.pi⁻¹ * (f (t, θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) := by funext θ; ring
  rw [he, integral_const_mul]

theorem angularFourierCoefficient_sine_integral (f : ℝ × ℝ → ℝ) (n : ℕ) (t : ℝ) :
    angularFourierCoefficient f (some (true, n)) t = Real.pi⁻¹ *
      ∫ θ in Icc 0 (2 * Real.pi), f (t, θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  unfold angularFourierCoefficient angularFourierWeight
  have he : (fun θ : ℝ => f (t, θ) * (Real.pi⁻¹ * Real.sin (((n + 1 : ℕ) : ℝ) * θ))) =
      fun θ : ℝ => Real.pi⁻¹ * (f (t, θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) := by funext θ; ring
  rw [he, integral_const_mul]

/-- Exact positive complex/real coefficient normalization and sign. -/
theorem complexAngularCircle_fourierCoeff_positive (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) (n : ℕ) :
    fourierCoeff (complexAngularCircle f hf hp t) ((n + 1 : ℕ) : ℤ) =
      ((angularFourierCoefficient f (some (false, n)) t : ℂ) -
        (angularFourierCoefficient f (some (true, n)) t : ℂ) * Complex.I) / 2 := by
  rw [complexAngularCircle_fourierCoeff_formula, angularFourierCoefficient_cosine_integral,
    angularFourierCoefficient_sine_integral]
  simp only [Int.cast_natCast, Complex.real_smul]
  push_cast
  field_simp


theorem complexAngularCircle_fourierCoeff_neg (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) (n : ℤ) :
    fourierCoeff (complexAngularCircle f hf hp t) (-n) =
      star (fourierCoeff (complexAngularCircle f hf hp t) n) := by
  rw [complexAngularCircle_fourierCoeff_formula, complexAngularCircle_fourierCoeff_formula]
  simp only [Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, mul_neg, integral_neg,
    Complex.ofReal_neg, Complex.real_smul, Complex.star_def, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]

theorem complexAngularCircle_fourierCoeff_zero (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) :
    fourierCoeff (complexAngularCircle f hf hp t) 0 = (angularFourierCoefficient f none t : ℂ) := by
  rw [complexAngularCircle_fourierCoeff_formula]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, integral_zero, Complex.ofReal_zero, sub_zero, Complex.real_smul,
    angularFourierCoefficient, angularFourierWeight, integral_mul_const, Complex.ofReal_mul]
  ring

theorem angularFourierCoefficient_positive_abs_summable {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) (harmonic : Bool) :
    Summable (fun n : ℕ => |angularFourierCoefficient f (some (harmonic, n)) t|) := by
  apply (angularFourierCoefficient_twice_weighted_summable hf hp t harmonic).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro n
  have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq
    (abs_nonneg (angularFourierCoefficient f (some (harmonic, n)) t))

/-- Genuine absolute summability of Mathlib's native complex coefficients,
derived from the ACTUAL real coefficient decay and exact normalizations. -/
theorem complexAngularCircle_fourierCoeff_abs_summable (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t : ℝ) :
    Summable (fun n : ℤ => ‖fourierCoeff (complexAngularCircle f hf hp t) n‖) := by
  have hA := angularFourierCoefficient_positive_abs_summable hf hp t false
  have hB := angularFourierCoefficient_positive_abs_summable hf hp t true
  have hb : Summable (fun n : ℕ => (|angularFourierCoefficient f (some (false, n)) t| +
      |angularFourierCoefficient f (some (true, n)) t|) / 2) := (hA.add hB).div_const 2
  have hpos : Summable (fun n : ℕ => ‖fourierCoeff (complexAngularCircle f hf hp t) ((n + 1 : ℕ) : ℤ)‖) := by
    apply hb.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [complexAngularCircle_fourierCoeff_positive, norm_div]
    have hn := norm_sub_le (angularFourierCoefficient f (some (false, n)) t : ℂ)
      ((angularFourierCoefficient f (some (true, n)) t : ℂ) * Complex.I)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one] at hn
    simpa only [Complex.norm_two] using div_le_div_of_nonneg_right hn (by norm_num : (0 : ℝ) ≤ 2)
  have hneg : Summable (fun n : ℕ => ‖fourierCoeff (complexAngularCircle f hf hp t) (-((n + 1 : ℕ) : ℤ))‖) := by
    simpa only [complexAngularCircle_fourierCoeff_neg, norm_star] using hpos
  exact Summable.of_add_one_of_neg_add_one hpos hneg

/-- Exact pairing of positive and negative native character contributions. -/
theorem complexAngularCircle_fourier_pair (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t θ : ℝ) (n : ℕ) :
    fourierCoeff (complexAngularCircle f hf hp t) ((n + 1 : ℕ) : ℤ) *
        fourier (T := 2 * Real.pi) ((n + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi)) +
      fourierCoeff (complexAngularCircle f hf hp t) (-((n + 1 : ℕ) : ℤ)) *
        fourier (T := 2 * Real.pi) (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * Real.pi)) =
      (angularFourierPairedTerm f n t θ : ℂ) := by
  rw [complexAngularCircle_fourierCoeff_neg, complexAngularCircle_fourierCoeff_positive,
    fourier_neg, native_fourier_two_pi]
  simp only [Int.cast_natCast, Complex.exp_ofReal_mul_I, Complex.star_def,
    map_div₀, map_sub, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  unfold angularFourierPairedTerm
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring


/-- ACTUAL Fourier reconstruction of every jointly smooth periodic test.
The native circle theorem is applied only after ACTUAL absolute coefficient
summability and exact positive/negative normalization have been proved. -/
theorem angularFourierReconstruction_eq_original {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (t θ : ℝ) :
    angularFourierReconstruction f t θ = f (t, θ) := by
  have hC : Summable (fourierCoeff (complexAngularCircle f hf hp t)) :=
    Summable.of_norm (complexAngularCircle_fourierCoeff_abs_summable f hf hp t)
  have hF : HasSum (fun n : ℤ => fourierCoeff (complexAngularCircle f hf hp t) n *
      fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi))) (f (t, θ) : ℂ) := by
    simpa only [smul_eq_mul, complexAngularCircle_coe] using
      has_pointwise_sum_fourier_series_of_summable hC (θ : AddCircle (2 * Real.pi))
  let a : ℤ → ℂ := fun n => fourierCoeff (complexAngularCircle f hf hp t) n *
    fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi))
  have hs : Summable a := hF.summable
  have hposinj : Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := by
    intro m n h
    exact Nat.succ_injective (Int.ofNat.inj h)
  have hpos : Summable (fun n : ℕ => a ((n + 1 : ℕ) : ℤ)) := hs.comp_injective hposinj
  have hneginj : Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := by
    intro m n h
    exact Nat.succ_injective (Int.ofNat.inj (neg_injective h))
  have hneg : Summable (fun n : ℕ => a (-((n + 1 : ℕ) : ℤ))) := hs.comp_injective hneginj
  have he : (∑' n : ℤ, a n) = a 0 + ∑' n : ℕ, (a ((n + 1 : ℕ) : ℤ) + a (-((n + 1 : ℕ) : ℤ))) := by
    have hg : (∑' n : ℤ, a n) = (∑' n : ℕ, a ((n + 1 : ℕ) : ℤ)) + a 0 +
        ∑' n : ℕ, a (-((n + 1 : ℕ) : ℤ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tsum_of_add_one_of_neg_add_one hpos hneg
    rw [hg, hpos.tsum_add hneg]
    abel
  have ha0 : a 0 = (angularFourierCoefficient f none t : ℂ) := by
    dsimp only [a]
    rw [fourier_zero, mul_one, complexAngularCircle_fourierCoeff_zero]
  have hpair : (fun n : ℕ => a ((n + 1 : ℕ) : ℤ) + a (-((n + 1 : ℕ) : ℤ))) =
      fun n : ℕ => (angularFourierPairedTerm f n t θ : ℂ) := by
    funext n
    exact complexAngularCircle_fourier_pair f hf hp t θ n
  rw [ha0, hpair, ← Complex.ofReal_tsum, ← Complex.ofReal_add] at he
  have hreal : (angularFourierReconstruction f t θ : ℂ) = (f (t, θ) : ℂ) := he.symm.trans hF.tsum_eq
  exact Complex.ofReal_injective hreal


theorem angularPartial_second_eq_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    angularPartial (angularPartial f) (t, θ) = deriv (deriv (fun φ => f (t, φ))) θ := by
  have he : deriv (fun φ => f (t, φ)) = fun φ => angularPartial f (t, φ) := by
    funext φ
    exact (angularPartial_hasDerivAt hf t φ).deriv
  rw [he]
  exact (angularPartial_hasDerivAt (angularPartial_contDiff hf) t θ).deriv.symm

theorem radialPartial_second_eq_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    radialPartial (radialPartial f) (t, θ) = deriv (deriv (fun r => f (r, θ))) t := by
  have he : deriv (fun r => f (r, θ)) = fun r => radialPartial f (r, θ) := by
    funext r
    exact (radialPartial_hasDerivAt hf r θ).deriv
  rw [he]
  exact (radialPartial_hasDerivAt (radialPartial_contDiff hf) t θ).deriv.symm

/-- Uniform convergence of the CONCRETE coefficient partial sums to the
ORIGINAL arbitrary smooth periodic test, on the whole physical strip. -/
theorem angularFourierPartialSum_uniform_original {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    TendstoUniformlyOn (fun N (x : ℝ × ℝ) => angularFourierPartialSum f N x.1 x.2) f atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} := by
  simpa only [angularFourierReconstruction_eq_original hf hp] using
    angularFourierPartialSum_uniform_reconstruction hf hp a b

theorem angularFourierPartialSum_angular_second_uniform_original {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    TendstoUniformlyOn (fun N (x : ℝ × ℝ) => deriv (deriv (fun θ => angularFourierPartialSum f N x.1 θ)) x.2)
      (fun x : ℝ × ℝ => deriv (deriv (fun θ => f (x.1, θ))) x.2) atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} := by
  have hd := angularPartial_contDiff hf
  have hp1 := angularPartial_periodic hf hp
  simpa only [angularFourierReconstruction_eq_original (angularPartial_contDiff hd)
      (angularPartial_periodic hd hp1), angularPartial_second_eq_deriv hf] using
    angularFourierPartialSum_angular_second_uniform hf hp a b

theorem angularFourierPartialSum_radial_second_uniform_original {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    TendstoUniformlyOn (fun N (x : ℝ × ℝ) => deriv (deriv (fun t => angularFourierPartialSum f N t x.2)) x.1)
      (fun x : ℝ × ℝ => deriv (deriv (fun t => f (t, x.2))) x.1) atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} := by
  have hd := radialPartial_contDiff hf
  have hp1 := radialPartial_periodic hf hp
  simpa only [angularFourierReconstruction_eq_original (radialPartial_contDiff hd)
      (radialPartial_periodic hd hp1), radialPartial_second_eq_deriv hf] using
    angularFourierPartialSum_radial_second_uniform hf hp a b

/-- The ACTUAL Jacobi operators of the ACTUAL Fourier partial sums
converge uniformly to the operator on the ORIGINAL periodic test. -/
theorem angularFourierPartialSum_cylinderJacobi_uniform {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    TendstoUniformlyOn (fun N (x : ℝ × ℝ) => cylinderJacobi (angularFourierPartialSum f N) x.1 x.2)
      (fun x : ℝ × ℝ => cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2) atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} :=
  cylinderJacobi_tendstoUniformlyOn_of_second_derivs
    (angularFourierPartialSum_uniform_original hf hp a b)
    (angularFourierPartialSum_radial_second_uniform_original hf hp a b)
    (angularFourierPartialSum_angular_second_uniform_original hf hp a b)

/-- Continuity of the actual Jacobi weight is derived from joint
smoothness, for use in the proved full-field L1/Fubini limit theorem. -/
theorem cylinderJacobi_continuous_of_joint_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x : ℝ × ℝ => cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2) := by
  have hr := (radialPartial_contDiff (radialPartial_contDiff hf)).continuous
  have hθ := (angularPartial_contDiff (angularPartial_contDiff hf)).continuous
  have hpot : Continuous (fun x : ℝ × ℝ => (2 : ℝ) / Real.cosh x.1 ^ 2) :=
    continuous_const.div ((Real.continuous_cosh.comp continuous_fst).pow 2)
      (fun x => pow_ne_zero _ (Real.cosh_pos x.1).ne')
  have he : (fun x : ℝ × ℝ => cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2) =
      fun x : ℝ × ℝ => radialPartial (radialPartial f) x + angularPartial (angularPartial f) x +
        (2 / Real.cosh x.1 ^ 2) * f x := by
    funext x
    rw [radialPartial_second_eq_deriv hf, angularPartial_second_eq_deriv hf]
    rfl
  rw [he]
  exact (hr.add hθ).add (hpot.mul hf.continuous)

end SteklovLean.Realization.Finite


