module

public import SteklovLean.Realization.Finite.LogarithmicPoleRegularPart

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual normalized sinh divided difference, with its removable value. -/
def poleSinch (z : ℂ) : ℂ := dslope Complex.sinh 0 z

theorem poleSinch_zero : poleSinch 0 = 1 := by
  simp [poleSinch, dslope_same, Complex.deriv_sinh]

theorem poleSinch_mul (z : ℂ) : z * poleSinch z = Complex.sinh z := by
  simpa [poleSinch, smul_eq_mul] using sub_smul_dslope Complex.sinh 0 z

/-- The complex hyperbolic sine has exactly its expected imaginary-period
zero set. This is stated explicitly because the real `sinh_eq_zero` lemma
cannot be applied to the complex pole coordinates. -/
theorem complex_sinh_eq_zero_iff (z : ℂ) :
    Complex.sinh z = 0 ↔ ∃ k : ℤ, z = (k : ℂ) * (Real.pi : ℂ) * Complex.I := by
  have hz : z = (z / Complex.I) * Complex.I := by
    field_simp [Complex.I_ne_zero]
  constructor
  · intro h
    have hsprod : Complex.sin (z / Complex.I) * Complex.I = 0 := by
      rw [← Complex.sinh_mul_I, ← hz]
      exact h
    have hs : Complex.sin (z / Complex.I) = 0 :=
      (mul_eq_zero.mp hsprod).resolve_right Complex.I_ne_zero
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
    refine ⟨k, ?_⟩
    calc
      z = (z / Complex.I) * Complex.I := hz
      _ = ((k : ℂ) * (Real.pi : ℂ)) * Complex.I := by rw [hk]
  · rintro ⟨k, hk⟩
    rw [hk, Complex.sinh_mul_I]
    have hs : Complex.sin ((k : ℂ) * (Real.pi : ℂ)) = 0 :=
      Complex.sin_eq_zero_iff.mpr ⟨k, rfl⟩
    rw [hs, zero_mul]

/-- The actual flat coordinate displacement without its radial fold. -/
def poleComplexCoordinates (x : ℝ × ℝ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- The normalized sinh factor cannot vanish when the imaginary displacement
lies in the physical strip. The proof uses the exact complex zero set, not a
local Taylor approximation. -/
theorem poleSinch_ne_zero_of_im_le_pi (z : ℂ)
    (hθ : |z.im| ≤ Real.pi) : poleSinch (z / 2) ≠ 0 := by
  intro hzero
  have hsinh : Complex.sinh (z / 2) = 0 := by
    have hm := poleSinch_mul (z / 2)
    rw [hzero, mul_zero] at hm
    exact hm.symm
  obtain ⟨k, hk⟩ := complex_sinh_eq_zero_iff _ |>.mp hsinh
  have him : z.im / 2 = (k : ℝ) * Real.pi := by
    have hi := congrArg Complex.im hk
    simpa using hi
  have hkabs : |(k : ℝ)| < 1 := by
    have hmul : |(k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      calc
        |(k : ℝ) * Real.pi| = |z.im / 2| := by rw [← him]
        _ = |z.im| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ Real.pi / 2 := div_le_div_of_nonneg_right hθ (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul' : |(k : ℝ)| * Real.pi ≤ Real.pi / 2 := by
      simpa [abs_mul, abs_of_pos hpi] using hmul
    have hkhalf : |(k : ℝ)| ≤ (1 : ℝ) / 2 := by
      calc
        |(k : ℝ)| = (|(k : ℝ)| * Real.pi) / Real.pi := by field_simp
        _ ≤ (Real.pi / 2) / Real.pi := div_le_div_of_nonneg_right hmul' (le_of_lt hpi)
        _ = (1 : ℝ) / 2 := by field_simp
    linarith
  have hkzero : k = 0 := by
    have hcast : |(k : ℝ)| < (1 : ℝ) := hkabs
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hcast
    exact hcast
  have hq : z / 2 = 0 := by simpa [hkzero] using hk
  rw [hq, poleSinch_zero] at hzero
  norm_num at hzero

/-- The normalized sinh factor has no zero on the open strip of width
`4*pi`, the maximal zero-free strip around the physical fundamental period. -/
theorem poleSinch_ne_zero_of_im_lt_two_pi (z : ℂ)
    (hθ : |z.im| < 2 * Real.pi) : poleSinch (z / 2) ≠ 0 := by
  intro hzero
  have hsinh : Complex.sinh (z / 2) = 0 := by
    have hm := poleSinch_mul (z / 2)
    rw [hzero, mul_zero] at hm
    exact hm.symm
  obtain ⟨k, hk⟩ := complex_sinh_eq_zero_iff _ |>.mp hsinh
  have him : z.im / 2 = (k : ℝ) * Real.pi := by
    have hi := congrArg Complex.im hk
    simpa using hi
  have hkabs : |(k : ℝ)| < 1 := by
    have hmul : |(k : ℝ) * Real.pi| < Real.pi := by
      calc
        |(k : ℝ) * Real.pi| = |z.im / 2| := by rw [← him]
        _ = |z.im| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ < Real.pi := by
          apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
          nlinarith [hθ]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul' : |(k : ℝ)| * Real.pi < Real.pi := by
      simpa [abs_mul, abs_of_pos hpi] using hmul
    nlinarith [hmul']
  have hkzero : k = 0 := by
    have hcast : |(k : ℝ)| < (1 : ℝ) := hkabs
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hcast
    exact hcast
  have hq : z / 2 = 0 := by simpa [hkzero] using hk
  rw [hq, poleSinch_zero] at hzero
  norm_num at hzero

/-- On the physical angular fundamental interval, the normalized sinh
factor in the actual Green pole correction has no zero, including at the
removable pole. -/
theorem poleSinch_ne_zero_physical_strip (x : ℝ × ℝ)
    (hθ : |x.2| ≤ Real.pi) :
    poleSinch (poleComplexCoordinates x / 2) ≠ 0 := by
  apply poleSinch_ne_zero_of_im_le_pi
  simpa [poleComplexCoordinates] using hθ

theorem poleSinch_even (z : ℂ) : poleSinch (-z) = poleSinch z := by
  by_cases hz : z = 0
  · simp [hz]
  · apply mul_left_cancel₀ hz
    have hh := poleSinch_mul (-z)
    rw [Complex.sinh_neg, neg_mul, neg_inj] at hh
    rw [hh, poleSinch_mul]

theorem poleSinch_conj (z : ℂ) : poleSinch (star z) = star (poleSinch z) := by
  by_cases hz : z = 0
  · simp [hz, poleSinch_zero]
  · apply mul_left_cancel₀ (show star z ≠ 0 by simpa using hz)
    rw [poleSinch_mul]
    change Complex.sinh (star z) = (starRingEnd ℂ) z * (starRingEnd ℂ) (poleSinch z)
    rw [← map_mul, poleSinch_mul]
    exact Complex.sinh_conj z

/-- Analyticity of the actual normalized factor at the removable point. -/
theorem poleSinch_analyticAt_zero : AnalyticAt ℂ poleSinch 0 := by
  obtain ⟨p, hp⟩ := (Complex.analyticAt_sinh : AnalyticAt ℂ Complex.sinh 0)
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

/-- Away from the removable point, the actual divided difference is the
quotient `sinh z / z`, so it is analytic there. -/
theorem poleSinch_analyticAt_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ poleSinch z := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hevent : ∀ᶠ w : ℂ in 𝓝 z, poleSinch w = Complex.sinh w / w := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hzpos)] with w hw
    have hdist : dist w z < ‖z‖ / 2 := by simpa [Metric.mem_ball] using hw
    have hw0 : w ≠ 0 := by
      intro heq
      subst w
      have hbad : ‖z‖ < ‖z‖ / 2 := by simpa [dist_eq_norm] using hdist
      linarith
    rw [← poleSinch_mul w]
    field_simp [hw0]
  have hquot : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sinh w / w) z :=
    Complex.analyticAt_sinh.div analyticAt_id hz
  exact hquot.congr (hevent.mono fun _ hw ↦ hw.symm)

/-- The normalized sinh factor is entire, including its removable value. -/
theorem poleSinch_analyticAt (z : ℂ) : AnalyticAt ℂ poleSinch z := by
  by_cases hz : z = 0
  · simpa [hz] using poleSinch_analyticAt_zero
  · exact poleSinch_analyticAt_of_ne_zero hz

/-- Evenness forces the ACTUAL complex derivative to vanish. -/
theorem poleSinch_hasDerivAt_zero : HasDerivAt poleSinch 0 0 := by
  have hd : HasDerivAt poleSinch (deriv poleSinch 0) (0 : ℂ) :=
    poleSinch_analyticAt_zero.differentiableAt.hasDerivAt
  have hdneg : HasDerivAt poleSinch (deriv poleSinch 0) (-(0 : ℂ)) := by simpa using hd
  have hn := hdneg.comp (0 : ℂ) (hasDerivAt_neg (𝕜 := ℂ) (0 : ℂ))
  have he : (fun z : ℂ => poleSinch (-z)) = poleSinch := funext poleSinch_even
  change HasDerivAt (fun z : ℂ => poleSinch (-z)) (deriv poleSinch 0 * -1) 0 at hn
  rw [he] at hn
  have hh := hn.unique hd
  have hz : deriv poleSinch 0 = 0 := by linear_combination -(1 / 2 : ℂ) * hh
  rwa [hz] at hd

/-- Exact exponential factorization of the original logarithmic divided
 difference; no asymptotic remainder is assumed. -/
theorem exponential_dslope_eq_sinch (z : ℂ) :
    dslope Complex.exp 0 z = Complex.exp (z / 2) * poleSinch (z / 2) := by
  by_cases hz : z = 0
  · simp [hz, poleSinch_zero, dslope_same, Complex.deriv_exp]
  apply mul_left_cancel₀ hz
  have he : Complex.exp (z / 2) * (2 * Complex.sinh (z / 2)) = Complex.exp z - 1 := by
    rw [Complex.two_sinh, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    rw [show z / 2 + z / 2 = z by ring, show z / 2 + -(z / 2) = 0 by ring,
      Complex.exp_zero]
  have hd : z * dslope Complex.exp 0 z = Complex.exp z - 1 := by
    simpa [smul_eq_mul] using sub_smul_dslope Complex.exp 0 z
  rw [hd, ← he]
  have hs := poleSinch_mul (z / 2)
  linear_combination -2 * Complex.exp (z / 2) * hs

/-- Smooth candidate for the canceled logarithmic correction. -/
def poleCenteredLogCorrection (z : ℂ) : ℝ := Real.log ‖poleSinch (z / 2)‖

theorem poleCenteredLogCorrection_zero : poleCenteredLogCorrection 0 = 0 := by
  simp [poleCenteredLogCorrection, poleSinch_zero]

/-- The canceled factor is smooth as a REAL function near zero. -/
theorem poleCenteredLogCorrection_contDiffAt_zero :
    ContDiffAt ℝ ⊤ poleCenteredLogCorrection 0 := by
  have hS : ContDiffAt ℝ ⊤ poleSinch 0 :=
    (poleSinch_analyticAt_zero.contDiffAt (n := ⊤)).restrict_scalars ℝ
  have hhalf : ContDiff ℝ ⊤ (fun z : ℂ => z / 2) := by fun_prop
  have hcomp : ContDiffAt ℝ ⊤ (fun z : ℂ => poleSinch (z / 2)) 0 := by
    have hS0 : ContDiffAt ℝ ⊤ poleSinch ((0 : ℂ) / 2) := by simpa using hS
    exact hS0.comp 0 hhalf.contDiffAt
  exact (hcomp.norm ℝ (by simp [poleSinch_zero])).log (by simp [poleSinch_zero])

/-- Away from zeros of its actual normalized sinh factor, the centered
logarithmic pole correction is smooth to every order. -/
theorem poleCenteredLogCorrection_contDiffAt_of_ne_zero {z : ℂ}
    (hz : poleSinch (z / 2) ≠ 0) :
    ContDiffAt ℝ ⊤ poleCenteredLogCorrection z := by
  have hA : ContDiffAt ℝ ⊤ poleSinch (z / 2) :=
    ((poleSinch_analyticAt (z / 2)).contDiffAt (n := ⊤)).restrict_scalars ℝ
  have hhalf : ContDiff ℝ ⊤ (fun w : ℂ ↦ w / 2) := by fun_prop
  have hcomp : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ poleSinch (w / 2)) z :=
    hA.comp z hhalf.contDiffAt
  exact (hcomp.norm ℝ hz).log (by simpa using hz)

/-- Actual real Frechet derivative of the canceled logarithmic factor. -/
theorem poleCenteredLogCorrection_hasFDerivAt_zero :
    HasFDerivAt poleCenteredLogCorrection (0 : ℂ →L[ℝ] ℝ) 0 := by
  have hS : HasFDerivAt poleSinch (0 : ℂ →L[ℝ] ℂ) 0 := by
    simpa using poleSinch_hasDerivAt_zero.hasFDerivAt.restrictScalars ℝ
  have hhalf : DifferentiableAt ℝ (fun z : ℂ => z / 2) 0 := by fun_prop
  have hh : HasFDerivAt (fun z : ℂ => poleSinch (z / 2)) (0 : ℂ →L[ℝ] ℂ) 0 := by
    have hS0 : HasFDerivAt poleSinch (0 : ℂ →L[ℝ] ℂ) ((0 : ℂ) / 2) := by simpa using hS
    convert hS0.comp 0 hhalf.hasFDerivAt using 1 <;> rfl
  have hN : DifferentiableAt ℝ (fun z : ℂ => Real.log ‖z‖) (poleSinch ((0 : ℂ) / 2)) := by
    apply DifferentiableAt.log
    · exact differentiableAt_id.norm ℝ (by simp [poleSinch_zero])
    · simp [poleSinch_zero]
  convert hN.hasFDerivAt.comp 0 hh using 1 <;> first | rfl | simp

/-- Exact separation of the real linear term from the original
exponential divided-difference logarithm, wherever its centered factor is nonzero. -/
theorem exponentialLogCorrection_eq_centered {z : ℂ} (hz : poleSinch (z / 2) ≠ 0) :
    exponentialLogCorrection z = z.re / 2 + poleCenteredLogCorrection z := by
  unfold exponentialLogCorrection poleCenteredLogCorrection
  rw [exponential_dslope_eq_sinch, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)) (norm_ne_zero_iff.mpr hz),
    Complex.norm_exp, Real.log_exp]
  simp

/-- The centered logarithmic correction is unchanged by conjugation. -/
theorem poleCenteredLogCorrection_conj (z : ℂ) :
    poleCenteredLogCorrection (star z) = poleCenteredLogCorrection z := by
  unfold poleCenteredLogCorrection
  have hh : star z / 2 = star (z / 2) := by simp
  rw [hh, poleSinch_conj]
  congr 1
  exact norm_star _

theorem poleCenteredLogCorrection_even (z : ℂ) :
    poleCenteredLogCorrection (-z) = poleCenteredLogCorrection z := by
  unfold poleCenteredLogCorrection
  rw [neg_div, poleSinch_even]

/-- Removing the radial fold is an exact consequence of evenness and
conjugation, valid in BOTH angular and radial coordinates. -/
theorem poleCenteredLogCorrection_local_displacement (x : ℝ × ℝ) :
    poleCenteredLogCorrection (localLogDisplacement x) =
      poleCenteredLogCorrection (poleComplexCoordinates x) := by
  rcases le_total x.1 0 with hx | hx
  · have he : localLogDisplacement x = poleComplexCoordinates x := by
      simp [localLogDisplacement, poleComplexCoordinates, abs_of_nonpos hx]
    rw [he]
  · have he : localLogDisplacement x = -star (poleComplexCoordinates x) := by
      simp [localLogDisplacement, poleComplexCoordinates, abs_of_nonneg hx, add_comm]
    rw [he, poleCenteredLogCorrection_even, poleCenteredLogCorrection_conj]

/-- Smooth remainder after cancellation of the original radial modulus. -/
def smoothLogarithmicPoleCorrection (x : ℝ × ℝ) : ℝ :=
  poleCenteredLogCorrection (poleComplexCoordinates x)

theorem smoothLogarithmicPoleCorrection_zero : smoothLogarithmicPoleCorrection (0, 0) = 0 := by
  simp [smoothLogarithmicPoleCorrection, poleComplexCoordinates, poleCenteredLogCorrection_zero]

theorem smoothLogarithmicPoleCorrection_contDiffAt_zero :
    ContDiffAt ℝ ⊤ smoothLogarithmicPoleCorrection (0, 0) := by
  have hc : ContDiff ℝ ⊤ poleComplexCoordinates := by
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hh : ContDiffAt ℝ ⊤ poleCenteredLogCorrection (poleComplexCoordinates (0, 0)) := by
    simpa [poleComplexCoordinates] using poleCenteredLogCorrection_contDiffAt_zero
  exact hh.comp (0, 0) hc.contDiffAt

/-- The centered logarithmic correction is smooth at every point in the
physical angular strip, not only in a neighborhood of the pole. -/
theorem smoothLogarithmicPoleCorrection_contDiffAt_physical_strip
    (x : ℝ × ℝ) (hθ : |x.2| ≤ Real.pi) :
    ContDiffAt ℝ ⊤ smoothLogarithmicPoleCorrection x := by
  have hcenter : ContDiffAt ℝ ⊤ poleCenteredLogCorrection
      (poleComplexCoordinates x) :=
    poleCenteredLogCorrection_contDiffAt_of_ne_zero
      (poleSinch_ne_zero_physical_strip x hθ)
  have hc : ContDiff ℝ ⊤ poleComplexCoordinates := by
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact hcenter.comp x hc.contDiffAt

theorem smoothLogarithmicPoleCorrection_hasFDerivAt_zero :
    HasFDerivAt smoothLogarithmicPoleCorrection (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  have hc : DifferentiableAt ℝ poleComplexCoordinates (0, 0) := by
    unfold poleComplexCoordinates; fun_prop
  have hh : HasFDerivAt poleCenteredLogCorrection (0 : ℂ →L[ℝ] ℝ)
      (poleComplexCoordinates (0, 0)) := by
    simpa [poleComplexCoordinates] using poleCenteredLogCorrection_hasFDerivAt_zero
  convert hh.comp (0, 0) hc.hasFDerivAt using 1 <;> rfl

/-- ACTUAL cancellation of the radial Lipschitz first-order term in the
original logarithmic Fourier kernel near the pole, without excluding h=0. -/
theorem logarithmicPoleCorrection_add_half_abs_eventually :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0),
      logarithmicPoleCorrection x + |x.1| / 2 = smoothLogarithmicPoleCorrection x := by
  have hC : ContinuousAt (fun x : ℝ × ℝ => poleSinch (localLogDisplacement x / 2)) (0, 0) := by
    have hs := poleSinch_analyticAt_zero.continuousAt
    have hl : ContinuousAt (fun x : ℝ × ℝ => localLogDisplacement x / 2) (0, 0) := by
      unfold localLogDisplacement
      fun_prop
    have hs0 : ContinuousAt poleSinch (localLogDisplacement (0, 0) / 2) := by
      simpa [localLogDisplacement] using hs
    exact hs0.comp (f := fun x : ℝ × ℝ => localLogDisplacement x / 2) hl
  have hn : poleSinch (localLogDisplacement (0, 0) / 2) ≠ 0 := by
    simp [localLogDisplacement, poleSinch_zero]
  filter_upwards [hC.eventually_ne hn] with x hx
  unfold logarithmicPoleCorrection
  rw [exponentialLogCorrection_eq_centered hx, poleCenteredLogCorrection_local_displacement]
  have hr : (localLogDisplacement x).re = -|x.1| := by simp [localLogDisplacement]
  rw [hr]
  unfold smoothLogarithmicPoleCorrection
  ring

/-- Exact cancellation of the radial modulus on the whole physical angular
fundamental interval. This global identity uses the zero-free strip theorem;
it does not rely on shrinking to a source-dependent neighborhood. -/
theorem logarithmicPoleCorrection_add_half_abs_eq_smooth_physical_strip
    (x : ℝ × ℝ) (hθ : |x.2| ≤ Real.pi) :
    logarithmicPoleCorrection x + |x.1| / 2 = smoothLogarithmicPoleCorrection x := by
  have hsinch : poleSinch (localLogDisplacement x / 2) ≠ 0 :=
    poleSinch_ne_zero_of_im_le_pi (localLogDisplacement x) (by
      simp [localLogDisplacement]
      exact hθ)
  unfold logarithmicPoleCorrection
  rw [exponentialLogCorrection_eq_centered hsinch,
    poleCenteredLogCorrection_local_displacement]
  have hr : (localLogDisplacement x).re = -|x.1| := by
    simp [localLogDisplacement]
  unfold smoothLogarithmicPoleCorrection
  rw [hr]
  ring

/-- The combined ORIGINAL logarithmic correction and radial modulus has
an ACTUAL zero first jet in the full coordinate plane. -/
theorem logarithmicPoleCorrection_add_half_abs_hasFDerivAt_zero :
    HasFDerivAt (fun x : ℝ × ℝ => logarithmicPoleCorrection x + |x.1| / 2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
  smoothLogarithmicPoleCorrection_hasFDerivAt_zero.congr_of_eventuallyEq
    logarithmicPoleCorrection_add_half_abs_eventually

/-- The ACTUAL combined correction is C1 near the pole, by exact local
identity with the smooth two-variable factor, not merely by a ray limit. -/
theorem logarithmicPoleCorrection_add_half_abs_contDiffAt_one :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => logarithmicPoleCorrection x + |x.1| / 2) (0, 0) :=
  (smoothLogarithmicPoleCorrection_contDiffAt_zero.of_le le_top).congr_of_eventuallyEq
    logarithmicPoleCorrection_add_half_abs_eventually


/-- On the whole physical angular strip, the damped source logarithm minus
the actual flat-coordinate log radius is exactly its divided-difference
correction. This is global on the punctured strip, rather than merely an
eventual identity near the pole. -/
theorem dampedLogKernel_sub_log_radius_eq_logarithmicPoleCorrection
    {x : ℝ × ℝ} (hx : x ≠ (0, 0)) (hθ : |x.2| ≤ Real.pi) :
    dampedLogKernel |x.1| x.2 - Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) =
      logarithmicPoleCorrection x := by
  let z := localLogDisplacement x
  have hz : z ≠ 0 := by
    exact localLogDisplacement_ne_zero hx
  have hsinch : poleSinch (z / 2) ≠ 0 := by
    apply poleSinch_ne_zero_of_im_le_pi z
    simpa [z, localLogDisplacement] using hθ
  have hdslope : dslope Complex.exp 0 z ≠ 0 := by
    rw [exponential_dslope_eq_sinch]
    exact mul_ne_zero (Complex.exp_ne_zero _) hsinch
  have hlog := exponentialLogCorrection_eq_log_difference hz hdslope
  have hexp : Complex.exp (localLogDisplacement x) =
      (Real.exp (-|x.1|) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I) :=
    localLogDisplacement_exp x
  rw [localLogDisplacement_norm] at hlog
  change Real.log ‖1 - (Real.exp (-|x.1|) : ℂ) *
      Complex.exp ((x.2 : ℂ) * Complex.I)‖ -
        Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) =
      exponentialLogCorrection (localLogDisplacement x)
  rw [← hexp]
  simpa [dampedLogKernel, logarithmicPoleCorrection, z] using hlog

end SteklovLean.Realization.Finite


