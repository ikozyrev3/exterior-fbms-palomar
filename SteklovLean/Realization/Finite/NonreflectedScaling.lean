module

public import SteklovLean.Realization.Finite.DirectMomentCancellation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The exact scaled hyperbolic denominator, regular at the limiting q=0. -/
def nonreflectedScaledDenominator (q x : ℝ) : ℝ := 1 + q * Real.exp (-2 * x)

/-- The original two-height sech product with its small exponential removed. -/
def nonreflectedScaledPrefactor (q x xp : ℝ) : ℝ :=
  4 * Real.exp (-x - xp) / (nonreflectedScaledDenominator q x * nonreflectedScaledDenominator q xp)

/-- The constant-in-height part of the exact nonreflected error after scaling. -/
def nonreflectedScaledConstant (q x xp phi : ℝ) : ℝ := nonreflectedScaledPrefactor q x xp *
  (-(Real.cosh (x - xp) - Real.cos phi) * interiorFlatLogTarget x xp phi 0 +
    Real.exp (x - xp) / 2 + ((q * (Real.exp (-2 * x) + Real.exp (-2 * xp)) - 1) / 4 - x) * Real.cos phi)

/-- The coefficient of the original affine height loss after exact scaling. -/
def nonreflectedScaledAffine (q x xp phi : ℝ) : ℝ := nonreflectedScaledPrefactor q x xp * Real.cos phi

/-- Actual scaled denominators never vanish for q>=0, including q=0. -/
theorem nonreflectedScaledDenominator_pos {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    0 < nonreflectedScaledDenominator q x := by unfold nonreflectedScaledDenominator; positivity

/-- Exact formula for the original sech, with no asymptotic replacement. -/
theorem radialSech_eq_scaled_exponential (t : ℝ) :
    radialSech t = 2 * Real.exp (-t) / (1 + Real.exp (-2 * t)) := by
  have he : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold radialSech
  rw [he]
  apply (div_eq_div_iff (Real.cosh_pos t).ne' (by positivity : (1 : ℝ) + Real.exp (-t) ^ 2 ≠ 0)).mpr
  rw [Real.cosh_eq]
  nlinarith [hp]

/-- Exact extraction of the small scale from BOTH original sech factors. -/
theorem radialSech_pair_eq_scaled (T x xp : ℝ) :
    radialSech (T + x) * radialSech (T + xp) =
      Real.exp (-2 * T) * nonreflectedScaledPrefactor (Real.exp (-2 * T)) x xp := by
  rw [radialSech_eq_scaled_exponential, radialSech_eq_scaled_exponential]
  have ht : Real.exp (-2 * T) = Real.exp (-T) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [show -(T + x) = -T + -x by ring, show -(T + xp) = -T + -xp by ring,
    show -2 * (T + x) = -2 * T + -2 * x by ring,
    show -2 * (T + xp) = -2 * T + -2 * xp by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  unfold nonreflectedScaledPrefactor nonreflectedScaledDenominator
  rw [show -x - xp = -x + -xp by ring, Real.exp_add, ht]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The ORIGINAL source error is exactly q*(H-A*J), with q=exp(-2*T)
and the ACTUAL affine height A=T-t0+c^-1. No target bound is assumed. -/
theorem interiorNonreflectedError_eq_scaled {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (T x xp phi : ℝ)
    (hne : Complex.exp ((x : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (xp : ℂ)) :
    interiorNonreflectedError c (T + x) (T + xp) phi = Real.exp (-2 * T) *
      (nonreflectedScaledConstant (Real.exp (-2 * T)) x xp phi -
        (T - Real.artanh c + c⁻¹) * nonreflectedScaledAffine (Real.exp (-2 * T)) x xp phi) := by
  have hf (y angle : ℝ) : Complex.exp (((T + y : ℝ) : ℂ) + (angle : ℂ) * Complex.I) =
      Complex.exp (T : ℂ) * Complex.exp ((y : ℂ) + (angle : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hneT : Complex.exp (((T + x : ℝ) : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp ((T + xp : ℝ) : ℂ) := by
    intro he
    have he0 : Complex.exp ((T + xp : ℝ) : ℂ) = Complex.exp (T : ℂ) * Complex.exp (xp : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_add]
    rw [hf, he0] at he
    exact hne (mul_left_cancel₀ (Complex.exp_ne_zero (T : ℂ)) he)
  rw [interiorNonreflectedError_eq_unfolded hc hc1 hd _ _ _ hneT,
    radialSech_pair_eq_scaled,
    interiorFlatLogTarget_translate T x xp phi 0 (by simpa using hne)]
  rw [show T + x - (T + xp) = x - xp by ring,
    show -2 * (T + x) = -2 * T + -2 * x by ring,
    show -2 * (T + xp) = -2 * T + -2 * xp by ring, Real.exp_add, Real.exp_add]
  unfold nonreflectedScaledConstant nonreflectedScaledAffine
  ring


/-- The exact extracted prefactor is genuinely smooth at q=0 as well
as every q>=0; its actual denominators are proved nonzero. -/
theorem nonreflectedScaledPrefactor_contDiffAt (z : ℝ × (ℝ × ℝ)) (hq : 0 ≤ z.1) :
    ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ) => nonreflectedScaledPrefactor y.1 y.2.1 y.2.2) z := by
  have hN : ContDiff ℝ ∞ (fun y : ℝ × (ℝ × ℝ) => 4 * Real.exp (-y.2.1 - y.2.2)) := by fun_prop
  have hD : ContDiff ℝ ∞ (fun y : ℝ × (ℝ × ℝ) =>
      nonreflectedScaledDenominator y.1 y.2.1 * nonreflectedScaledDenominator y.1 y.2.2) := by
    unfold nonreflectedScaledDenominator
    fun_prop
  exact hN.contDiffAt.div hD.contDiffAt
    (mul_ne_zero (nonreflectedScaledDenominator_pos hq _).ne' (nonreflectedScaledDenominator_pos hq _).ne')

/-- Genuine joint smoothness in q and ALL original relative coordinates
of the scaled constant part, including q=0 and equal heights off the pole. -/
theorem nonreflectedScaledConstant_contDiffAt (z : ℝ × ((ℝ × ℝ) × ℝ)) (hq : 0 ≤ z.1)
    (hne : Complex.exp ((z.2.1.1 : ℂ) + (z.2.2 : ℂ) * Complex.I) ≠ Complex.exp (z.2.1.2 : ℂ)) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => nonreflectedScaledConstant y.1 y.2.1.1 y.2.1.2 y.2.2) z := by
  have hp : ContDiffAt ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) =>
      nonreflectedScaledPrefactor y.1 y.2.1.1 y.2.1.2) z :=
    (nonreflectedScaledPrefactor_contDiffAt (z.1,(z.2.1.1,z.2.1.2)) hq).comp (g := fun w : ℝ × (ℝ × ℝ) => nonreflectedScaledPrefactor w.1 w.2.1 w.2.2) z
      (show ContDiff ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => (y.1,(y.2.1.1,y.2.1.2))) by fun_prop).contDiffAt
  have hcoords : ContDiff ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => ((y.2.1.1,y.2.2),(y.2.1.2,(0 : ℝ)))) := by fun_prop
  have htarget : ContDiffAt ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) =>
      interiorFlatLogTarget y.2.1.1 y.2.1.2 y.2.2 0) z :=
    (interiorFlatLogTarget_contDiffAt ((z.2.1.1,z.2.2),(z.2.1.2,(0 : ℝ))) (by simpa using hne)).comp
      (g := fun w : (ℝ × ℝ) × (ℝ × ℝ) => interiorFlatLogTarget w.1.1 w.2.1 w.1.2 w.2.2) z hcoords.contDiffAt
  have hA : ContDiff ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => -(Real.cosh (y.2.1.1 - y.2.1.2) - Real.cos y.2.2)) := by fun_prop
  have hB : ContDiff ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => Real.exp (y.2.1.1 - y.2.1.2) / 2) := by fun_prop
  have hC : ContDiff ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) =>
      ((y.1 * (Real.exp (-2 * y.2.1.1) + Real.exp (-2 * y.2.1.2)) - 1) / 4 - y.2.1.1) * Real.cos y.2.2) := by fun_prop
  exact hp.mul (((hA.contDiffAt.mul htarget).add hB.contDiffAt).add hC.contDiffAt)

/-- The exact affine-height coefficient is jointly smooth through q=0. -/
theorem nonreflectedScaledAffine_contDiffAt (z : ℝ × ((ℝ × ℝ) × ℝ)) (hq : 0 ≤ z.1) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => nonreflectedScaledAffine y.1 y.2.1.1 y.2.1.2 y.2.2) z := by
  have hp := (nonreflectedScaledPrefactor_contDiffAt (z.1,(z.2.1.1,z.2.1.2)) hq).comp z
    (show ContDiff ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => (y.1,(y.2.1.1,y.2.1.2))) by fun_prop).contDiffAt
  exact hp.mul (show ContDiff ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) => Real.cos y.2.2) by fun_prop).contDiffAt

/-- General parameter-aware smoothness of actual iterated derivatives.
The proof differentiates the genuine section via fderiv and evaluation. -/
theorem parameter_iteratedDeriv_contDiffAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (n : ℕ) (f : P → ℝ → ℝ) (z : P × ℝ)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) :
    ContDiffAt ℝ ∞ (fun y : P × ℝ => iteratedDeriv n (f y.1) y.2) z := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have hcoords : ContDiff ℝ ∞ (fun y : (P × ℝ) × ℝ => (y.1.1,y.2)) := by fun_prop
    have hj : ContDiffAt ℝ ∞
        (Function.uncurry (fun p : P × ℝ => fun t : ℝ => iteratedDeriv n (f p.1) t)) (z,z.2) :=
      ih.comp (g := fun y : P × ℝ => iteratedDeriv n (f y.1) y.2) (z,z.2) hcoords.contDiffAt
    have hd := ContDiffAt.fderiv (f := fun p : P × ℝ => fun t : ℝ => iteratedDeriv n (f p.1) t)
      (g := fun p : P × ℝ => p.2) hj contDiffAt_snd (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    have he := hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    simpa only [iteratedDeriv_succ, fderiv_apply_one_eq_deriv] using he

/-- Smoothness of an actual coordinate-section derivative, with arbitrary
smooth parameter insertion and evaluation maps. -/
theorem coordinate_iteratedDeriv_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : E → ℝ) (a : E → ℝ → E) (g : E → ℝ) (z : E)
    (hf : ContDiffAt ℝ ∞ f z) (ha : ContDiffAt ℝ ∞ (Function.uncurry a) (z,g z))
    (hg : ContDiffAt ℝ ∞ g z) (hz : a z (g z) = z) :
    ContDiffAt ℝ ∞ (fun p => iteratedDeriv n (fun t => f (a p t)) (g p)) z := by
  have hf' : ContDiffAt ℝ ∞ f (a z (g z)) := by rwa [hz]
  have hj : ContDiffAt ℝ ∞ (Function.uncurry (fun p => fun t => f (a p t))) (z,g z) := hf'.comp (f := Function.uncurry a) (g := f) (z,g z) ha
  have hi := parameter_iteratedDeriv_contDiffAt n (fun p => fun t => f (a p t)) (z,g z) hj
  exact hi.comp z (contDiffAt_id.prodMk hg)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual mixed derivatives used throughout the source two-point limit. -/
def parameterMixedDerivative (m r l : ℕ) (f : P → ℝ → ℝ → ℝ → ℝ) (q : P) (x xp phi : ℝ) : ℝ :=
  iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l (f q u v) phi) xp) x

/-- Every fixed genuine mixed derivative remains jointly smooth in the
parameter and all three coordinates, with no assumed derivative data. -/
theorem parameterMixedDerivative_contDiffAt (m r l : ℕ) (f : P → ℝ → ℝ → ℝ → ℝ)
    (z : P × ((ℝ × ℝ) × ℝ))
    (hf : ContDiffAt ℝ ∞ (fun y : P × ((ℝ × ℝ) × ℝ) => f y.1 y.2.1.1 y.2.1.2 y.2.2) z) :
    ContDiffAt ℝ ∞ (fun y : P × ((ℝ × ℝ) × ℝ) =>
      parameterMixedDerivative m r l f y.1 y.2.1.1 y.2.1.2 y.2.2) z := by
  have hL := coordinate_iteratedDeriv_contDiffAt l
    (fun y : P × ((ℝ × ℝ) × ℝ) => f y.1 y.2.1.1 y.2.1.2 y.2.2)
    (fun y t => (y.1,((y.2.1.1,y.2.1.2),t))) (fun y => y.2.2) z hf
    (by fun_prop) (by fun_prop) (by rfl)
  have hR := coordinate_iteratedDeriv_contDiffAt r
    (fun y : P × ((ℝ × ℝ) × ℝ) => iteratedDeriv l (f y.1 y.2.1.1 y.2.1.2) y.2.2)
    (fun y t => (y.1,((y.2.1.1,t),y.2.2))) (fun y => y.2.1.2) z hL
    (by fun_prop) (by fun_prop) (by rfl)
  exact coordinate_iteratedDeriv_contDiffAt m
    (fun y : P × ((ℝ × ℝ) × ℝ) => iteratedDeriv r
      (fun v => iteratedDeriv l (f y.1 y.2.1.1 v) y.2.2) y.2.1.2)
    (fun y t => (y.1,((t,y.2.1.2),y.2.2))) (fun y => y.2.1.1) z hR
    (by fun_prop) (by fun_prop) (by rfl)


/-- Genuine mixed derivatives of a smooth family are uniformly bounded
on compact parameter and coordinate sets. The constant is derived from
continuity of the ACTUAL derivatives, never supplied as a hypothesis. -/
theorem parameterMixedDerivative_compact_bound (m r l : ℕ) (f : P → ℝ → ℝ → ℝ → ℝ)
    {Q : Set P} {K : Set ((ℝ × ℝ) × ℝ)} (hQ : IsCompact Q) (hK : IsCompact K)
    (hf : ∀ q ∈ Q, ∀ z ∈ K, ContDiffAt ℝ ∞
      (fun y : P × ((ℝ × ℝ) × ℝ) => f y.1 y.2.1.1 y.2.1.2 y.2.2) (q,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Q, ∀ z ∈ K,
      |parameterMixedDerivative m r l f q z.1.1 z.1.2 z.2| ≤ C := by
  have hcont : ContinuousOn (fun y : P × ((ℝ × ℝ) × ℝ) =>
      parameterMixedDerivative m r l f y.1 y.2.1.1 y.2.1.2 y.2.2) (Q ×ˢ K) := by
    intro y hy
    exact (parameterMixedDerivative_contDiffAt m r l f y (hf y.1 hy.1 y.2 hy.2)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (hQ.prod hK).bddAbove_image hcont.abs
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro q hq z hz
  have hh := hB (mem_image_of_mem _ (show (q,z) ∈ Q ×ˢ K from ⟨hq,hz⟩))
  exact hh.trans (by linarith [le_max_left B 0])


/-- Compact normalization of the remaining affine-height parameter.
For b=A/(1+A), the original scaled bracket equals (1+A) times this function. -/
def nonreflectedNormalizedFamily (p : ℝ × ℝ) (x xp phi : ℝ) : ℝ :=
  (1 - p.2) * nonreflectedScaledConstant p.1 x xp phi - p.2 * nonreflectedScaledAffine p.1 x xp phi

/-- Genuine joint smoothness through q=0 for the compactly normalized
family, in BOTH parameters and all original relative coordinates. -/
theorem nonreflectedNormalizedFamily_contDiffAt (z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ)) (hq : 0 ≤ z.1.1)
    (hne : Complex.exp ((z.2.1.1 : ℂ) + (z.2.2 : ℂ) * Complex.I) ≠ Complex.exp (z.2.1.2 : ℂ)) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
      nonreflectedNormalizedFamily y.1 y.2.1.1 y.2.1.2 y.2.2) z := by
  have hc : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) => (y.1.1,y.2)) := by fun_prop
  have hH := (nonreflectedScaledConstant_contDiffAt (z.1.1,z.2) hq hne).comp
    (g := fun w : ℝ × ((ℝ × ℝ) × ℝ) => nonreflectedScaledConstant w.1 w.2.1.1 w.2.1.2 w.2.2) z hc.contDiffAt
  have hJ := (nonreflectedScaledAffine_contDiffAt (z.1.1,z.2) hq).comp
    (g := fun w : ℝ × ((ℝ × ℝ) × ℝ) => nonreflectedScaledAffine w.1 w.2.1.1 w.2.1.2 w.2.2) z hc.contDiffAt
  have hb : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) => y.1.2) := by fun_prop
  exact ((contDiffAt_const.sub hb.contDiffAt).mul hH).sub (hb.contDiffAt.mul hJ)

/-- A derived common bound on EVERY genuine mixed derivative of the
normalized family, on compact parameter squares and compact off-diagonal coordinates. -/
theorem nonreflectedNormalizedMixed_compact_bound (m r l : ℕ) {K : Set ((ℝ × ℝ) × ℝ)}
    (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ∀ z ∈ K,
      |parameterMixedDerivative m r l nonreflectedNormalizedFamily p z.1.1 z.1.2 z.2| ≤ C := by
  exact parameterMixedDerivative_compact_bound m r l nonreflectedNormalizedFamily
    (isCompact_Icc.prod isCompact_Icc) hK
    (fun p hp z hz => nonreflectedNormalizedFamily_contDiffAt (p,z) hp.1.1 (hsep z hz))

/-- The actual original error admits a compact parameter normalization
with EXACT small and affine factors, not a guessed asymptotic expansion. -/
theorem interiorNonreflectedError_eq_normalized {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (T x xp phi : ℝ) (hA : 0 ≤ T - Real.artanh c + c⁻¹)
    (hne : Complex.exp ((x : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (xp : ℂ)) :
    interiorNonreflectedError c (T + x) (T + xp) phi =
      (Real.exp (-2 * T) * (1 + (T - Real.artanh c + c⁻¹))) *
        nonreflectedNormalizedFamily (Real.exp (-2 * T),
          (T - Real.artanh c + c⁻¹) / (1 + (T - Real.artanh c + c⁻¹))) x xp phi := by
  rw [interiorNonreflectedError_eq_scaled hc hc1 hd T x xp phi hne]
  unfold nonreflectedNormalizedFamily
  dsimp only
  generalize haeq : T - Real.artanh c + c⁻¹ = a at hA ⊢
  have hneA : 1 + a ≠ 0 := by linarith
  field_simp [hneA]
  ring

end SteklovLean.Realization.Finite


