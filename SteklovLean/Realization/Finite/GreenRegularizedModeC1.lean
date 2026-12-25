module

public import SteklovLean.Realization.Finite.GreenPoleRegularPartIdentification

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual branchwise radial derivative after the direct logarithmic
subtraction, including the exceptional first source frequency. -/
def greenRegularizedRadialDerivative (c : ℝ) (n : ℕ) (s t : ℝ) : ℝ :=
  if t ≤ s then deriv (robinGreenLeftBranch c n s) t + Real.exp (-(n : ℝ) * |t - s|) / 2
  else deriv (robinGreenRightBranch c n s) t - Real.exp (-(n : ℝ) * |t - s|) / 2

/-- Actual derivative of every original regularized positive coefficient
on its entire radial line, through the original Green jump. -/
theorem greenRegularizedCoefficient_hasDerivAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    HasDerivAt (fun u => robinGreenDirectRegularizedCoefficient c n u s)
      (greenRegularizedRadialDerivative c n s t) t := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rcases lt_trichotomy t s with ht | rfl | ht
  · have he : (fun u => robinGreenDirectRegularizedCoefficient c n u s) =ᶠ[𝓝 t]
        (fun u => robinGreenLeftBranch c n s u + Real.exp ((n : ℝ) * (u - s)) / (2 * (n : ℝ))) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      unfold robinGreenDirectRegularizedCoefficient
      rw [robinGreenLeftBranch_agrees c n hu.le, abs_of_nonpos (sub_nonpos.mpr hu.le)]
      congr 2
      ring
    have hL := (((robinGreenLeftBranch_contDiff c n s).differentiable (by simp)) t).hasDerivAt
    have hE := ((((hasDerivAt_id t).sub_const s).const_mul (n : ℝ)).exp).div_const (2 * (n : ℝ))
    have hh := hL.add hE
    apply (hh.congr_of_eventuallyEq he).congr_deriv
    unfold greenRegularizedRadialDerivative
    rw [ite_eq_left ht.le, abs_of_nonpos (sub_nonpos.mpr ht.le)]
    simp only [id_eq, mul_one, neg_mul_neg]
    field_simp
  · have hh := robinGreenDirectRegularizedCoefficient_hasDerivAt_pole hc hc1 hd hn t
    have hj := robinGreenBranches_derivative_jump hc hc1 hd n t
    apply hh.congr_deriv
    simp only [greenRegularizedRadialDerivative, le_refl, ite_true, sub_self, abs_zero,
      mul_zero, Real.exp_zero]
    linarith
  · have he : (fun u => robinGreenDirectRegularizedCoefficient c n u s) =ᶠ[𝓝 t]
        (fun u => robinGreenRightBranch c n s u + Real.exp (-(n : ℝ) * (u - s)) / (2 * (n : ℝ))) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      unfold robinGreenDirectRegularizedCoefficient
      rw [robinGreenRightBranch_agrees c n hu.le, abs_of_nonneg (sub_nonneg.mpr hu.le)]
    have hR := (((robinGreenRightBranch_contDiff c n s).differentiable (by simp)) t).hasDerivAt
    have hE := ((((hasDerivAt_id t).sub_const s).const_mul (-(n : ℝ))).exp).div_const (2 * (n : ℝ))
    have hh := hR.add hE
    apply (hh.congr_of_eventuallyEq he).congr_deriv
    unfold greenRegularizedRadialDerivative
    rw [ite_eq_right (not_le.mpr ht), abs_of_nonneg (sub_nonneg.mpr ht.le)]
    simp only [id_eq, mul_one]
    field_simp
    ring

/-- The ACTUAL branch derivatives match at the source and are continuous
there; pointwise differentiability alone is not used as a C1 substitute. -/
theorem greenRegularizedRadialDerivative_continuous {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (n : ℕ) (s : ℝ) :
    Continuous (greenRegularizedRadialDerivative c n s) := by
  have hL := (contDiff_infty_iff_deriv.mp (robinGreenLeftBranch_contDiff c n s)).2.continuous
  have hR := (contDiff_infty_iff_deriv.mp (robinGreenRightBranch_contDiff c n s)).2.continuous
  have hE : Continuous (fun t : ℝ => Real.exp (-(n : ℝ) * |t - s|) / 2) := by fun_prop
  unfold greenRegularizedRadialDerivative
  apply continuous_if_le continuous_id continuous_const (hL.add hE).continuousOn (hR.sub hE).continuousOn
  intro t ht
  change t = s at ht
  subst t
  change deriv (robinGreenLeftBranch c n s) s + Real.exp (-(n : ℝ) * |s - s|) / 2 =
    deriv (robinGreenRightBranch c n s) s - Real.exp (-(n : ℝ) * |s - s|) / 2
  simp only [sub_self, abs_zero, mul_zero, Real.exp_zero]
  linarith [robinGreenBranches_derivative_jump hc hc1 hd n s]

/-- Every actual original positive regularized coefficient is C1 on the
whole radial line, in particular the previously missing exceptional n=1. -/
theorem greenRegularizedCoefficient_contDiff_one {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ContDiff ℝ 1 (fun t => robinGreenDirectRegularizedCoefficient c n t s) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (greenRegularizedCoefficient_hasDerivAt hc hc1 hd hn s t).differentiableAt, ?_⟩
  have he : deriv (fun t => robinGreenDirectRegularizedCoefficient c n t s) =
      greenRegularizedRadialDerivative c n s :=
    funext (fun t => (greenRegularizedCoefficient_hasDerivAt hc hc1 hd hn s t).deriv)
  rw [he]
  exact greenRegularizedRadialDerivative_continuous hc hc1 hd n s

/-- C1 of the actual original two-variable regularized positive mode,
including its pole and every angular position. -/
theorem greenRegularizedHigherMode_contDiff_one {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ContDiff ℝ 1 (greenRegularizedHigherMode c n s) := by
  have hR : ContDiff ℝ 1 (fun x : ℝ × ℝ => robinGreenDirectRegularizedCoefficient c n x.1 s) :=
    (greenRegularizedCoefficient_contDiff_one hc hc1 hd hn s).comp contDiff_fst
  have hA : ContDiff ℝ 1 (fun x : ℝ × ℝ => Real.cos ((n : ℝ) * x.2)) := by fun_prop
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

/-- C1 of the ENTIRE original positive regularized series, including
exceptional frequency one, throughout the physical open half-plane. -/
theorem greenRegularizedPositiveField_contDiffOn_one {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    ContDiffOn ℝ 1 (greenRegularizedPositiveField c s)
      (Ioi (Real.artanh c) ×ˢ (univ : Set ℝ)) := by
  exact (greenRegularizedHigherMode_contDiff_one hc hc1 hd (by omega : 1 ≤ 1) s).contDiffOn.add
    (greenRegularizedHigherSeries_contDiffOn_one hc hc1 hs)

/-- Neighborhood C1 of the actual assembled original Fourier regular part,
not merely the existence of its derivative at the source. -/
theorem greenFourierPoleRegularPart_contDiffAt_one {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    ContDiffAt ℝ 1 (greenFourierPoleRegularPart c s) (s, 0) := by
  exact (greenZeroLogRegularPart_contDiffAt_one hd s).add
    ((greenRegularizedPositiveField_contDiffOn_one hc hc1 hd hs).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩))

/-- Neighborhood C1 of the literal PREEXISTING native regular-part formula
in its flat lift, by its proved exact local equality with the original sum. -/
theorem interiorPoleRegularPartLift_contDiffAt_one {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    ContDiffAt ℝ 1 (interiorPoleRegularPartLift c s) (s, 0) := by
  apply (greenFourierPoleRegularPart_contDiffAt_one hc hc1 hd hs).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (s, (0 : ℝ))) (Ioi_mem_nhds hs)] with x hx
  exact interiorPoleRegularPartLift_eq_fourier hc hc1 hs x hx.le

/-- The ACTUAL radial derivative of the original regular part in its
flat coordinates, now accompanied by proved neighborhood C1. -/
theorem interiorPoleRegularPartLift_hasDerivAt_radial {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    HasDerivAt (fun t => interiorPoleRegularPartLift c s (t, 0))
      ((1 + deriv (selfForceR1 c) s) / 2) s := by
  have hX := (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have hh := (interiorPoleRegularPartLift_hasFDerivAt_pole hc hc1 hd hs).comp_hasDerivAt s hX
  convert hh using 1 <;> first | rfl | simp

/-- The ACTUAL angular derivative of the original regular part is zero. -/
theorem interiorPoleRegularPartLift_hasDerivAt_angular {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    HasDerivAt (fun phi : ℝ => interiorPoleRegularPartLift c s (s, phi)) 0 0 := by
  have hX := (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  have hh := (interiorPoleRegularPartLift_hasFDerivAt_pole hc hc1 hd hs).comp_hasDerivAt 0 hX
  convert hh using 1 <;> first | rfl | simp


/-- Explicit native angular parameterization of the OLD regular part.
Every physical height and every angle in the canonical local interval
is covered; the flat lift is therefore the actual native coordinate reading. -/
theorem interiorCylinderPoleRegularPart_native_angle_lift (c : ℝ) (p : InteriorCylinderPole c)
    (t : Ici (Real.artanh c)) {phi : ℝ} (hphi : -Real.pi < phi ∧ phi ≤ Real.pi) :
    interiorCylinderPoleRegularPart c p
      (t, (p.1.2 + (phi : AddCircle (2 * Real.pi)))) =
        interiorPoleRegularPartLift c p.1.1 ((t : ℝ), phi) := by
  rw [interiorCylinderPoleRegularPart_eq_lift]
  have he : (cylinderPoleCoordinates p.1
      (t, (p.1.2 + (phi : AddCircle (2 * Real.pi))))).2 = phi := by
    change Real.Angle.toReal ((p.1.2 + (phi : AddCircle (2 * Real.pi))) - p.1.2) = phi
    rw [add_sub_cancel_left]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr hphi
  rw [he]

end SteklovLean.Realization.Finite


