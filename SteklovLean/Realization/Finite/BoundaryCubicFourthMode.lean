module

public import SteklovLean.Realization.Finite.BoundaryCubicLeadingMode

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The exact inverse-fourth coefficient of the actual cubic Robin mode. -/
def boundaryCubicFourthCoefficient (c t : ℝ) : ℝ :=
  criticality c*(2*c-radialW t)+2*c*boundaryCubicPrincipalCoefficient c t

/-- The true cubic mode splits through inverse fourth order, including
frequency one and the full radial Jacobi dependence. -/
theorem boundaryPoleCubicCoefficient_fourth_identity {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundaryPoleCubicCoefficient c n t + boundaryCubicPrincipalCoefficient c t/(n:ℝ)^3 -
      boundaryCubicFourthCoefficient c t/(n:ℝ)^4 =
      ((-criticality c*boundaryCubicPrincipalCoefficient c t-2*c*boundaryCubicFourthCoefficient c t)*(n:ℝ) +
        criticality c*boundaryCubicFourthCoefficient c t) /
          ((n:ℝ)^4*greenModeNu c n) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hnu : greenModeNu c n ≠ 0 := (greenModeNu_pos hc hn).ne'
  rw [boundaryPoleCubicCoefficient_principal_identity hc hn t]
  unfold boundaryCubicFourthCoefficient
  field_simp
  dsimp [greenModeNu]
  ring

/-- The fourth coefficient is uniformly bounded in the full admissible
parameter range and at every radial location. -/
theorem boundaryCubicFourthCoefficient_abs_le {c : ℝ} (hc : (1/2:ℝ) ≤ c)
    (hc1 : c < 1) (t : ℝ) : |boundaryCubicFourthCoefficient c t| ≤ 17 := by
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hW := abs_le.mp (radialW_abs_le_one t)
  have hrad : |2*c-radialW t| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  have hA := boundaryCubicPrincipalCoefficient_abs_le hc hc1 t
  have htri := abs_add_le (criticality c*(2*c-radialW t))
    (2*c*boundaryCubicPrincipalCoefficient c t)
  have h1 := mul_le_mul hcrit hrad (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have h2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*c by linarith)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (show 0 < c by linarith)] at htri
  dsimp [boundaryCubicFourthCoefficient]
  nlinarith [abs_nonneg (boundaryCubicPrincipalCoefficient c t),
    mul_nonneg (show 0 ≤ 1-c by linarith) (abs_nonneg (boundaryCubicPrincipalCoefficient c t))]

/-- After the exact inverse-cubic and inverse-fourth terms are removed,
the original mode has a uniform inverse-fifth frequency bound. -/
theorem boundaryPoleCubicCoefficient_fourth_error_bound {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |boundaryPoleCubicCoefficient c n t + boundaryCubicPrincipalCoefficient c t/(n:ℝ)^3 -
      boundaryCubicFourthCoefficient c t/(n:ℝ)^4| ≤ 58/(n:ℝ)^5 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc0 : 0 < c := by linarith
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hA := boundaryCubicPrincipalCoefficient_abs_le hc hc1 t
  have hB := boundaryCubicFourthCoefficient_abs_le hc hc1 t
  have hca : |criticality c*boundaryCubicPrincipalCoefficient c t| ≤ 7 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hcrit hA (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have hcb : |criticality c*boundaryCubicFourthCoefficient c t| ≤ 17 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hcrit hB (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have h2cb : |2*c*boundaryCubicFourthCoefficient c t| ≤ 34 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hc0]
    nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (abs_nonneg (boundaryCubicFourthCoefficient c t))]
  have hnum : |(-criticality c*boundaryCubicPrincipalCoefficient c t-2*c*boundaryCubicFourthCoefficient c t)*(n:ℝ) +
      criticality c*boundaryCubicFourthCoefficient c t| ≤ 58*(n:ℝ) := by
    have htri := abs_add_le ((-criticality c*boundaryCubicPrincipalCoefficient c t-2*c*boundaryCubicFourthCoefficient c t)*(n:ℝ))
      (criticality c*boundaryCubicFourthCoefficient c t)
    have ht := abs_sub (-criticality c*boundaryCubicPrincipalCoefficient c t) (2*c*boundaryCubicFourthCoefficient c t)
    rw [abs_mul,abs_of_pos hn0] at htri
    simp only [neg_mul,abs_neg] at ht
    have hcoef : |(-criticality c*boundaryCubicPrincipalCoefficient c t)-2*c*boundaryCubicFourthCoefficient c t| ≤ 41 := by
      have ht' : |(-criticality c*boundaryCubicPrincipalCoefficient c t)-2*c*boundaryCubicFourthCoefficient c t| ≤
          |criticality c*boundaryCubicPrincipalCoefficient c t| + |2*c*boundaryCubicFourthCoefficient c t| := by
        simpa only [neg_mul] using ht
      linarith
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sub_nonneg.mpr hcoef)]
  have hcrit_bound : criticality c ≤ 2*c := by unfold criticality; nlinarith
  have hnu : (n:ℝ)^2 ≤ greenModeNu c n := greenModeNu_lower_bound hc0.le hn hcrit_bound
  have hnuPos : 0 < greenModeNu c n := greenModeNu_pos hc0 hn
  have hdenpos : 0 < (n:ℝ)^4*greenModeNu c n := mul_pos (pow_pos hn0 _) hnuPos
  rw [boundaryPoleCubicCoefficient_fourth_identity hc0 hn,abs_div,abs_of_pos hdenpos]
  calc
    _ ≤ (58*(n:ℝ))/((n:ℝ)^4*greenModeNu c n) := div_le_div_of_nonneg_right hnum hdenpos.le
    _ ≤ (58*(n:ℝ))/((n:ℝ)^4*(n:ℝ)^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnu (pow_nonneg hn0.le _)
    _ = 58/(n:ℝ)^5 := by field_simp

/-- Universal damped cosine mode of a prescribed inverse-power order. -/
def boundaryDampedCosinePowerSeries (p : ℕ) (h φ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(((k+1:ℕ):ℝ))*h) * Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^p)

/-- Summability holds on the entire closed half-plane, with no angular
restriction and for each inverse power of order at least two. -/
theorem boundaryDampedCosinePowerSeries_summable {p : ℕ} (hp : 2 ≤ p)
    {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) :
    Summable (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^p)) := by
  have hpow : (1:ℕ) < p := by omega
  have hmajor : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^p)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hpow)
  apply hmajor.of_norm_bounded
  intro k
  have hn : 0 < (((k+1:ℕ):ℝ)) := by positivity
  have he : Real.exp (-(((k+1:ℕ):ℝ))*h) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
  simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg hn.le _)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
  have ht := Real.abs_cos_le_one (((k+1:ℕ):ℝ)*φ)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos (((k+1:ℕ):ℝ)*φ)))]

/-- The residual is the actual original Fourier series after removal of
the explicit inverse-cubic and inverse-fourth pieces. -/
def boundaryPoleCubicFifthResidual (c h φ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(((k+1:ℕ):ℝ))*h) *
    (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
      boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
      boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4)) *
        Real.cos (((k+1:ℕ):ℝ)*φ)

/-- The genuine residual converges absolutely and uniformly in the
frequency majorant even on the entire closed native half-plane. -/
theorem boundaryPoleCubicFifthResidual_summable {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) :
    Summable (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
        boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
        boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4)) *
          Real.cos (((k+1:ℕ):ℝ)*φ)) := by
  have hp : Summable (fun k : ℕ => 58/(((k+1:ℕ):ℝ)^5)) := by
    have hh' : Summable (fun k : ℕ => 1/(k:ℝ)^5) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).mpr hh').mul_left 58
  apply hp.of_norm_bounded
  intro k
  have hn : 0 < (((k+1:ℕ):ℝ)) := by positivity
  have he : Real.exp (-(((k+1:ℕ):ℝ))*h) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
  have hb := boundaryPoleCubicCoefficient_fourth_error_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
        boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
        boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4)| := by
      have hcos := Real.abs_cos_le_one (((k+1:ℕ):ℝ)*φ)
      have hcoef := abs_nonneg (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
        boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
        boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4))
      have h1 := mul_le_of_le_one_left hcoef he
      have h2 := mul_le_of_le_one_right (mul_nonneg (Real.exp_pos (-(((k+1:ℕ):ℝ))*h)).le hcoef) hcos
      linarith
    _ ≤ _ := hb

/-- Exact all-mode decomposition of the original cubic Fourier series into
universal cubic and quartic series plus its literal fifth-order residual. -/
theorem boundaryPoleCubicSeries_fourth_decomposition {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) :
    boundaryPoleCubicSeries c h φ =
      -boundaryCubicPrincipalCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 3 h φ +
      boundaryCubicFourthCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 4 h φ +
      boundaryPoleCubicFifthResidual c h φ := by
  have h3 := boundaryDampedCosinePowerSeries_summable (p := 3) (by norm_num) hh φ
  have h4 := boundaryDampedCosinePowerSeries_summable (p := 4) (by norm_num) hh φ
  have h5 := boundaryPoleCubicFifthResidual_summable hc hc1 hh φ
  have hs := ((h3.hasSum.mul_left (-boundaryCubicPrincipalCoefficient c (Real.artanh c+h))).add
    (h4.hasSum.mul_left (boundaryCubicFourthCoefficient c (Real.artanh c+h)))).add h5.hasSum
  have heq (k : ℕ) :
      -boundaryCubicPrincipalCoefficient c (Real.artanh c+h) *
          (Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^3)) +
        boundaryCubicFourthCoefficient c (Real.artanh c+h) *
          (Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^4)) +
        Real.exp (-(((k+1:ℕ):ℝ))*h)*
          (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
            boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
            boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4))*Real.cos (((k+1:ℕ):ℝ)*φ) =
        Real.exp (-(((k+1:ℕ):ℝ))*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.cos (((k+1:ℕ):ℝ)*φ) := by ring
  have hsum : HasSum (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h)*
      boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.cos (((k+1:ℕ):ℝ)*φ))
      (-boundaryCubicPrincipalCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 3 h φ +
        boundaryCubicFourthCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 4 h φ +
        boundaryPoleCubicFifthResidual c h φ) := by
    convert hs using 1
    · funext k
      exact (heq k).symm
    · rfl
  exact hsum.tsum_eq


end SteklovLean.Realization.Finite
