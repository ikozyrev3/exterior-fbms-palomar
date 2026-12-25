module

public import SteklovLean.Realization.Finite.BoundaryCubicFourthMode

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- Exact fifth and sixth inverse-frequency coefficients in the actual
cubic Robin mode; no large-frequency cutoff is introduced. -/
def boundaryCubicFifthPrincipalCoefficient (c t : ℝ) : ℝ :=
  -criticality c*boundaryCubicPrincipalCoefficient c t-2*c*boundaryCubicFourthCoefficient c t

def boundaryCubicSixthPrincipalCoefficient (c t : ℝ) : ℝ :=
  criticality c*boundaryCubicFourthCoefficient c t-2*c*boundaryCubicFifthPrincipalCoefficient c t

/-- Exact frequency identity through order six, including frequency one. -/
theorem boundaryPoleCubicCoefficient_sixth_identity {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundaryPoleCubicCoefficient c n t + boundaryCubicPrincipalCoefficient c t/(n:ℝ)^3 -
      boundaryCubicFourthCoefficient c t/(n:ℝ)^4 - boundaryCubicFifthPrincipalCoefficient c t/(n:ℝ)^5 -
      boundaryCubicSixthPrincipalCoefficient c t/(n:ℝ)^6 =
      ((criticality c*boundaryCubicFifthPrincipalCoefficient c t-2*c*boundaryCubicSixthPrincipalCoefficient c t)*(n:ℝ) +
        criticality c*boundaryCubicSixthPrincipalCoefficient c t) /
          ((n:ℝ)^6*greenModeNu c n) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hnu : greenModeNu c n ≠ 0 := (greenModeNu_pos hc hn).ne'
  rw [boundaryPoleCubicCoefficient_fourth_identity hc hn t]
  unfold boundaryCubicSixthPrincipalCoefficient boundaryCubicFifthPrincipalCoefficient
  field_simp
  dsimp [greenModeNu]
  ring

/-- The next two coefficients are uniformly bounded over the full
admissible range and every radial coordinate. -/
theorem boundaryCubicFifthSixthPrincipalCoefficient_abs_le {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (t : ℝ) :
    |boundaryCubicFifthPrincipalCoefficient c t| ≤ 41 ∧
      |boundaryCubicSixthPrincipalCoefficient c t| ≤ 99 := by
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
  have h2b : |2*c*boundaryCubicFourthCoefficient c t| ≤ 34 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hc0]
    nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (abs_nonneg (boundaryCubicFourthCoefficient c t))]
  have h5 : |boundaryCubicFifthPrincipalCoefficient c t| ≤ 41 := by
    have ht := abs_sub (-criticality c*boundaryCubicPrincipalCoefficient c t) (2*c*boundaryCubicFourthCoefficient c t)
    simp only [neg_mul,abs_neg] at ht
    dsimp [boundaryCubicFifthPrincipalCoefficient]
    have ht' : |(-criticality c*boundaryCubicPrincipalCoefficient c t)-2*c*boundaryCubicFourthCoefficient c t| ≤
        |criticality c*boundaryCubicPrincipalCoefficient c t| + |2*c*boundaryCubicFourthCoefficient c t| := by
      simpa only [neg_mul] using ht
    linarith
  refine ⟨h5,?_⟩
  have h25 : |2*c*boundaryCubicFifthPrincipalCoefficient c t| ≤ 82 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hc0]
    nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (abs_nonneg (boundaryCubicFifthPrincipalCoefficient c t))]
  have ht := abs_sub (criticality c*boundaryCubicFourthCoefficient c t)
    (2*c*boundaryCubicFifthPrincipalCoefficient c t)
  dsimp [boundaryCubicSixthPrincipalCoefficient]
  linarith

/-- After all four principal powers have been removed, the actual mode
has an inverse-seventh bound uniform in the complete article range. -/
theorem boundaryPoleCubicCoefficient_sixth_error_bound {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |boundaryPoleCubicCoefficient c n t + boundaryCubicPrincipalCoefficient c t/(n:ℝ)^3 -
      boundaryCubicFourthCoefficient c t/(n:ℝ)^4 - boundaryCubicFifthPrincipalCoefficient c t/(n:ℝ)^5 -
      boundaryCubicSixthPrincipalCoefficient c t/(n:ℝ)^6| ≤ 338/(n:ℝ)^7 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc0 : 0 < c := by linarith
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  obtain ⟨h5,h6⟩ := boundaryCubicFifthSixthPrincipalCoefficient_abs_le hc hc1 t
  have hcrit5 : |criticality c*boundaryCubicFifthPrincipalCoefficient c t| ≤ 41 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hcrit h5 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have hcrit6 : |criticality c*boundaryCubicSixthPrincipalCoefficient c t| ≤ 99 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hcrit h6 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have h2c6 : |2*c*boundaryCubicSixthPrincipalCoefficient c t| ≤ 198 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hc0]
    nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (abs_nonneg (boundaryCubicSixthPrincipalCoefficient c t))]
  have hcoef : |criticality c*boundaryCubicFifthPrincipalCoefficient c t-2*c*boundaryCubicSixthPrincipalCoefficient c t| ≤ 239 := by
    have hh := abs_sub (criticality c*boundaryCubicFifthPrincipalCoefficient c t)
      (2*c*boundaryCubicSixthPrincipalCoefficient c t)
    linarith
  have hnum : |(criticality c*boundaryCubicFifthPrincipalCoefficient c t-2*c*boundaryCubicSixthPrincipalCoefficient c t)*(n:ℝ) +
      criticality c*boundaryCubicSixthPrincipalCoefficient c t| ≤ 338*(n:ℝ) := by
    have ht := abs_add_le ((criticality c*boundaryCubicFifthPrincipalCoefficient c t-2*c*boundaryCubicSixthPrincipalCoefficient c t)*(n:ℝ))
      (criticality c*boundaryCubicSixthPrincipalCoefficient c t)
    rw [abs_mul,abs_of_pos hn0] at ht
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hcoef)]
  have hcrit_bound : criticality c ≤ 2*c := by unfold criticality; nlinarith
  have hnu : (n:ℝ)^2 ≤ greenModeNu c n := greenModeNu_lower_bound hc0.le hn hcrit_bound
  have hnuPos : 0 < greenModeNu c n := greenModeNu_pos hc0 hn
  have hdenpos : 0 < (n:ℝ)^6*greenModeNu c n := mul_pos (pow_pos hn0 _) hnuPos
  rw [boundaryPoleCubicCoefficient_sixth_identity hc0 hn,abs_div,abs_of_pos hdenpos]
  calc
    _ ≤ (338*(n:ℝ))/((n:ℝ)^6*greenModeNu c n) := div_le_div_of_nonneg_right hnum hdenpos.le
    _ ≤ (338*(n:ℝ))/((n:ℝ)^6*(n:ℝ)^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnu (pow_nonneg hn0.le _)
    _ = 338/(n:ℝ)^7 := by field_simp

/-- The literal seventh-order remainder of the original boundary pole. -/
def boundaryPoleCubicSeventhResidual (c h φ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(((k+1:ℕ):ℝ))*h) *
    (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
      boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
      boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4) -
      boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^5) -
      boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^6)) *
        Real.cos (((k+1:ℕ):ℝ)*φ)

/-- Absolute summability of the genuine seventh residual holds on the
whole closed native half-plane. -/
theorem boundaryPoleCubicSeventhResidual_summable {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) :
    Summable (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
        boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
        boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4) -
        boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^5) -
        boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^6)) *
          Real.cos (((k+1:ℕ):ℝ)*φ)) := by
  have hp : Summable (fun k : ℕ => 338/(((k+1:ℕ):ℝ)^7)) := by
    have hh' : Summable (fun k : ℕ => 1/(k:ℝ)^7) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).mpr hh').mul_left 338
  apply hp.of_norm_bounded
  intro k
  let n : ℝ := ((k+1:ℕ):ℝ)
  let b : ℝ := boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
    boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/n^3 -
    boundaryCubicFourthCoefficient c (Real.artanh c+h)/n^4 -
    boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h)/n^5 -
    boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)/n^6
  have hn : 0 < n := by dsimp [n]; positivity
  have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb : |b| ≤ 338/n^7 := by
    simpa [b,n] using boundaryPoleCubicCoefficient_sixth_error_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
  change ‖Real.exp (-n*h)*b*Real.cos (n*φ)‖ ≤ 338/n^7
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ |b| := by
      have h1 := mul_le_of_le_one_left (abs_nonneg b) he
      have h2 := mul_le_of_le_one_right (mul_nonneg (Real.exp_pos (-n*h)).le (abs_nonneg b)) (Real.abs_cos_le_one (n*φ))
      linarith
    _ ≤ _ := hb

/-- Exact decomposition of the earlier fifth-frequency residual into the
actual fifth and sixth principal terms and the seventh residual. -/
theorem boundaryPoleCubicFifthResidual_sixth_decomposition {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) :
    boundaryPoleCubicFifthResidual c h φ =
      boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 5 h φ +
      boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 6 h φ +
      boundaryPoleCubicSeventhResidual c h φ := by
  have h5 := boundaryDampedCosinePowerSeries_summable (p := 5) (by norm_num) hh φ
  have h6 := boundaryDampedCosinePowerSeries_summable (p := 6) (by norm_num) hh φ
  have h7 := boundaryPoleCubicSeventhResidual_summable hc hc1 hh φ
  have hs := ((h5.hasSum.mul_left (boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h))).add
    (h6.hasSum.mul_left (boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)))).add h7.hasSum
  have heq (k : ℕ) :
      boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h) *
          (Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^5)) +
        boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h) *
          (Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^6)) +
        Real.exp (-(((k+1:ℕ):ℝ))*h)*
          (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
            boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
            boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4) -
            boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^5) -
            boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^6))*Real.cos (((k+1:ℕ):ℝ)*φ) =
        Real.exp (-(((k+1:ℕ):ℝ))*h)*
          (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
            boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
            boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4))*Real.cos (((k+1:ℕ):ℝ)*φ) := by ring
  have hsum : HasSum (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h)*
      (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
        boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
        boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4))*Real.cos (((k+1:ℕ):ℝ)*φ))
      (boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 5 h φ +
        boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)*boundaryDampedCosinePowerSeries 6 h φ +
        boundaryPoleCubicSeventhResidual c h φ) := by
    convert hs using 1
    · funext k
      exact (heq k).symm
    · rfl
  exact hsum.tsum_eq


end SteklovLean.Realization.Finite
