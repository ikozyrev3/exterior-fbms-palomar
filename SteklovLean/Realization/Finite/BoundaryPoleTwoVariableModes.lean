module

public import SteklovLean.Realization.Finite.BoundaryPoleLocalJets

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The exact cubic-order coefficient left after removing the universal
logarithmic and inverse-square modes from the actual boundary pole. -/
def boundaryPoleCubicCoefficient (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (-((criticality c+4*c^2-2*c*radialW t)*(n:ℝ)) +
    criticality c*(2*c-radialW t))/((n:ℝ)^2*greenModeNu c n)

/-- Exact mode decomposition for every actual positive Robin mode, with
no asymptotic or convergence assumptions. -/
theorem boundaryPoleCoefficient_twoVariable_decomposition {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundaryPoleCoefficient c n t = Real.exp (-(n:ℝ)*(t-Real.artanh c)) *
      (-(1/(n:ℝ))+(2*c-radialW t)/(n:ℝ)^2+boundaryPoleCubicCoefficient c n t) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hnu : greenModeNu c n ≠ 0 := (greenModeNu_pos hc hn).ne'
  rw [boundaryPoleCoefficient,greenDecayingMode_formula]
  unfold boundaryPoleCubicCoefficient
  field_simp
  dsimp [greenModeNu]
  ring

/-- The extracted remainder is uniformly cubic in the frequency over the
whole physical parameter range relevant to the critical limit. -/
theorem boundaryPoleCubicCoefficient_uniform_bound {c : ℝ} (hc : (1/2:ℝ) ≤ c)
    (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |boundaryPoleCubicCoefficient c n t| ≤ 12/(n:ℝ)^3 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hW := radialW_abs_le_one t
  have hcritval := abs_le.mp hcrit
  have hWval := abs_le.mp hW
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hcw : |2*c*radialW t| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (by linarith : 0 ≤ c)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show c ≤ 1 by linarith)) (abs_nonneg (radialW t))]
  have hA : |criticality c+4*c^2-2*c*radialW t| ≤ 7 := by
    have hh := abs_le.mp hcw
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hB : |criticality c*(2*c-radialW t)| ≤ 3 := by
    rw [abs_mul]
    have hh : |2*c-radialW t| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hcrit) (abs_nonneg (2*c-radialW t))]
  have hnum : |-((criticality c+4*c^2-2*c*radialW t)*(n:ℝ))+criticality c*(2*c-radialW t)| ≤ 12*(n:ℝ) := by
    have hh := abs_add_le (-(criticality c+4*c^2-2*c*radialW t)*(n:ℝ)) (criticality c*(2*c-radialW t))
    rw [abs_mul,abs_neg,abs_of_pos hn0] at hh
    simp only [neg_mul] at hh ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hn0.le]
  have hcrit_bound : criticality c ≤ 2*c := by unfold criticality; nlinarith
  have hnu : (n:ℝ)^2 ≤ greenModeNu c n := greenModeNu_lower_bound (by linarith) hn hcrit_bound
  have hnuPos : 0 < greenModeNu c n := greenModeNu_pos (by linarith) hn
  have hdenpos : 0 < (n:ℝ)^2 * greenModeNu c n := mul_pos (sq_pos_of_pos hn0) hnuPos
  unfold boundaryPoleCubicCoefficient
  rw [abs_div,abs_of_pos hdenpos]
  calc
    _ ≤ (12*(n:ℝ))/((n:ℝ)^2*greenModeNu c n) := div_le_div_of_nonneg_right hnum hdenpos.le
    _ ≤ (12*(n:ℝ))/((n:ℝ)^2*(n:ℝ)^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnu (sq_nonneg _)
    _ = 12/(n:ℝ)^3 := by field_simp
/-- Universal damped inverse-square cosine series on the closed half-plane. -/
def boundaryDampedSquareSeries (h φ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(((k+1:ℕ):ℝ))*h) * Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)

/-- The complete actual cubic remainder, retaining its dependence on the
original boundary parameter and radial Jacobi mode. -/
def boundaryPoleCubicSeries (c h φ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(((k+1:ℕ):ℝ))*h) *
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) * Real.cos (((k+1:ℕ):ℝ)*φ)

/-- Both two-variable residual series converge absolutely all the way to
the physical boundary, with a uniform n^-2 and n^-3 majorant. -/
theorem boundaryPole_twoVariable_series_summable {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) :
    Summable (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) * Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)) ∧
    Summable (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) * Real.cos (((k+1:ℕ):ℝ)*φ)) := by
  have h2 : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have h3 : Summable (fun k : ℕ => 12/(((k+1:ℕ):ℝ)^3)) := by
    have hb : Summable (fun k : ℕ => 1/(k:ℝ)^3) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).mpr hb).mul_left 12
  constructor
  · apply h2.of_norm_bounded
    intro k
    have hn : 0 < (((k+1:ℕ):ℝ)) := by positivity
    have he : Real.exp (-(((k+1:ℕ):ℝ))*h) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg (((k+1:ℕ):ℝ)))]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have := Real.abs_cos_le_one (((k+1:ℕ):ℝ)*φ)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos (((k+1:ℕ):ℝ)*φ)))]
  · apply h3.of_norm_bounded
    intro k
    have hn : 0 < (((k+1:ℕ):ℝ)) := by positivity
    have he : Real.exp (-(((k+1:ℕ):ℝ))*h) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
    have hb := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hcos := Real.abs_cos_le_one (((k+1:ℕ):ℝ)*φ)
    calc
      _ ≤ |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| := by
        have h1 := mul_le_of_le_one_left (abs_nonneg (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h))) he
        have h2 := mul_le_of_le_one_right (mul_nonneg (Real.exp_pos (-(((k+1:ℕ):ℝ))*h)).le
          (abs_nonneg (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)))) hcos
        linarith
      _ ≤ _ := hb

/-- The original boundary-pole field equals the explicit logarithm plus a
universal damped inverse-square series and an absolutely convergent cubic
remainder at every interior point. This identity includes frequency one. -/
theorem boundaryPolePullback_twoVariable_series_decomposition {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 < h)
    (v : AddCircle (2*Real.pi)) (φ : ℝ) :
    boundaryCylinderPolePullback c v (Real.artanh c+h) φ =
      radialW (Real.artanh c+h)/(2*criticality c) + dampedLogKernel h φ +
      (2*c-radialW (Real.artanh c+h))*boundaryDampedSquareSeries h φ +
      boundaryPoleCubicSeries c h φ := by
  have hmain := hasSum_dampedCosine_log hh φ
  obtain ⟨hsq,hcub⟩ := boundaryPole_twoVariable_series_summable hc hc1 hh.le φ
  have hsum := (hmain.add (hsq.hasSum.mul_left (2*c-radialW (Real.artanh c+h)))).add hcub.hasSum
  have heq (k : ℕ) :
      (-Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)) +
        (2*c-radialW (Real.artanh c+h)) *
          (Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^2))) +
        (Real.exp (-(((k+1:ℕ):ℝ))*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.cos (((k+1:ℕ):ℝ)*φ)) =
      boundaryPoleCoefficient c (k+1) (Real.artanh c+h)*Real.cos (((k+1:ℕ):ℝ)*φ) := by
    rw [boundaryPoleCoefficient_twoVariable_decomposition (show 0 < c by linarith) (show 1 ≤ k+1 by omega)]
    simp only [add_sub_cancel_left]
    ring
  have hsum' : HasSum (fun k : ℕ => boundaryPoleCoefficient c (k+1) (Real.artanh c+h)*
      Real.cos (((k+1:ℕ):ℝ)*φ))
      (dampedLogKernel h φ + (2*c-radialW (Real.artanh c+h))*boundaryDampedSquareSeries h φ +
        boundaryPoleCubicSeries c h φ) := by
    convert hsum using 1
    · funext k
      exact (heq k).symm
    · rfl
  rw [boundaryCylinderPolePullback_eq_local_tsum hc hc1 (by linarith) v φ,hsum'.tsum_eq]
  ring
end SteklovLean.Realization.Finite


