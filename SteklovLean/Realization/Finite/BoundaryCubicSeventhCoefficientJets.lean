module

public import SteklovLean.Realization.Finite.BoundaryCubicSixthMode

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The actual coefficient of the seventh-order remainder after exact
extraction of the four lower inverse powers. -/
def boundaryCubicSeventhCoefficient (c h : ℝ) (k : ℕ) : ℝ :=
  boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) +
    boundaryCubicPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^3) -
    boundaryCubicFourthCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^4) -
    boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^5) -
    boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+h)/(((k+1:ℕ):ℝ)^6)

/-- Exact slope of the seventh coefficient in the original radial profile. -/
def boundaryCubicSeventhRadialSlope (c : ℝ) (n : ℕ) : ℝ :=
  let d := criticality c
  let p := 4*c*d+8*c^3
  let q := -(d^2+12*c^2*d+16*c^4)
  ((d*p-2*c*q)*(n:ℝ)+d*q)/((n:ℝ)^6*greenModeNu c n)

/-- The actual seventh coefficient depends affinely on the true Jacobi
radial profile, with all frequencies including one. -/
theorem boundaryCubicSeventhCoefficient_radial_affine {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (k : ℕ) (h : ℝ) :
    boundaryCubicSeventhCoefficient c h k = boundaryCubicSeventhCoefficient c 0 k +
      boundaryCubicSeventhRadialSlope c (k+1)*(radialW (Real.artanh c+h)-c) := by
  have hc0 : 0 < c := by linarith
  have hn : (0:ℝ) < (((k+1:ℕ):ℝ)) := by positivity
  have hnu : greenModeNu c (k+1) ≠ 0 := (greenModeNu_pos hc0 (by omega)).ne'
  have hW := radialW_boundary hc0 hc1
  rw [boundaryCubicSeventhCoefficient,boundaryCubicSeventhCoefficient]
  rw [boundaryPoleCubicCoefficient_sixth_identity hc0 (show 1 ≤ k+1 by omega),
    boundaryPoleCubicCoefficient_sixth_identity hc0 (show 1 ≤ k+1 by omega)]
  simp only [add_zero]
  unfold boundaryCubicSeventhRadialSlope boundaryCubicSixthPrincipalCoefficient
    boundaryCubicFifthPrincipalCoefficient boundaryCubicFourthCoefficient boundaryCubicPrincipalCoefficient
  rw [hW]
  field_simp
  ring

/-- The exact slope has uniform inverse-seventh decay throughout the
admissible annulus parameter interval. -/
theorem boundaryCubicSeventhRadialSlope_uniform_bound {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) :
    |boundaryCubicSeventhRadialSlope c n| ≤ 99/(n:ℝ)^7 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc0 : 0 < c := by linarith
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hc3 : c^3 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ 1-c^2 by linarith)]
  have hc4 : c^4 ≤ 1 := by nlinarith [sq_nonneg (1-c^2)]
  let d := criticality c
  let p := 4*c*d+8*c^3
  let q := -(d^2+12*c^2*d+16*c^4)
  have hp : |p| ≤ 12 := by
    have htri := abs_add_le (4*c*d) (8*c^3)
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos hc0,
      abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos (pow_pos hc0 3)] at htri
    dsimp [p,d] at *
    nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (abs_nonneg (criticality c))]
  have hq : |q| ≤ 29 := by
    have hd2 : |d^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg d)]; dsimp [d]; nlinarith [abs_le.mp hcrit]
    have hmid : |12*c^2*d| ≤ 12 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12),abs_of_nonneg (sq_nonneg c)]
      dsimp [d]
      nlinarith [mul_nonneg (show 0 ≤ 1-c^2 by linarith) (abs_nonneg (criticality c))]
    have hlast : |16*c^4| ≤ 16 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16),abs_of_nonneg (by positivity : 0 ≤ c^4)]
      nlinarith
    have ht := abs_add_le (d^2+12*c^2*d) (16*c^4)
    have ht' := abs_add_le (d^2) (12*c^2*d)
    dsimp [q]
    rw [abs_neg]
    linarith
  have hdp : |d*p| ≤ 12 := by
    rw [abs_mul]
    have hh := mul_le_mul hcrit hp (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    dsimp [d] at *
    linarith
  have hdq : |d*q| ≤ 29 := by
    rw [abs_mul]
    have hh := mul_le_mul hcrit hq (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    dsimp [d] at *
    linarith
  have h2q : |2*c*q| ≤ 58 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hc0]
    nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (abs_nonneg q)]
  have hcoef : |d*p-2*c*q| ≤ 70 := by
    have hh := abs_sub (d*p) (2*c*q)
    linarith
  have hnum : |(d*p-2*c*q)*(n:ℝ)+d*q| ≤ 99*(n:ℝ) := by
    have hh := abs_add_le ((d*p-2*c*q)*(n:ℝ)) (d*q)
    rw [abs_mul,abs_of_pos hn0] at hh
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hcoef)]
  have hcrit_bound : criticality c ≤ 2*c := by unfold criticality; nlinarith
  have hnu : (n:ℝ)^2 ≤ greenModeNu c n := greenModeNu_lower_bound hc0.le hn hcrit_bound
  have hnuPos : 0 < greenModeNu c n := greenModeNu_pos hc0 hn
  have hdenpos : 0 < (n:ℝ)^6*greenModeNu c n := mul_pos (pow_pos hn0 _) hnuPos
  change |((d*p-2*c*q)*(n:ℝ)+d*q)/((n:ℝ)^6*greenModeNu c n)| ≤ _
  rw [abs_div,abs_of_pos hdenpos]
  calc
    _ ≤ (99*(n:ℝ))/((n:ℝ)^6*greenModeNu c n) := div_le_div_of_nonneg_right hnum hdenpos.le
    _ ≤ (99*(n:ℝ))/((n:ℝ)^6*(n:ℝ)^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnu (pow_nonneg hn0.le _)
    _ = 99/(n:ℝ)^7 := by field_simp

/-- Every radial derivative of the actual seventh-frequency coefficient
retains inverse-seventh decay, uniformly for nonnegative native heights. -/
theorem boundaryCubicSeventhCoefficient_radial_derivatives_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ k : ℕ, ∀ h : ℝ, 0 ≤ h →
        |iteratedDeriv m (fun x => boundaryCubicSeventhCoefficient c x k) h| ≤
          C/(((k+1:ℕ):ℝ)^7) := by
  cases m with
  | zero =>
    refine ⟨338,by norm_num,?_⟩
    intro c hc hc1 k h hh
    simpa [boundaryCubicSeventhCoefficient] using
      boundaryPoleCubicCoefficient_sixth_error_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
  | succ m =>
    obtain ⟨A,hA,hW⟩ := radialW_iteratedDeriv_succ_exp_bound m
    refine ⟨99*A,by positivity,?_⟩
    intro c hc hc1 k h hh
    have hc0 : 0 < c := by linarith
    have hn : (0:ℝ) < (((k+1:ℕ):ℝ)) := by positivity
    have hslope := boundaryCubicSeventhRadialSlope_uniform_bound hc hc1 (show 1 ≤ k+1 by omega)
    have htime : 0 ≤ Real.artanh c+h := add_nonneg (Real.artanh_nonneg hc0.le) hh
    have hexp : Real.exp (-2*(Real.artanh c+h)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hradial : |iteratedDeriv (m+1) radialW (Real.artanh c+h)| ≤ A := by
      exact (hW _).trans (by nlinarith [Real.exp_pos (-2*(Real.artanh c+h))])
    have he : (fun x => boundaryCubicSeventhCoefficient c x k) =
        (fun x => (boundaryCubicSeventhCoefficient c 0 k-boundaryCubicSeventhRadialSlope c (k+1)*c) +
          boundaryCubicSeventhRadialSlope c (k+1)*radialW (Real.artanh c+x)) := by
      funext x
      rw [boundaryCubicSeventhCoefficient_radial_affine hc hc1 k x]
      ring
    rw [he,iteratedDeriv_const_add (by omega),iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_add (m+1) radialW (Real.artanh c)) h,abs_mul]
    calc
      _ ≤ (99/(((k+1:ℕ):ℝ)^7))*A := mul_le_mul hslope hradial (abs_nonneg _) (by positivity)
      _ = (99*A)/(((k+1:ℕ):ℝ)^7) := by ring


/-- The original damped seventh-order radial mode, before angular
multiplication and without replacing any source coefficient. -/
def boundaryCubicSeventhDampedRadialMode (c : ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  Real.exp (-(((k+1:ℕ):ℝ))*h)*boundaryCubicSeventhCoefficient c h k

/-- All genuine radial derivatives of the damped seventh-order mode have
uniform frequency growth n^m/n^7 on the physical side. -/
theorem boundaryCubicSeventhDampedRadialMode_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ k : ℕ, ∀ h : ℝ, 0 ≤ h →
        |iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h| ≤
          C*(((k+1:ℕ):ℝ)^m)/(((k+1:ℕ):ℝ)^7) := by
  choose A hA hAbound using boundaryCubicSeventhCoefficient_radial_derivatives_bound
  let B : ℝ := ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)*A (m-i)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA _).le)
  refine ⟨B+1,by linarith,?_⟩
  intro c hc hc1 k h hh
  let n : ℝ := ((k+1:ℕ):ℝ)
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hn : 0 < n := by linarith
  have he : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-n*x)) := by fun_prop
  have hf : ContDiff ℝ ∞ (fun x : ℝ => boundaryCubicSeventhCoefficient c x k) := by
    have heq : (fun x => boundaryCubicSeventhCoefficient c x k) =
        (fun x => (boundaryCubicSeventhCoefficient c 0 k-boundaryCubicSeventhRadialSlope c (k+1)*c) +
          boundaryCubicSeventhRadialSlope c (k+1)*radialW (Real.artanh c+x)) := by
      funext x
      rw [boundaryCubicSeventhCoefficient_radial_affine hc hc1 k x]
      ring
    rw [heq]
    fun_prop
  have hexp : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  change |iteratedDeriv m ((fun x : ℝ => Real.exp (-n*x)) *
    (fun x => boundaryCubicSeventhCoefficient c x k)) h| ≤ (B+1)*n^m/n^7
  rw [iteratedDeriv_mul (he.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), |(m.choose i : ℝ)*
        iteratedDeriv i (fun x : ℝ => Real.exp (-n*x)) h *
        iteratedDeriv (m-i) (fun x => boundaryCubicSeventhCoefficient c x k) h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m+1), ((m.choose i : ℝ)*A (m-i))*(n^m/n^7) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hcoef := hAbound (m-i) c hc hc1 k h hh
      change |iteratedDeriv (m-i) (fun x => boundaryCubicSeventhCoefficient c x k) h| ≤ A (m-i)/n^7 at hcoef
      have hpow : n^i ≤ n^m := pow_le_pow_right₀ hn1 hi'
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),iteratedDeriv_exp_const_mul,
        abs_mul,abs_pow,abs_neg,abs_of_pos hn,abs_of_pos (Real.exp_pos _)]
      have hmain : n^i*Real.exp (-n*h)*
          |iteratedDeriv (m-i) (fun x => boundaryCubicSeventhCoefficient c x k) h| ≤
            n^m*(A (m-i)/n^7) := by
        have h1 := mul_le_mul_of_nonneg_left hcoef (mul_nonneg (pow_nonneg hn.le i) (Real.exp_pos (-n*h)).le)
        have h2 : n^i*Real.exp (-n*h) ≤ n^m := by
          exact (mul_le_of_le_one_right (pow_nonneg hn.le _) hexp).trans hpow
        have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg (hA (m-i)).le (pow_nonneg hn.le 7))
        nlinarith
      have hm := mul_le_mul_of_nonneg_left hmain (show 0 ≤ (m.choose i : ℝ) by positivity)
      convert hm using 1 <;> ring
    _ = B*(n^m/n^7) := by dsimp [B]; rw [Finset.sum_mul]
    _ ≤ (B+1)*n^m/n^7 := by
      have hh' := mul_le_mul_of_nonneg_right (show B ≤ B+1 by linarith)
        (show 0 ≤ n^m/n^7 by positivity)
      convert hh' using 1 <;> ring


/-- Mixed series of the genuine radial and angular derivatives of each
actual damped seventh-order mode. -/
def boundaryCubicSeventhMixedJet (m l : ℕ) (c h φ : ℝ) : ℝ :=
  ∑' k : ℕ, iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h *
    iteratedDeriv l (fun x : ℝ => Real.cos (((k+1:ℕ):ℝ)*x)) φ

/-- A single summable majorant controls each original mixed mode whenever
the total derivative order is at most five. -/
theorem boundaryCubicSeventhMixedJet_uniform_majorant (m l : ℕ) (hml : m+l ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ h : ℝ, 0 ≤ h → ∀ φ : ℝ, ∀ k : ℕ,
        ‖iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h *
          iteratedDeriv l (fun x : ℝ => Real.cos (((k+1:ℕ):ℝ)*x)) φ‖ ≤
            C/(((k+1:ℕ):ℝ)^2) := by
  obtain ⟨C,hC,hbound⟩ := boundaryCubicSeventhDampedRadialMode_iteratedDeriv_bound m
  refine ⟨C,hC,?_⟩
  intro c hc hc1 h hh φ k
  let n : ℝ := ((k+1:ℕ):ℝ)
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hn : 0 < n := by linarith
  have hr : |iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h| ≤ C*n^m/n^7 := by
    simpa [n] using hbound c hc hc1 k h hh
  have ha : |iteratedDeriv l (fun x : ℝ => Real.cos (n*x)) φ| ≤ n^l := by
    simpa [n] using boundaryModeCosine_iteratedDeriv_bound l (k+1) φ
  have hp : n^(m+l) ≤ n^5 := pow_le_pow_right₀ hn1 hml
  change ‖iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h *
    iteratedDeriv l (fun x : ℝ => Real.cos (n*x)) φ‖ ≤ C/n^2
  rw [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ (C*n^m/n^7)*n^l := mul_le_mul hr ha (abs_nonneg _) (by positivity)
    _ = C*n^(m+l)/n^7 := by rw [pow_add]; ring
    _ ≤ C*n^5/n^7 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) (pow_nonneg hn.le _)
    _ = C/n^2 := by field_simp

/-- The mixed series converges absolutely on the entire closed side. -/
theorem boundaryCubicSeventhMixedJet_summable {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h)
    (m l : ℕ) (hml : m+l ≤ 5) (φ : ℝ) :
    Summable (fun k : ℕ => iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h *
      iteratedDeriv l (fun x : ℝ => Real.cos (((k+1:ℕ):ℝ)*x)) φ) := by
  obtain ⟨C,hC,hbound⟩ := boundaryCubicSeventhMixedJet_uniform_majorant m l hml
  have hmajor : Summable (fun k : ℕ => C/(((k+1:ℕ):ℝ)^2)) := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left C
  exact hmajor.of_norm_bounded (hbound c hc hc1 h hh φ)

/-- The true radial mode is smooth at every real height; only its uniform
estimate is restricted to the physical side. -/
theorem boundaryCubicSeventhDampedRadialMode_contDiff {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (k : ℕ) :
    ContDiff ℝ ∞ (boundaryCubicSeventhDampedRadialMode c k) := by
  have heq : (fun x => boundaryCubicSeventhCoefficient c x k) =
      (fun x => (boundaryCubicSeventhCoefficient c 0 k-boundaryCubicSeventhRadialSlope c (k+1)*c) +
        boundaryCubicSeventhRadialSlope c (k+1)*radialW (Real.artanh c+x)) := by
    funext x
    rw [boundaryCubicSeventhCoefficient_radial_affine hc hc1 k x]
    ring
  have hf : ContDiff ℝ ∞ (fun x => boundaryCubicSeventhCoefficient c x k) := by
    rw [heq]
    fun_prop
  unfold boundaryCubicSeventhDampedRadialMode
  exact (show ContDiff ℝ ∞ (fun h : ℝ => Real.exp (-(((k+1:ℕ):ℝ))*h)) by fun_prop).mul hf

/-- Termwise radial differentiation on the open physical side, with a
majorant valid uniformly all the way to the boundary. -/
theorem boundaryCubicSeventhMixedJet_hasDerivAt_radial {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 < h)
    (m l : ℕ) (hml : m+l < 5) (φ : ℝ) :
    HasDerivAt (fun x => boundaryCubicSeventhMixedJet m l c x φ)
      (boundaryCubicSeventhMixedJet (m+1) l c h φ) h := by
  obtain ⟨C,hC,hbound⟩ := boundaryCubicSeventhMixedJet_uniform_majorant (m+1) l (by omega)
  let u : ℕ → ℝ := fun k => C/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left C
  have hd (k : ℕ) (x : ℝ) : HasDerivAt
      (fun t => iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) t *
        iteratedDeriv l (fun y : ℝ => Real.cos (((k+1:ℕ):ℝ)*y)) φ)
      (iteratedDeriv (m+1) (boundaryCubicSeventhDampedRadialMode c k) x *
        iteratedDeriv l (fun y : ℝ => Real.cos (((k+1:ℕ):ℝ)*y)) φ) x := by
    rw [iteratedDeriv_succ]
    exact ((ContDiff.differentiable_iteratedDeriv' m
      ((boundaryCubicSeventhDampedRadialMode_contDiff hc hc1 k).of_le (by simp)) x).hasDerivAt).mul_const _
  unfold boundaryCubicSeventhMixedJet
  apply hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi (0:ℝ)).isPreconnected
    (fun k x _ => hd k x) _ hh
    (boundaryCubicSeventhMixedJet_summable hc hc1 hh.le m l (by omega) φ) hh
  intro k x hx
  exact hbound c hc hc1 x hx.le φ k

/-- Termwise angular differentiation is valid even on the physical edge. -/
theorem boundaryCubicSeventhMixedJet_hasDerivAt_angular {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h)
    (m l : ℕ) (hml : m+l < 5) (φ : ℝ) :
    HasDerivAt (boundaryCubicSeventhMixedJet m l c h)
      (boundaryCubicSeventhMixedJet m (l+1) c h φ) φ := by
  obtain ⟨C,hC,hbound⟩ := boundaryCubicSeventhMixedJet_uniform_majorant m (l+1) (by omega)
  let u : ℕ → ℝ := fun k => C/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left C
  have hd (k : ℕ) (y : ℝ) : HasDerivAt
      (fun x => iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h *
        iteratedDeriv l (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) x)
      (iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h *
        iteratedDeriv (l+1) (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) y) y := by
    have hcos : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) := by fun_prop
    rw [iteratedDeriv_succ]
    exact ((ContDiff.differentiable_iteratedDeriv' l (hcos.of_le (by simp)) y).hasDerivAt).const_mul _
  unfold boundaryCubicSeventhMixedJet
  apply hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ
    (fun k y _ => hd k y) _ (mem_univ φ)
    (boundaryCubicSeventhMixedJet_summable hc hc1 hh m l (by omega) φ) (mem_univ φ)
  intro k y _
  exact hbound c hc hc1 h hh y k


/-- The actual angular derivatives of the seventh residual, through order
five, are precisely the sums of differentiated original modes. -/
theorem boundaryPoleCubicSeventhResidual_angular_iteratedDeriv {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h)
    (l : ℕ) (hl : l ≤ 5) (φ : ℝ) :
    iteratedDeriv l (boundaryPoleCubicSeventhResidual c h) φ = boundaryCubicSeventhMixedJet 0 l c h φ := by
  have hzero : boundaryPoleCubicSeventhResidual c h = boundaryCubicSeventhMixedJet 0 0 c h := by
    funext x
    rfl
  rw [hzero]
  induction l generalizing φ with
  | zero => rfl
  | succ l ih =>
    have he : iteratedDeriv l (boundaryCubicSeventhMixedJet 0 0 c h) = boundaryCubicSeventhMixedJet 0 l c h :=
      funext (fun x => ih (by omega) x)
    rw [iteratedDeriv_succ,he]
    exact (boundaryCubicSeventhMixedJet_hasDerivAt_angular hc hc1 hh 0 l (by omega) φ).deriv

/-- Every actual mixed radial/angular derivative through total order five
is the absolutely convergent sum of its literal differentiated modes. -/
theorem boundaryPoleCubicSeventhResidual_mixed_iteratedDeriv {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 < h)
    (m l : ℕ) (hml : m+l ≤ 5) (φ : ℝ) :
    iteratedDeriv m (fun x => iteratedDeriv l (boundaryPoleCubicSeventhResidual c x) φ) h =
      boundaryCubicSeventhMixedJet m l c h φ := by
  induction m generalizing h with
  | zero =>
    simpa only [iteratedDeriv_zero] using
      boundaryPoleCubicSeventhResidual_angular_iteratedDeriv hc hc1 hh.le l (by omega) φ
  | succ m ih =>
    have he : iteratedDeriv m (fun x => iteratedDeriv l (boundaryPoleCubicSeventhResidual c x) φ) =ᶠ[𝓝 h]
        (fun x => boundaryCubicSeventhMixedJet m l c x φ) := by
      filter_upwards [Ioi_mem_nhds hh] with x hx
      exact ih hx (by omega)
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (boundaryCubicSeventhMixedJet_hasDerivAt_radial hc hc1 hh m l (by omega) φ).deriv

/-- All these genuine mixed derivatives are uniformly bounded in the
article parameter and up to the edge of the native half-plane. -/
theorem boundaryPoleCubicSeventhResidual_mixed_jets_uniform_bound (m l : ℕ) (hml : m+l ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ h : ℝ, 0 < h → ∀ φ : ℝ,
        |iteratedDeriv m (fun x => iteratedDeriv l (boundaryPoleCubicSeventhResidual c x) φ) h| ≤ C := by
  obtain ⟨A,hA,hbound⟩ := boundaryCubicSeventhMixedJet_uniform_majorant m l hml
  let u : ℕ → ℝ := fun k => A/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left A
  let C := (∑' k, u k)+1
  have hC : 0 < C := by
    have h : (0:ℝ) ≤ ∑' k : ℕ, u k := tsum_nonneg (fun k => show 0 ≤ u k by dsimp [u]; positivity)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro c hc hc1 h hh φ
  rw [boundaryPoleCubicSeventhResidual_mixed_iteratedDeriv hc hc1 hh m l hml φ]
  unfold boundaryCubicSeventhMixedJet
  have hsum := tsum_of_norm_bounded hu.hasSum (fun k => hbound c hc hc1 h hh.le φ k)
  change ‖∑' k : ℕ, iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) h *
    iteratedDeriv l (fun x : ℝ => Real.cos (((k+1:ℕ):ℝ)*x)) φ‖ ≤ ∑' k, u k at hsum
  rw [← Real.norm_eq_abs]
  exact hsum.trans (by dsimp [C]; linarith)


end SteklovLean.Realization.Finite
