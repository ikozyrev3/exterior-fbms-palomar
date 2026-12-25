module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.BoundaryPoleTwoVariableModes
public import SteklovLean.Realization.Finite.BoundarySeriesDerivative

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The genuine cubic coefficient has an explicit derivative in the actual
radial variable; no derivative of an invented remainder is substituted. -/
theorem boundaryPoleCubicCoefficient_hasDerivAt (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (boundaryPoleCubicCoefficient c n)
      (((2*c*(n:ℝ)-criticality c)*(1-radialW t^2))/((n:ℝ)^2*greenModeNu c n)) t := by
  have hW := radialW_derivative t
  unfold boundaryPoleCubicCoefficient
  have h := (((((hW.const_mul (-2*c)).const_add (criticality c+4*c^2)).mul_const (n:ℝ)).neg).add
    ((hW.neg.const_add (2*c)).const_mul (criticality c))).div_const ((n:ℝ)^2*greenModeNu c n)
  convert h using 1 <;> (try funext x) <;>
    (try simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Function.comp_apply]) <;> ring

/-- Uniform n^-3 bound for the radial derivative of the actual cubic
coefficient, including the exceptional first frequency. -/
theorem boundaryPoleCubicCoefficient_deriv_uniform_bound {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |((2*c*(n:ℝ)-criticality c)*(1-radialW t^2))/((n:ℝ)^2*greenModeNu c n)| ≤ 4/(n:ℝ)^3 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc0 : 0 < c := by linarith
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hW := radialW_abs_le_one t
  have hsq : radialW t^2 ≤ 1 := by
    have hh := mul_self_le_mul_self (abs_nonneg (radialW t)) hW
    nlinarith [sq_abs (radialW t)]
  have hpot0 : 0 ≤ 1-radialW t^2 := by linarith
  have hpot : |1-radialW t^2| ≤ 1 := by rw [abs_of_nonneg hpot0]; nlinarith [sq_nonneg (radialW t)]
  have hcoeff : |2*c*(n:ℝ)-criticality c| ≤ 4*(n:ℝ) := by
    have hh := abs_sub (2*c*(n:ℝ)) (criticality c)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*c*(n:ℝ))] at hh
    have hp : 0 ≤ (1-c)*(n:ℝ) := mul_nonneg (by linarith) hn0.le
    nlinarith
  have hnubound : (n:ℝ)^2 ≤ greenModeNu c n :=
    greenModeNu_lower_bound hc0.le hn (by unfold criticality; nlinarith)
  have hnu : 0 < greenModeNu c n := greenModeNu_pos hc0 hn
  have hden : 0 < (n:ℝ)^2*greenModeNu c n := by positivity
  rw [abs_div,abs_mul,abs_of_pos hden]
  calc
    _ ≤ (4*(n:ℝ)*1)/((n:ℝ)^2*greenModeNu c n) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul hcoeff hpot (abs_nonneg _) (by positivity)
    _ ≤ (4*(n:ℝ))/((n:ℝ)^2*(n:ℝ)^2) := by
      simp only [mul_one]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnubound (sq_nonneg _)
    _ = 4/(n:ℝ)^3 := by field_simp

/-- Differentiated summand of the original cubic pole series in the
outward native radial coordinate. -/
def boundaryPoleCubicRadialModeDerivative (c h φ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(((k+1:ℕ):ℝ))*h) *
    (((2*c*(((k+1:ℕ):ℝ))-criticality c)*(1-radialW (Real.artanh c+h)^2))/
      ((((k+1:ℕ):ℝ)^2)*greenModeNu c (k+1)) -
      (((k+1:ℕ):ℝ))*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)) *
    Real.cos (((k+1:ℕ):ℝ)*φ)

/-- The exact cubic summands have the displayed genuine radial derivative. -/
theorem boundaryPoleCubicMode_hasDerivAt (c φ : ℝ) (k : ℕ) (h : ℝ) :
    HasDerivAt (fun h : ℝ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) * Real.cos (((k+1:ℕ):ℝ)*φ))
      (boundaryPoleCubicRadialModeDerivative c h φ k) h := by
  let n : ℝ := ((k+1:ℕ):ℝ)
  have he := ((hasDerivAt_id h).const_mul (-n)).exp
  have hi : HasDerivAt (fun h : ℝ => Real.artanh c+h) 1 h := by
    simpa using (hasDerivAt_id h).const_add (Real.artanh c)
  have hC := (boundaryPoleCubicCoefficient_hasDerivAt c (k+1) (Real.artanh c+h)).comp h hi
  have hp := (he.mul hC).mul_const (Real.cos (n*φ))
  convert hp using 1 <;>
    simp only [boundaryPoleCubicRadialModeDerivative,n,Function.comp_def,Pi.mul_apply,id_eq,mul_one] <;> ring

/-- Derivative summands are controlled by one n^-2 majorant, uniformly
in c, height and angle on the closed physical half-plane. -/
theorem boundaryPoleCubicRadialModeDerivative_uniform_bound {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) (k : ℕ) :
    |boundaryPoleCubicRadialModeDerivative c h φ k| ≤ 16/(((k+1:ℕ):ℝ)^2) := by
  let n : ℝ := ((k+1:ℕ):ℝ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hn0 : 0 < n := by linarith
  have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn0.le) hh)
  have hC := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
  have hD := boundaryPoleCubicCoefficient_deriv_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
  change |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/n^3 at hC
  change |((2*c*n-criticality c)*(1-radialW (Real.artanh c+h)^2))/(n^2*greenModeNu c (k+1))| ≤ 4/n^3 at hD
  have hsum : |((2*c*n-criticality c)*(1-radialW (Real.artanh c+h)^2))/(n^2*greenModeNu c (k+1)) -
      n*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 16/n^2 := by
    have htri := abs_sub (((2*c*n-criticality c)*(1-radialW (Real.artanh c+h)^2))/(n^2*greenModeNu c (k+1)))
      (n*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h))
    rw [abs_mul,abs_of_pos hn0] at htri
    have hm := mul_le_mul_of_nonneg_left hC hn0.le
    have h1 : 4/n^3+n*(12/n^3) ≤ 16/n^2 := by
      field_simp
      nlinarith
    exact htri.trans ((add_le_add hD hm).trans h1)
  change |Real.exp (-n*h)*(((2*c*n-criticality c)*(1-radialW (Real.artanh c+h)^2))/(n^2*greenModeNu c (k+1)) -
    n*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h))*Real.cos (n*φ)| ≤ 16/n^2
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h1 := mul_le_of_le_one_left (abs_nonneg (((2*c*n-criticality c)*(1-radialW (Real.artanh c+h)^2))/(n^2*greenModeNu c (k+1)) -
    n*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h))) he
  have h2 := mul_le_of_le_one_right (mul_nonneg (Real.exp_pos (-n*h)).le (abs_nonneg
    (((2*c*n-criticality c)*(1-radialW (Real.artanh c+h)^2))/(n^2*greenModeNu c (k+1)) -
      n*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)))) (Real.abs_cos_le_one (n*φ))
  exact (h2.trans h1).trans hsum
/-- The displayed radial derivative series is absolutely summable on the
whole closed physical half-plane, uniformly controlled in all parameters. -/
theorem boundaryPoleCubicRadialModeDerivative_summable {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) :
    Summable (fun k : ℕ => boundaryPoleCubicRadialModeDerivative c h φ k) := by
  have hu : Summable (fun k : ℕ => 16/(((k+1:ℕ):ℝ)^2)) := by
    have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 16
  apply hu.of_norm_bounded
  intro k
  simpa only [Real.norm_eq_abs] using boundaryPoleCubicRadialModeDerivative_uniform_bound hc hc1 hh φ k

/-- The genuine two-variable cubic series has the termwise radial derivative
at the physical boundary, including every angle and frequency one. -/
theorem boundaryPoleCubicSeries_hasDerivWithinAt_boundary {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (φ : ℝ) :
    HasDerivWithinAt (fun h => boundaryPoleCubicSeries c h φ)
      (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 φ k) (Ici 0) 0 := by
  let f : ℕ → ℝ → ℝ := fun k h => Real.exp (-(((k+1:ℕ):ℝ))*h) *
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h) * Real.cos (((k+1:ℕ):ℝ)*φ)
  let f' : ℕ → ℝ → ℝ := fun k h => boundaryPoleCubicRadialModeDerivative c h φ k
  let u : ℕ → ℝ := fun k => 16/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 16
  have hder (k : ℕ) (h : ℝ) (_ : h ∈ Icc (0:ℝ) 1) : HasDerivAt (f k) (f' k h) h :=
    boundaryPoleCubicMode_hasDerivAt c φ k h
  have hbound (k : ℕ) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) : ‖f' k h‖ ≤ u k := by
    simpa only [f',u,Real.norm_eq_abs] using boundaryPoleCubicRadialModeDerivative_uniform_bound hc hc1 hh.1 φ k
  have hcont (k : ℕ) : ContinuousWithinAt (f' k) (Icc (0:ℝ) 1) 0 := by
    have hw : Continuous (fun h : ℝ => radialW (Real.artanh c+h)) :=
      radialW_contDiff.continuous.comp (by fun_prop)
    have hcoef : Continuous (fun h : ℝ => boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)) := by
      unfold boundaryPoleCubicCoefficient
      fun_prop
    have he : Continuous (fun h : ℝ => Real.exp (-(((k+1:ℕ):ℝ))*h)) := by fun_prop
    have hnum : Continuous (fun h : ℝ => (((2*c*(((k+1:ℕ):ℝ))-criticality c)*
        (1-radialW (Real.artanh c+h)^2))/((((k+1:ℕ):ℝ)^2)*greenModeNu c (k+1)) -
        (((k+1:ℕ):ℝ))*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h))) := by
      exact ((continuous_const.mul (continuous_const.sub (hw.pow 2))).div_const _).sub (continuous_const.mul hcoef)
    exact ((he.mul hnum).mul continuous_const).continuousAt.continuousWithinAt
  have hs : Summable (fun k => f k 0) := (boundaryPole_twoVariable_series_summable hc hc1 le_rfl φ).2
  have hh := hasDerivWithinAt_tsum_Ici_of_bounds (show (0:ℝ) < 1 by norm_num) hu hder hbound hcont hs
  simpa only [f,f',boundaryPoleCubicSeries] using hh
/-- Inside the physical half-plane the actual cubic series is radially
differentiable with the same termwise derivative series. -/
theorem boundaryPoleCubicSeries_hasDerivAt_interior {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 < h) (φ : ℝ) :
    HasDerivAt (fun x => boundaryPoleCubicSeries c x φ)
      (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c h φ k) h := by
  let u : ℕ → ℝ := fun k => 16/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 16
  have hsum := (boundaryPole_twoVariable_series_summable hc hc1 hh.le φ).2
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi (0:ℝ)).isPreconnected
    (g := fun k x => Real.exp (-(((k+1:ℕ):ℝ))*x) *
      boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+x) * Real.cos (((k+1:ℕ):ℝ)*φ))
    (g' := fun k x => boundaryPoleCubicRadialModeDerivative c x φ k)
    (fun k x _ => boundaryPoleCubicMode_hasDerivAt c φ k x)
    (fun k x hx => by simpa only [u,Real.norm_eq_abs] using
      boundaryPoleCubicRadialModeDerivative_uniform_bound hc hc1 hx.le φ k)
    hh hsum hh
  simpa only [boundaryPoleCubicSeries] using hd

end SteklovLean.Realization.Finite


