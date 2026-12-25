module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareNormal
public import SteklovLean.Realization.Finite.BoundaryPoleCubicAngularRate
public import SteklovLean.Realization.Finite.BoundaryPoleCubicRadialDerivative

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The convex exponential defect is controlled by the first damping
increment, uniformly for the entire positive half-line. -/
theorem exp_neg_linear_defect_bound {x : ℝ} (_hx : 0 ≤ x) :
    0 ≤ Real.exp (-x)-1+x ∧
      Real.exp (-x)-1+x ≤ x*(1-Real.exp (-x)) := by
  have he := Real.add_one_le_exp (-x)
  have he' := Real.add_one_le_exp x
  have hm := mul_le_mul_of_nonneg_left he' (Real.exp_pos (-x)).le
  have hex : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [mul_comm (Real.exp (-x)) (Real.exp x), hex] at hm
  constructor <;> nlinarith

/-- The sum of all radial exponential Taylor defects is dominated by
height times the exact square-series damping increment. -/
theorem boundaryExponentialCubicDefect_le_square_increment {h : ℝ} (hh : 0 ≤ h) :
    (∑' k : ℕ, (Real.exp (-(((k+1:ℕ):ℝ))*h)-1+(((k+1:ℕ):ℝ))*h)/
      (((k+1:ℕ):ℝ)^3)) ≤ h*(boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries h 0) := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ := fun k => (Real.exp (-(n k)*h)-1+(n k)*h)/(n k)^3
  let g : ℕ → ℝ := fun k => (1-Real.exp (-(n k)*h))/(n k)^2
  have hn (k : ℕ) : 0 < n k := by dsimp [n]; positivity
  have hs0 := (boundaryPole_twoVariable_series_summable (c := (1/2:ℝ)) (by norm_num) (by norm_num) le_rfl 0).1
  have hsh := (boundaryPole_twoVariable_series_summable (c := (1/2:ℝ)) (by norm_num) (by norm_num) hh 0).1
  have hg : Summable g := by
    convert hs0.sub hsh using 1
    funext k
    dsimp [g,n]
    simp only [mul_zero,neg_zero,Real.exp_zero,Real.cos_zero,one_mul]
    ring
  have hpoint (k : ℕ) : 0 ≤ f k ∧ f k ≤ h*g k := by
    have hd := exp_neg_linear_defect_bound (mul_nonneg (hn k).le hh)
    rw [← neg_mul] at hd
    have hp : 0 < (n k)^3 := by positivity
    constructor
    · exact div_nonneg hd.1 hp.le
    · dsimp [f,g]
      apply (div_le_iff₀ hp).2
      have heq : h * ((1-Real.exp (-n k*h))/(n k)^2) * (n k)^3 =
          (n k*h)*(1-Real.exp (-n k*h)) := by field_simp
      rw [heq]
      exact hd.2
  have hf : Summable f := (hg.mul_left h).of_nonneg_of_le (fun k => (hpoint k).1) (fun k => (hpoint k).2)
  have hb := Summable.tsum_le_tsum (fun k => (hpoint k).2) hf (hg.mul_left h)
  have hgexact : (∑' k, g k) = boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries h 0 := by
    change (∑' k, g k) = (∑' k, Real.exp (-(((k+1:ℕ):ℝ))*0)*Real.cos (((k+1:ℕ):ℝ)*0)/(((k+1:ℕ):ℝ)^2)) -
      (∑' k, Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*0)/(((k+1:ℕ):ℝ)^2))
    rw [← hs0.tsum_sub hsh]
    congr 1
    funext k
    dsimp [g,n]
    simp only [mul_zero,neg_zero,Real.exp_zero,Real.cos_zero,one_mul]
    ring
  rw [tsum_mul_left,hgexact] at hb
  exact hb

/-- The complete exponential Taylor-defect series is uniformly
quadratic-logarithmic at the boundary, with no frequency cutoff. -/
theorem boundaryExponentialCubicDefect_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      (∑' k : ℕ, (Real.exp (-(((k+1:ℕ):ℝ))*h)-1+(((k+1:ℕ):ℝ))*h)/
        (((k+1:ℕ):ℝ)^3)) ≤ C*(1+|Real.log h|)*h^2 := by
  obtain ⟨K,hK,hbound⟩ := boundaryDampedSquareSeries_normal_cubic_remainder
  refine ⟨K+2,by positivity,?_⟩
  intro h hh hh1
  have hb := hbound h hh
  have hl := neg_le_abs (Real.log h)
  have h2 : h^2 ≤ h := by nlinarith
  have h3 : h^3 ≤ h := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
  have herr := (abs_le.mp hb).1
  have hmul := mul_le_mul_of_nonneg_left hl hh
  have hk3 := mul_le_mul_of_nonneg_left h3 hK.le
  have hinc : boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries h 0 ≤
      h*(|Real.log h|+1+1/4+K) := by nlinarith
  have hU := boundaryExponentialCubicDefect_le_square_increment hh
  have hU' := mul_le_mul_of_nonneg_left hinc hh
  have hp : 0 ≤ K*|Real.log h| := mul_nonneg hK.le (abs_nonneg _)
  have hp' : 0 ≤ |Real.log h| := abs_nonneg _
  nlinarith [mul_nonneg (sq_nonneg h) hp, mul_nonneg (sq_nonneg h) hp']


/-- The physical radial profile has a global quadratic first-order remainder. -/
theorem radialW_uniform_first_taylor (s h : ℝ) :
    |radialW (s+h)-radialW s-(1-radialW s^2)*h| ≤ 2*|h|^2 := by
  let f : ℝ → ℝ := fun z => radialW (s+z*h)-radialW s-(1-radialW s^2)*(z*h)
  let f' : ℝ → ℝ := fun z => (radialW s^2-radialW (s+z*h)^2)*h
  have hd : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' z) (Icc (0:ℝ) 1) z := by
    intro z _
    have hi : HasDerivAt (fun z : ℝ => s+z*h) h z := by
      simpa using ((hasDerivAt_id z).mul_const h).const_add s
    have hw := (radialW_derivative (s+z*h)).comp z hi
    have he := ((hasDerivAt_id z).mul_const h).const_mul (1-radialW s^2)
    dsimp [f,f']
    convert (hw.sub_const (radialW s)).sub he |>.hasDerivWithinAt using 1 <;> (try funext x) <;> (try simp only [Function.comp_apply, Pi.sub_apply, id_eq]) <;> ring
  have hb : ∀ z ∈ Ico (0:ℝ) 1, ‖f' z‖ ≤ 2*|h|^2 := by
    intro z hz
    have hz0 : 0 ≤ z := hz.1
    have hz1 : z ≤ 1 := hz.2.le
    have hdist : |s+z*h-s| ≤ |h| := by
      rw [show s+z*h-s = z*h by ring,abs_mul,abs_of_nonneg hz0]
      exact mul_le_of_le_one_left (abs_nonneg h) hz1
    have hw := radialW_sub_abs_le (s+z*h) s
    have hw1 := radialW_abs_le_one (s+z*h)
    have hw2 := radialW_abs_le_one s
    have hsq : |radialW s^2-radialW (s+z*h)^2| ≤ 2*|h| := by
      have he : radialW s^2-radialW (s+z*h)^2 =
          (radialW s-radialW (s+z*h))*(radialW s+radialW (s+z*h)) := by ring
      rw [he,abs_mul]
      have hdif : |radialW s-radialW (s+z*h)| ≤ |h| := by
        rw [abs_sub_comm]
        exact hw.trans hdist
      have hsum : |radialW s+radialW (s+z*h)| ≤ 2 := by
        have ht := abs_add_le (radialW s) (radialW (s+z*h))
        linarith
      nlinarith [mul_le_mul hdif hsum (abs_nonneg _) (by positivity : (0:ℝ) ≤ |h|)]
    dsimp [f']
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hsq (abs_nonneg h), sq_abs h]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa [f,Real.norm_eq_abs] using hh

/-- Uniform cubic decay of the coefficient multiplying the radial profile. -/
theorem boundaryPoleCubicCoefficient_radial_factor_bound {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) :
    |(2*c*(n:ℝ)-criticality c)/((n:ℝ)^2*greenModeNu c n)| ≤ 4/(n:ℝ)^3 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc0 : 0 < c := by linarith
  have hcrit : |criticality c| ≤ 1 := by
    unfold criticality
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hcoeff : |2*c*(n:ℝ)-criticality c| ≤ 4*(n:ℝ) := by
    have hh := abs_sub (2*c*(n:ℝ)) (criticality c)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*c*(n:ℝ))] at hh
    have hp : 0 ≤ (1-c)*(n:ℝ) := mul_nonneg (by linarith) hn0.le
    nlinarith
  have hnu : (n:ℝ)^2 ≤ greenModeNu c n :=
    greenModeNu_lower_bound hc0.le hn (by unfold criticality; nlinarith)
  have hden : 0 < (n:ℝ)^2*greenModeNu c n := by
    exact mul_pos (sq_pos_of_pos hn0) (greenModeNu_pos hc0 hn)
  rw [abs_div,abs_of_pos hden]
  calc
    _ ≤ (4*(n:ℝ))/((n:ℝ)^2*greenModeNu c n) := div_le_div_of_nonneg_right hcoeff hden.le
    _ ≤ (4*(n:ℝ))/((n:ℝ)^2*(n:ℝ)^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnu (sq_nonneg _)
    _ = 4/(n:ℝ)^3 := by field_simp

/-- The exact cubic Fourier coefficient has a uniform quadratic radial
Taylor remainder with the full inverse-cubic frequency decay. -/
theorem boundaryPoleCubicCoefficient_uniform_taylor {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) (s h : ℝ) :
    |boundaryPoleCubicCoefficient c n (s+h)-boundaryPoleCubicCoefficient c n s-
      (((2*c*(n:ℝ)-criticality c)*(1-radialW s^2))/((n:ℝ)^2*greenModeNu c n))*h| ≤
      (8/(n:ℝ)^3)*|h|^2 := by
  have hf := boundaryPoleCubicCoefficient_radial_factor_bound hc hc1 hn
  have hw := radialW_uniform_first_taylor s h
  have he : boundaryPoleCubicCoefficient c n (s+h)-boundaryPoleCubicCoefficient c n s-
      (((2*c*(n:ℝ)-criticality c)*(1-radialW s^2))/((n:ℝ)^2*greenModeNu c n))*h =
      ((2*c*(n:ℝ)-criticality c)/((n:ℝ)^2*greenModeNu c n))*
      (radialW (s+h)-radialW s-(1-radialW s^2)*h) := by
    unfold boundaryPoleCubicCoefficient
    ring
  rw [he,abs_mul]
  have hh := mul_le_mul hf hw (abs_nonneg _) (by positivity : (0:ℝ) ≤ 4/(n:ℝ)^3)
  calc
    _ ≤ (4/(n:ℝ)^3)*(2*|h|^2) := hh
    _ = (8/(n:ℝ)^3)*|h|^2 := by ring

/-- Taylor control of each genuine radial cubic mode, separating the
universal exponential defect from a summable quadratic term. -/
theorem boundaryPoleCubicMode_radial_taylor_bound {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) (k : ℕ) :
    |Real.exp (-(((k+1:ℕ):ℝ))*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*
       Real.cos (((k+1:ℕ):ℝ)*φ) -
     boundaryPoleCubicCoefficient c (k+1) (Real.artanh c)*Real.cos (((k+1:ℕ):ℝ)*φ) -
     h*boundaryPoleCubicRadialModeDerivative c 0 φ k| ≤
     12*((Real.exp (-(((k+1:ℕ):ℝ))*h)-1+(((k+1:ℕ):ℝ))*h)/(((k+1:ℕ):ℝ)^3)) +
     12*h^2/(((k+1:ℕ):ℝ)^2) := by
  let n : ℝ := ((k+1:ℕ):ℝ)
  let s : ℝ := Real.artanh c
  let e : ℝ := Real.exp (-n*h)
  let a : ℝ := ((2*c*n-criticality c)*(1-radialW s^2))/(n^2*greenModeNu c (k+1))
  let q : ℝ := boundaryPoleCubicCoefficient c (k+1) s
  let r : ℝ := boundaryPoleCubicCoefficient c (k+1) (s+h)-q-a*h
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hn0 : 0 < n := by linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn0.le) hh)
  have hegap : 1-e ≤ n*h := by
    have hd := Real.add_one_le_exp (-n*h)
    dsimp [e]
    linarith
  have hdef : 0 ≤ e-1+n*h := by
    have hd := (exp_neg_linear_defect_bound (mul_nonneg hn0.le hh)).1
    simpa only [e,neg_mul] using hd
  have hq := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) s
  change |q| ≤ 12/n^3 at hq
  have ha := boundaryPoleCubicCoefficient_deriv_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) s
  change |a| ≤ 4/n^3 at ha
  have hr := boundaryPoleCubicCoefficient_uniform_taylor hc hc1 (show 1 ≤ k+1 by omega) s h
  change |r| ≤ (8/n^3)*|h|^2 at hr
  rw [abs_of_nonneg hh] at hr
  have hparts : |q*(e-1+n*h)+e*r+h*a*(e-1)| ≤
      (12/n^3)*(e-1+n*h)+(8/n^3)*h^2+h*(4/n^3)*(n*h) := by
    have h1 := abs_add_le (q*(e-1+n*h)+e*r) (h*a*(e-1))
    have h2 := abs_add_le (q*(e-1+n*h)) (e*r)
    rw [abs_mul,abs_of_nonneg hdef] at h2
    rw [abs_mul,abs_of_nonneg he0] at h2
    rw [abs_mul,abs_mul,abs_of_nonneg hh,abs_of_nonpos (sub_nonpos.mpr he1)] at h1
    have hq' := mul_le_mul_of_nonneg_right hq hdef
    have hr' : e*|r| ≤ (8/n^3)*h^2 := by
      exact (mul_le_of_le_one_left (abs_nonneg r) he1).trans hr
    have ha' : h * |a| * (1-e) ≤ h*(4/n^3)*(n*h) := by
      gcongr
    linarith
  have hmode : Real.exp (-(((k+1:ℕ):ℝ))*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*
       Real.cos (((k+1:ℕ):ℝ)*φ) -
     boundaryPoleCubicCoefficient c (k+1) (Real.artanh c)*Real.cos (((k+1:ℕ):ℝ)*φ) -
     h*boundaryPoleCubicRadialModeDerivative c 0 φ k =
     (q*(e-1+n*h)+e*r+h*a*(e-1))*Real.cos (n*φ) := by
    dsimp [q,e,r,a,n,s,boundaryPoleCubicRadialModeDerivative]
    simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,add_zero]
    ring
  rw [hmode,abs_mul]
  have hcoss := Real.abs_cos_le_one (n*φ)
  have hninv : 8/n^3+4*n/n^3 ≤ 12/n^2 := by
    field_simp
    nlinarith
  have hquad : (8/n^3)*h^2+h*(4/n^3)*(n*h) ≤ 12*h^2/n^2 := by
    convert mul_le_mul_of_nonneg_right hninv (sq_nonneg h) using 1 <;> ring
  change _ ≤ 12*((e-1+n*h)/n^3)+12*h^2/n^2
  calc
    _ ≤ |q*(e-1+n*h)+e*r+h*a*(e-1)| := mul_le_of_le_one_right (abs_nonneg _) hcoss
    _ ≤ (12/n^3)*(e-1+n*h)+(8/n^3)*h^2+h*(4/n^3)*(n*h) := hparts
    _ ≤ (12/n^3)*(e-1+n*h)+12*h^2/n^2 := by linarith [hquad]
    _ = 12*((e-1+n*h)/n^3)+12*h^2/n^2 := by ring

/-- The actual complete cubic remainder has a uniform radial
quadratic-logarithmic Taylor estimate, including frequency one and the edge. -/
theorem boundaryPoleCubicSeries_radial_uniform_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ c h φ : ℝ, (1/2:ℝ) ≤ c → c < 1 → 0 ≤ h → h ≤ 1 →
      |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 φ-
        h*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 φ k)| ≤
        C*(1+|Real.log h|)*h^2 := by
  obtain ⟨K,hK,hU⟩ := boundaryExponentialCubicDefect_quadratic_log
  let z : ℝ := ∑' k : ℕ, 1/(((k+1:ℕ):ℝ)^2)
  have hzsum : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) := by
    have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr hs
  have hz : 0 ≤ z := by apply tsum_nonneg; intro k; positivity
  refine ⟨12*K+12*z+1,by positivity,?_⟩
  intro c h φ hc hc1 hh hh1
  let u : ℕ → ℝ := fun k => (Real.exp (-(((k+1:ℕ):ℝ))*h)-1+(((k+1:ℕ):ℝ))*h)/(((k+1:ℕ):ℝ)^3)
  let f : ℕ → ℝ := fun k => Real.exp (-(((k+1:ℕ):ℝ))*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.cos (((k+1:ℕ):ℝ)*φ)
  let g : ℕ → ℝ := fun k => boundaryPoleCubicCoefficient c (k+1) (Real.artanh c)*Real.cos (((k+1:ℕ):ℝ)*φ)
  let d : ℕ → ℝ := fun k => boundaryPoleCubicRadialModeDerivative c 0 φ k
  have hu : Summable u := by
    apply (hzsum.mul_left h).of_nonneg_of_le
    · intro k
      have hn : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
      have he := (exp_neg_linear_defect_bound (mul_nonneg hn.le hh)).1
      dsimp [u]
      rw [← neg_mul] at he
      exact div_nonneg he (by positivity)
    · intro k
      let n : ℝ := ((k+1:ℕ):ℝ)
      have hn : 0 < n := by dsimp [n]; positivity
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
      change (Real.exp (-n*h)-1+n*h)/n^3 ≤ h*(1/n^2)
      apply (div_le_iff₀ (by positivity : 0 < n^3)).2
      have hid : h*(1/n^2)*n^3 = n*h := by field_simp
      rw [hid]
      linarith
  have hf : Summable f := (boundaryPole_twoVariable_series_summable hc hc1 hh φ).2
  have hg : Summable g := by
    have hh0 := (boundaryPole_twoVariable_series_summable hc hc1 (show 0 ≤ (0:ℝ) by norm_num) φ).2
    simpa [g] using hh0
  have hd : Summable d := boundaryPoleCubicRadialModeDerivative_summable hc hc1 (by norm_num) φ
  have hmajor : Summable (fun k => 12*u k+12*h^2*(1/(((k+1:ℕ):ℝ)^2))) :=
    (hu.mul_left 12).add (hzsum.mul_left (12*h^2))
  have hsum := tsum_of_norm_bounded (f := fun k => f k-g k-h*d k) hmajor.hasSum (fun k => by
    have hb := boundaryPoleCubicMode_radial_taylor_bound hc hc1 hh φ k
    convert hb using 1 <;> simp only [f,g,d,u,Real.norm_eq_abs] <;> ring)
  rw [(hf.sub hg).tsum_sub (hd.mul_left h), hf.tsum_sub hg, tsum_mul_left,
    (hu.mul_left 12).tsum_add (hzsum.mul_left (12*h^2))] at hsum
  simp only [tsum_mul_left] at hsum
  have hgeq : (∑' k, g k) = boundaryPoleCubicSeries c 0 φ := by
    simp [g,boundaryPoleCubicSeries]
  rw [Real.norm_eq_abs,hgeq] at hsum
  change |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 φ-
    h*(∑' k, d k)| ≤ 12*(∑' k, u k)+12*h^2*z at hsum
  have huest := hU h hh hh1
  change (∑' k, u k) ≤ K*(1+|Real.log h|)*h^2 at huest
  have hhlog : 0 ≤ |Real.log h| := abs_nonneg _
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) hz)
    (mul_nonneg hhlog (sq_nonneg h))
  nlinarith

/-- Both radial and angular increments of the actual cubic remainder are
controlled up to the genuine first radial jet at the pole. -/
theorem boundaryPoleCubicSeries_twoVariable_uniform_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ c h φ : ℝ, (1/2:ℝ) ≤ c → c < 1 → 0 ≤ h → h ≤ 1 → |φ| ≤ 1 →
      |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 0-
        h*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k)| ≤
        C*((1+|Real.log h|)*h^2+(1+|Real.log φ|)*φ^2) := by
  obtain ⟨K,hK,hR⟩ := boundaryPoleCubicSeries_radial_uniform_quadratic_log
  let A : ℝ := 1000*(1+|Real.log 2|)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨K+A,by positivity,?_⟩
  intro c h φ hc hc1 hh hh1 hφ
  have hr := hR c h 0 hc hc1 hh hh1
  have ha : |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h 0| ≤
      A*(1+|Real.log φ|)*φ^2 := by
    by_cases hz : φ = 0
    · simp [hz]
    · have hp : 0 < |φ| := abs_pos.mpr hz
      have hb := boundaryPoleCubicSeries_angular_uniform_quadratic_log hc hc1 hh hp hφ
      have hlog : Real.log (2/|φ|) ≤ |Real.log 2|+|Real.log φ| := by
        rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) hp.ne',Real.log_abs]
        exact (abs_sub (Real.log 2) (Real.log φ)).trans' (le_abs_self _)
      have hlog0 := abs_nonneg (Real.log φ)
      have hlog2 := abs_nonneg (Real.log 2)
      have hs : 24*(φ^2/4 + 2*((3*φ^2/2)*(1+Real.log (2/|φ|)) + 6*φ^2)) ≤
          A*(1+|Real.log φ|)*φ^2 := by
        dsimp [A]
        nlinarith [mul_nonneg (sq_nonneg φ) (sub_nonneg.mpr hlog),
          mul_nonneg (sq_nonneg φ) hlog0,mul_nonneg (sq_nonneg φ) hlog2,
          mul_nonneg (sq_nonneg φ) (mul_nonneg hlog0 hlog2)]
      exact hb.trans hs
  have ht := abs_add_le (boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h 0)
    (boundaryPoleCubicSeries c h 0-boundaryPoleCubicSeries c 0 0-
      h*(∑' k, boundaryPoleCubicRadialModeDerivative c 0 0 k))
  have he : boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 0-
      h*(∑' k, boundaryPoleCubicRadialModeDerivative c 0 0 k) =
      (boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h 0)+
      (boundaryPoleCubicSeries c h 0-boundaryPoleCubicSeries c 0 0-
        h*(∑' k, boundaryPoleCubicRadialModeDerivative c 0 0 k)) := by ring
  rw [he]
  have hp : 0 ≤ (1+|Real.log h|)*h^2 := by positivity
  have hq : 0 ≤ (1+|Real.log φ|)*φ^2 := by positivity
  nlinarith [mul_nonneg hK.le hq, mul_nonneg hA.le hp]
end SteklovLean.Realization.Finite


