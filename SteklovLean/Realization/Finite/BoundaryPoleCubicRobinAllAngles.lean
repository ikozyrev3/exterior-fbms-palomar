module

public import SteklovLean.Realization.Finite.BoundaryPoleCubicJetIdentity
public import SteklovLean.Realization.Finite.BoundaryPoleCubicRadialRate

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The exact Robin identity for the genuine cubic mode holds at every
boundary angle, not only at its diagonal. -/
theorem boundaryPoleCubicRadialModeDerivative_boundary_identity {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (φ : ℝ) (k : ℕ) :
    boundaryPoleCubicRadialModeDerivative c 0 φ k =
      (c*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c)+
        1/(((k+1:ℕ):ℝ)^2))*Real.cos (((k+1:ℕ):ℝ)*φ) := by
  have hh := boundaryPoleCubicRadialModeDerivative_diagonal_identity hc hc1 k
  have he : boundaryPoleCubicRadialModeDerivative c 0 φ k =
      boundaryPoleCubicRadialModeDerivative c 0 0 k * Real.cos (((k+1:ℕ):ℝ)*φ) := by
    simp [boundaryPoleCubicRadialModeDerivative]
  rw [he,hh]

/-- The full true cubic radial jet on the entire boundary is exactly the
Robin multiple of its boundary trace plus the universal square series. -/
theorem boundaryPoleCubicSeries_radial_boundary_identity {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (φ : ℝ) :
    (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 φ k) =
      c*boundaryPoleCubicSeries c 0 φ + boundaryDampedSquareSeries 0 φ := by
  have hcub := (boundaryPole_twoVariable_series_summable hc hc1 (show (0:ℝ) ≤ 0 by norm_num) φ).2
  have hsq := (boundaryPole_twoVariable_series_summable hc hc1 (show (0:ℝ) ≤ 0 by norm_num) φ).1
  let f : ℕ → ℝ := fun k => boundaryPoleCubicCoefficient c (k+1) (Real.artanh c)*Real.cos (((k+1:ℕ):ℝ)*φ)
  let g : ℕ → ℝ := fun k => Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^2)
  have hf : Summable f := by simpa [f] using hcub
  have hg : Summable g := by simpa [g] using hsq
  have he : (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 φ k) =
      ∑' k : ℕ, (c*f k+g k) := by
    apply tsum_congr
    intro k
    rw [boundaryPoleCubicRadialModeDerivative_boundary_identity hc hc1]
    dsimp [f,g]
    ring
  rw [he,(hf.mul_left c).tsum_add hg,tsum_mul_left]
  simp [boundaryPoleCubicSeries,boundaryDampedSquareSeries,f,g]

/-- The complete cubic remainder is globally Lipschitz in the angle,
uniformly in the physical height and critical parameter. -/
theorem boundaryPoleCubicSeries_angular_uniform_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ c h φ ψ : ℝ, (1/2:ℝ) ≤ c → c < 1 → 0 ≤ h →
      |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h ψ| ≤ C*|φ-ψ| := by
  let u : ℕ → ℝ := fun k => 12/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 12
  let C := (∑' k, u k)+1
  have hC : 0 < C := by
    have h : 0 ≤ ∑' k, u k := tsum_nonneg (fun k => by dsimp [u]; positivity)
    dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro c h φ ψ hc hc1 hh
  let f : ℝ → ℕ → ℝ := fun t k => Real.exp (-(((k+1:ℕ):ℝ))*h)*
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.cos (((k+1:ℕ):ℝ)*t)
  have hf (t : ℝ) : Summable (f t) := (boundaryPole_twoVariable_series_summable hc hc1 hh t).2
  have hpoint (k : ℕ) : ‖f φ k-f ψ k‖ ≤ u k*|φ-ψ| := by
    let n : ℝ := ((k+1:ℕ):ℝ)
    have hn : 0 < n := by dsimp [n]; positivity
    have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
    have hcoef := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
    change |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/n^3 at hcoef
    have hcos := Real.abs_cos_sub_cos_le (n*φ) (n*ψ)
    have hdiff : |n*φ-n*ψ| = n*|φ-ψ| := by rw [show n*φ-n*ψ = n*(φ-ψ) by ring,abs_mul,abs_of_pos hn]
    rw [hdiff] at hcos
    have hfexpr : f φ k-f ψ k = Real.exp (-n*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*
        (Real.cos (n*φ)-Real.cos (n*ψ)) := by dsimp [f,n]; ring
    rw [hfexpr,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hecoef : Real.exp (-n*h)*|boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/n^3 :=
      (mul_le_of_le_one_left (abs_nonneg _) he).trans hcoef
    have hp := mul_le_mul hecoef hcos (abs_nonneg _) (by positivity : 0 ≤ 12/n^3)
    have heq : (12/n^3)*(n*|φ-ψ|) = (12/n^2)*|φ-ψ| := by field_simp
    change _ ≤ (12/n^2)*|φ-ψ|
    rw [← heq]
    exact hp
  have hsum := tsum_of_norm_bounded (hu.mul_right |φ-ψ|).hasSum hpoint
  rw [(hf φ).tsum_sub (hf ψ),tsum_mul_right,Real.norm_eq_abs] at hsum
  change |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h ψ| ≤ (∑' k, u k)*|φ-ψ| at hsum
  calc
    _ ≤ (∑' k, u k)*|φ-ψ| := hsum
    _ ≤ C*|φ-ψ| := by dsimp [C]; nlinarith [abs_nonneg (φ-ψ)]

/-- The square-series boundary trace is Lipschitz on the full fundamental
period, with the actual cosine cusp retained at the source. -/
theorem boundaryDampedSquareSeries_boundary_lipschitz {φ ψ : ℝ}
    (hφ : |φ| ≤ 2*Real.pi) (hψ : |ψ| ≤ 2*Real.pi) :
    |boundaryDampedSquareSeries 0 φ-boundaryDampedSquareSeries 0 ψ| ≤
      (3*Real.pi/2)*|φ-ψ| := by
  rw [boundaryDampedSquareSeries_boundary_value hφ,boundaryDampedSquareSeries_boundary_value hψ]
  have habs := abs_abs_sub_abs_le_abs_sub φ ψ
  have hsum : |φ+ψ| ≤ 4*Real.pi := by
    have h := abs_add_le φ ψ
    linarith
  have hsq : |φ^2-ψ^2| ≤ 4*Real.pi*|φ-ψ| := by
    rw [show φ^2-ψ^2 = (φ-ψ)*(φ+ψ) by ring,abs_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsum (abs_nonneg (φ-ψ))
  have he : boundaryDampedSquareSeries 0 0 - (Real.pi*|φ|/2-φ^2/4) -
      (boundaryDampedSquareSeries 0 0 - (Real.pi*|ψ|/2-ψ^2/4)) =
      -(Real.pi/2)*(|φ|-|ψ|)+(φ^2-ψ^2)/4 := by ring
  rw [he]
  have htri := abs_add_le (-(Real.pi/2)*(|φ|-|ψ|)) ((φ^2-ψ^2)/4)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ Real.pi/2),abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4)] at htri
  have hm := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ Real.pi/2)
  nlinarith

/-- The genuine radial jet of the complete cubic series is locally
Lipschitz in the boundary angle, with a constant independent of c. -/
theorem boundaryPoleCubicSeries_radial_boundary_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ c φ ψ : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      |φ| ≤ 2*Real.pi → |ψ| ≤ 2*Real.pi →
      |(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 φ k)-
        (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k)| ≤ C*|φ-ψ| := by
  obtain ⟨K,hK,hbound⟩ := boundaryPoleCubicSeries_angular_uniform_lipschitz
  refine ⟨K+3*Real.pi/2,by positivity,?_⟩
  intro c φ ψ hc hc1 hφ hψ
  rw [boundaryPoleCubicSeries_radial_boundary_identity hc hc1 φ,
    boundaryPoleCubicSeries_radial_boundary_identity hc hc1 ψ]
  have he : c*boundaryPoleCubicSeries c 0 φ + boundaryDampedSquareSeries 0 φ -
      (c*boundaryPoleCubicSeries c 0 ψ + boundaryDampedSquareSeries 0 ψ) =
      c*(boundaryPoleCubicSeries c 0 φ-boundaryPoleCubicSeries c 0 ψ)+
        (boundaryDampedSquareSeries 0 φ-boundaryDampedSquareSeries 0 ψ) := by ring
  rw [he]
  have hc0 : 0 ≤ c := by linarith
  have hb := hbound c 0 φ ψ hc hc1 (by norm_num)
  have hs := boundaryDampedSquareSeries_boundary_lipschitz hφ hψ
  have htri := abs_add_le (c*(boundaryPoleCubicSeries c 0 φ-boundaryPoleCubicSeries c 0 ψ))
    (boundaryDampedSquareSeries 0 φ-boundaryDampedSquareSeries 0 ψ)
  rw [abs_mul,abs_of_nonneg hc0] at htri
  have hm := mul_le_mul_of_nonneg_left hb hc0
  have hk : c*(K*|φ-ψ|) ≤ K*|φ-ψ| := mul_le_of_le_one_left (by positivity) (by linarith)
  nlinarith

/-- A saturated frequency increment is bounded by exponential damping. -/
theorem min_two_le_three_exp_damping {x : ℝ} (hx : 0 ≤ x) :
    min x 2 ≤ 3*(1-Real.exp (-x)) := by
  have h := Real.add_one_le_exp x
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le
  have hex : Real.exp (-x)*Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [hex] at hm
  have hgap : x ≤ (1+x)*(1-Real.exp (-x)) := by nlinarith
  have hden : 0 < 1+x := by linarith
  by_cases hsmall : x ≤ 2
  · rw [min_eq_left hsmall]
    have ht : x*(1+x) ≤ 3*x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hsmall)]
    have hmul := mul_le_mul_of_nonneg_left hgap (by norm_num : (0:ℝ) ≤ 3)
    nlinarith
  · have hlarge : 2 ≤ x := le_of_not_ge hsmall
    rw [min_eq_right hlarge]
    have ht : 2*(1+x) ≤ 3*x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hgap (by norm_num : (0:ℝ) ≤ 3)
    nlinarith

/-- A cosine mode has a uniform first-order Taylor bound which saturates
at large frequencies. -/
theorem cosine_first_taylor_saturated (a t : ℝ) :
    |Real.cos (a+t)-Real.cos a+t*Real.sin a| ≤ |t| * min |t| 2 := by
  let f : ℝ → ℝ := fun s => Real.cos (a+s*t)-Real.cos a+s*t*Real.sin a
  let f' : ℝ → ℝ := fun s => t*(Real.sin a-Real.sin (a+s*t))
  have hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0:ℝ) 1) s := by
    intro s _
    have hi : HasDerivAt (fun s : ℝ => a+s*t) t s := by
      simpa using ((hasDerivAt_id s).mul_const t).const_add a
    have h := ((hi.cos.sub_const (Real.cos a)).add (((hasDerivAt_id s).mul_const t).mul_const (Real.sin a)))
    dsimp [f,f']
    convert h.hasDerivWithinAt using 1 <;> (try funext x) <;> (try simp only [Pi.add_apply,id_eq]) <;> ring
  have hb : ∀ s ∈ Ico (0:ℝ) 1, ‖f' s‖ ≤ |t| * min |t| 2 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2.le
    have hlip := Real.abs_sin_sub_sin_le a (a+s*t)
    have hsmall : |Real.sin a-Real.sin (a+s*t)| ≤ |t| := by
      have ht : |a-(a+s*t)| ≤ |t| := by
        rw [show a-(a+s*t) = -(s*t) by ring,abs_neg,abs_mul,abs_of_nonneg hs0]
        exact mul_le_of_le_one_left (abs_nonneg _) hs1
      exact hlip.trans ht
    have hlarge : |Real.sin a-Real.sin (a+s*t)| ≤ 2 := by
      have hh := abs_sub (Real.sin a) (Real.sin (a+s*t))
      linarith [Real.abs_sin_le_one a,Real.abs_sin_le_one (a+s*t)]
    dsimp [f']
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_min hsmall hlarge) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa [f,Real.norm_eq_abs] using h

/-- The angular derivative is the absolutely convergent derivative series
on the whole closed physical half-plane. -/
theorem boundaryPoleCubicSeries_angular_hasDerivAt {c h : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h) (φ : ℝ) :
    HasDerivAt (boundaryPoleCubicSeries c h)
      (∑' k : ℕ, -Real.exp (-(((k+1:ℕ):ℝ))*h)*
        (((k+1:ℕ):ℝ))*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*
        Real.sin (((k+1:ℕ):ℝ)*φ)) φ := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ → ℝ := fun k t => Real.exp (-(n k)*h)*
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.cos ((n k)*t)
  let g : ℕ → ℝ → ℝ := fun k t => -Real.exp (-(n k)*h)*(n k)*
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.sin ((n k)*t)
  let u : ℕ → ℝ := fun k => 12/(n k)^2
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,n,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 12
  have hd (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : HasDerivAt (f k) (g k t) t := by
    have hi := ((hasDerivAt_id t).const_mul (n k)).cos
    convert hi.const_mul (Real.exp (-(n k)*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)) using 1 <;>
      simp only [f,g,id_eq] <;> ring
  have hb (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : ‖g k t‖ ≤ u k := by
    have hn : 0 < n k := by dsimp [n]; positivity
    have he : Real.exp (-(n k)*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
    have hC := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
    change |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/(n k)^3 at hC
    dsimp [g,u]
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos hn]
    have hsin := Real.abs_sin_le_one ((n k)*t)
    have hcoef : Real.exp (-(n k)*h)*n k*|boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤
        n k*(12/(n k)^3) := by
      have hh' := mul_le_mul_of_nonneg_left hC hn.le
      have hh'' := mul_le_of_le_one_left (mul_nonneg hn.le (abs_nonneg (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)))) he
      nlinarith
    calc
      _ ≤ Real.exp (-(n k)*h)*n k*|boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| :=
        mul_le_of_le_one_right (by positivity) hsin
      _ ≤ n k*(12/(n k)^3) := hcoef
      _ = 12/(n k)^2 := by field_simp
  have hf : Summable (fun k => f k φ) := (boundaryPole_twoVariable_series_summable hc hc1 hh φ).2
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hd hb
    (mem_univ φ) hf (mem_univ φ)
  change HasDerivAt (fun t => ∑' k, f k t) (∑' k, g k φ) φ
  exact h

/-- The complete damped square-series increment has its sharp
one-dimensional logarithmic modulus. -/
theorem boundaryDampedSquareSeries_radial_increment_log :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries h 0 ≤
        C*h*(1+|Real.log h|) := by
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
  have hklog := mul_nonneg (mul_nonneg hK.le hh) (abs_nonneg (Real.log h))
  nlinarith

/-- Uniform angular Taylor remainder for the actual cubic series about any
boundary angle, with no loss at the frequency-one mode. -/
theorem boundaryPoleCubicSeries_angular_taylor_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ c h φ ψ : ℝ, (1/2:ℝ) ≤ c → c < 1 → 0 ≤ h →
      |φ-ψ| ≤ 1 →
      |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h ψ-
        deriv (boundaryPoleCubicSeries c h) ψ*(φ-ψ)| ≤
        C*(1+|Real.log (φ-ψ)|)*(φ-ψ)^2 := by
  obtain ⟨K,hK,hinc⟩ := boundaryDampedSquareSeries_radial_increment_log
  refine ⟨36*K,by positivity,?_⟩
  intro c h φ ψ hc hc1 hh hsmall
  let δ := |φ-ψ|
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℝ → ℕ → ℝ := fun t k => Real.exp (-(n k)*h)*
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.cos ((n k)*t)
  let d : ℕ → ℝ := fun k => -Real.exp (-(n k)*h)*(n k)*
    boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*Real.sin ((n k)*ψ)
  let g : ℕ → ℝ := fun k => (1-Real.exp (-(n k)*δ))/(n k)^2
  have hn (k : ℕ) : 0 < n k := by dsimp [n]; positivity
  have hδ : 0 ≤ δ := abs_nonneg _
  have hf (t : ℝ) : Summable (f t) := (boundaryPole_twoVariable_series_summable hc hc1 hh t).2
  have hs0 := (boundaryPole_twoVariable_series_summable hc hc1 (show (0:ℝ) ≤ 0 by norm_num) 0).1
  have hsδ := (boundaryPole_twoVariable_series_summable hc hc1 hδ 0).1
  have hg : Summable g := by
    convert hs0.sub hsδ using 1
    funext k
    dsimp [g,n]
    simp only [mul_zero,Real.exp_zero,Real.cos_zero,one_mul]
    ring
  have hg0 (k : ℕ) : 0 ≤ g k := by
    have he : Real.exp (-(n k)*δ) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn k).le) hδ)
    exact div_nonneg (sub_nonneg.mpr he) (sq_nonneg _)
  have hder (k : ℕ) : |d k| ≤ 12/(n k)^2 := by
    have he : Real.exp (-(n k)*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn k).le) hh)
    have hcoef := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
    change |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/(n k)^3 at hcoef
    dsimp [d]
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos (hn k)]
    have hsin := Real.abs_sin_le_one ((n k)*ψ)
    have hp := mul_le_mul_of_nonneg_left hcoef (hn k).le
    have he' := mul_le_of_le_one_left (mul_nonneg (hn k).le (abs_nonneg (boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)))) he
    calc
      _ ≤ Real.exp (-(n k)*h)*(n k)*|boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| := mul_le_of_le_one_right (by positivity) hsin
      _ ≤ (n k)*(12/(n k)^3) := by nlinarith
      _ = 12/(n k)^2 := by field_simp
  have hd : Summable d := by
    have hs : Summable (fun k : ℕ => 12/(n k)^2) := by
      have ht : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
      simpa only [n,mul_one_div] using ((summable_nat_add_iff 1).mpr ht).mul_left 12
    exact hs.of_norm_bounded (fun k => by simpa only [Real.norm_eq_abs] using hder k)
  have hpoint (k : ℕ) : ‖f φ k-f ψ k-(φ-ψ)*d k‖ ≤ 36*δ*g k := by
    have he : Real.exp (-(n k)*h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn k).le) hh)
    have hcoef := boundaryPoleCubicCoefficient_uniform_bound hc hc1 (show 1 ≤ k+1 by omega) (Real.artanh c+h)
    change |boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/(n k)^3 at hcoef
    have ht := cosine_first_taylor_saturated ((n k)*ψ) ((n k)*(φ-ψ))
    have harg : |(n k)*(φ-ψ)| = (n k)*δ := by rw [abs_mul,abs_of_pos (hn k)]
    rw [harg] at ht
    have hm := min_two_le_three_exp_damping (mul_nonneg (hn k).le hδ)
    rw [← neg_mul] at hm
    have ht' : |Real.cos ((n k)*φ)-Real.cos ((n k)*ψ)+((n k)*(φ-ψ))*Real.sin ((n k)*ψ)| ≤
        3*(n k)*δ*(1-Real.exp (-(n k)*δ)) := by
      have heq : (n k)*ψ+(n k)*(φ-ψ) = (n k)*φ := by ring
      rw [heq] at ht
      have hp := mul_le_mul_of_nonneg_left hm (mul_nonneg (hn k).le hδ)
      nlinarith
    have heq : f φ k-f ψ k-(φ-ψ)*d k =
      Real.exp (-(n k)*h)*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)*
        (Real.cos ((n k)*φ)-Real.cos ((n k)*ψ)+((n k)*(φ-ψ))*Real.sin ((n k)*ψ)) := by
      dsimp [f,d]
      ring
    rw [heq,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hA : Real.exp (-(n k)*h)*|boundaryPoleCubicCoefficient c (k+1) (Real.artanh c+h)| ≤ 12/(n k)^3 :=
      (mul_le_of_le_one_left (abs_nonneg _) he).trans hcoef
    have hp := mul_le_mul hA ht' (abs_nonneg _) (by positivity : 0 ≤ 12/(n k)^3)
    have heq' : (12/(n k)^3)*(3*(n k)*δ*(1-Real.exp (-(n k)*δ))) = 36*δ*g k := by
      dsimp [g]
      field_simp
      ring
    rw [← heq']
    exact hp
  have hmajor : Summable (fun k => 36*δ*g k) := hg.mul_left (36*δ)
  have hsum := tsum_of_norm_bounded hmajor.hasSum hpoint
  rw [((hf φ).sub (hf ψ)).tsum_sub (hd.mul_left (φ-ψ)),
    (hf φ).tsum_sub (hf ψ),tsum_mul_left,tsum_mul_left] at hsum
  have hgsum : (∑' k, g k) = boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries δ 0 := by
    change (∑' k, g k) = (∑' k, Real.exp (-(((k+1:ℕ):ℝ))*0)*Real.cos (((k+1:ℕ):ℝ)*0)/(((k+1:ℕ):ℝ)^2)) -
      (∑' k, Real.exp (-(((k+1:ℕ):ℝ))*δ)*Real.cos (((k+1:ℕ):ℝ)*0)/(((k+1:ℕ):ℝ)^2))
    rw [← hs0.tsum_sub hsδ]
    congr 1
    funext k
    dsimp [g,n]
    simp only [mul_zero,Real.exp_zero,Real.cos_zero,one_mul]
    ring
  rw [hgsum,Real.norm_eq_abs] at hsum
  have hD := (boundaryPoleCubicSeries_angular_hasDerivAt hc hc1 hh ψ).deriv
  change deriv (boundaryPoleCubicSeries c h) ψ = ∑' k, d k at hD
  have hinc' := hinc δ hδ hsmall
  change |boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c h ψ-(φ-ψ)*(∑' k,d k)| ≤
    36*δ*(boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries δ 0) at hsum
  rw [← hD] at hsum
  have hm := mul_le_mul_of_nonneg_left hinc' (mul_nonneg (by norm_num : (0:ℝ) ≤ 36) hδ)
  dsimp [δ] at *
  rw [Real.log_abs] at hm
  calc
    _ ≤ 36 * |φ-ψ| * (boundaryDampedSquareSeries 0 0 - boundaryDampedSquareSeries |φ-ψ| 0) := by
      simpa [mul_comm] using hsum
    _ ≤ 36 * |φ-ψ| * (K * |φ-ψ| * (1 + |Real.log (φ-ψ)|)) := hm
    _ = _ := by rw [← sq_abs (φ-ψ)]; ring

/-- Joint first-order expansion at an arbitrary boundary angle. -/
theorem boundaryPoleCubicSeries_joint_taylor_quadratic_log :
    ∃ C : ℝ, 0 < C ∧ ∀ c h φ ψ : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      0 ≤ h → h ≤ 1 → |φ-ψ| ≤ 1 → |φ| ≤ 2*Real.pi → |ψ| ≤ 2*Real.pi →
      |boundaryPoleCubicSeries c h φ - boundaryPoleCubicSeries c 0 ψ -
        h*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k) -
        deriv (boundaryPoleCubicSeries c 0) ψ*(φ-ψ)| ≤
      C*((1+|Real.log h|)*h^2 + (1+|Real.log (φ-ψ)|)*(φ-ψ)^2) := by
  obtain ⟨A,hA,hRad⟩ := boundaryPoleCubicSeries_radial_uniform_quadratic_log
  obtain ⟨B,hB,hAng⟩ := boundaryPoleCubicSeries_angular_taylor_quadratic_log
  obtain ⟨D,hD,hLip⟩ := boundaryPoleCubicSeries_radial_boundary_lipschitz
  refine ⟨A+B+D+1,by positivity,?_⟩
  intro c h φ ψ hc hc1 hh hh1 hsmall hφ hψ
  have hr := hRad c h φ hc hc1 hh hh1
  have ha := hAng c 0 φ ψ hc hc1 (le_refl 0) hsmall
  have hd := hLip c φ ψ hc hc1 hφ hψ
  let X := boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 φ-
    h*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 φ k)
  let Y := boundaryPoleCubicSeries c 0 φ-boundaryPoleCubicSeries c 0 ψ-
    deriv (boundaryPoleCubicSeries c 0) ψ*(φ-ψ)
  let Z := h*((∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 φ k)-
    (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k))
  have htri : |X+Y+Z| ≤ |X|+|Y|+|Z| := by
    have h1 := abs_add_le (X+Y) Z
    have h2 := abs_add_le X Y
    linarith
  have hz : |Z| ≤ D*h*|φ-ψ| := by
    dsimp [Z]
    rw [abs_mul,abs_of_nonneg hh]
    nlinarith
  have hmix : 2*h*|φ-ψ| ≤ h^2+(φ-ψ)^2 := by
    nlinarith [sq_nonneg (h-|φ-ψ|), sq_abs (φ-ψ)]
  have hfirst : 0 ≤ (1+|Real.log h|)*h^2 := by positivity
  have hsecond : 0 ≤ (1+|Real.log (φ-ψ)|)*(φ-ψ)^2 := by positivity
  have hsq1 : h^2 ≤ (1+|Real.log h|)*h^2 := by nlinarith [mul_nonneg (abs_nonneg (Real.log h)) (sq_nonneg h)]
  have hsq2 : (φ-ψ)^2 ≤ (1+|Real.log (φ-ψ)|)*(φ-ψ)^2 := by nlinarith [mul_nonneg (abs_nonneg (Real.log (φ-ψ))) (sq_nonneg (φ-ψ))]
  have hdmix : D*h*|φ-ψ| ≤ D*(h^2+(φ-ψ)^2) := by nlinarith [mul_nonneg (le_of_lt hD) (sub_nonneg.mpr hmix), mul_nonneg (le_of_lt hD) (mul_nonneg hh (abs_nonneg (φ-ψ)))]
  have heq : X+Y+Z = boundaryPoleCubicSeries c h φ - boundaryPoleCubicSeries c 0 ψ -
        h*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k) -
        deriv (boundaryPoleCubicSeries c 0) ψ*(φ-ψ) := by dsimp [X,Y,Z]; ring
  rw [← heq]
  change |X| ≤ A*(1+|Real.log h|)*h^2 at hr
  change |Y| ≤ B*(1+|Real.log (φ-ψ)|)*(φ-ψ)^2 at ha
  have := mul_nonneg (le_of_lt hD) (sub_nonneg.mpr (add_le_add hsq1 hsq2))
  nlinarith

end SteklovLean.Realization.Finite


