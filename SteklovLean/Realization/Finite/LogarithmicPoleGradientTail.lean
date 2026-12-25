module

public import SteklovLean.Realization.Finite.LogarithmicPoleGlobalC1
public import SteklovLean.Realization.Finite.UniformGeometryZeroModeC1

@[expose] public section

/-! Second-derivative tail control for the actual centered logarithmic pole. -/
noncomputable section
open Filter Topology
namespace SteklovLean.Realization.Finite

/-- Exact second-order formula for the logarithmic derivative away from its poles. -/
theorem poleCenteredLogDerivative_deriv {z : ℂ} (hz : z ≠ 0) (hs : Complex.sinh (z/2) ≠ 0) :
    deriv poleCenteredLogDerivative z = 1 / z^2 - 1 / (4 * Complex.sinh (z/2)^2) := by
  have hhalf : DifferentiableAt ℂ (fun w : ℂ => w / 2) z := by fun_prop
  have hc : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh (w/2)) z := by fun_prop
  have hs' : DifferentiableAt ℂ (fun w : ℂ => 2 * Complex.sinh (w/2)) z := by fun_prop
  have hnum : deriv (fun w : ℂ => Complex.cosh (w/2)) z = Complex.sinh (z/2) / 2 := by
    rw [show (fun w : ℂ => Complex.cosh (w/2)) = Complex.cosh ∘ (fun w : ℂ => w/2) by rfl,
      deriv_comp z (Complex.differentiable_cosh _) hhalf, Complex.deriv_cosh]
    rw [deriv_div_const]
    rw [show (fun w : ℂ => w) = id by rfl, deriv_id]
    ring
  have hden : deriv (fun w : ℂ => 2 * Complex.sinh (w/2)) z = Complex.cosh (z/2) := by
    rw [show (fun w : ℂ => 2 * Complex.sinh (w/2)) = (fun q : ℂ => 2 * Complex.sinh q) ∘
      (fun w : ℂ => w/2) by rfl, deriv_comp z (by fun_prop) hhalf]
    rw [deriv_const_mul _ (Complex.differentiable_sinh _), Complex.deriv_sinh, deriv_div_const]
    rw [show (fun w : ℂ => w) = id by rfl, deriv_id]
    ring
  have hden0 : 2 * Complex.sinh (z/2) ≠ 0 := mul_ne_zero (by norm_num) hs
  have hratio := deriv_div hc hs' hden0
  have hnumdiv : DifferentiableAt ℂ ((fun w : ℂ => Complex.cosh (w/2)) /
      (fun w : ℂ => 2*Complex.sinh (w/2))) z := hc.div hs' hden0
  have hconst : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) z := differentiableAt_const _
  have hinv : DifferentiableAt ℂ ((fun _ : ℂ => (1:ℂ)) / id) z :=
    hconst.div differentiableAt_id hz
  unfold poleCenteredLogDerivative
  change deriv (((fun w : ℂ => Complex.cosh (w/2)) /
    (fun w : ℂ => 2*Complex.sinh (w/2))) - ((fun _ : ℂ => (1:ℂ)) / id)) z = _
  rw [deriv_sub hnumdiv hinv]
  rw [deriv_div hc hs' hden0, deriv_div hconst differentiableAt_id hz, hnum, hden]
  simp only [deriv_const, deriv_id]
  have hid : Complex.sinh (z/2)^2 - Complex.cosh (z/2)^2 = -1 := by
    linear_combination -(Complex.cosh_sq_sub_sinh_sq (z/2))
  simp only [id_eq]
  field_simp [hz, hs]
  rw [hid]
  ring

theorem poleCenteredLogDerivative_sinh_ne_zero_of_re_pos {z : ℂ} (hx : 0 < z.re) : Complex.sinh (z/2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := complex_sinh_eq_zero_iff (z/2) |>.mp h
  have hre : z.re / 2 = 0 := by
    have hi := congrArg Complex.re hk
    simpa using hi
  linarith

theorem poleCenteredLogDerivative_deriv_norm_le_right_tail {z : ℂ} (hx : 1 ≤ z.re) :
    ‖deriv poleCenteredLogDerivative z‖ ≤ 3 := by
  have hz : z ≠ 0 := by
    intro h
    rw [h] at hx
    norm_num at hx
  have hs := poleCenteredLogDerivative_sinh_ne_zero_of_re_pos (lt_of_lt_of_le (by norm_num) hx)
  let q : ℂ := z/2
  let e : ℂ := Complex.exp z
  let u : ℂ := Complex.exp q
  let s : ℂ := 2 * Complex.sinh q
  have heq : e = u^2 := by
    dsimp [e,u,q]
    rw [show z = z/2 + z/2 by ring, Complex.exp_add]
    ring
  have he : e - 1 = u*s := by
    have hu2 : e = u*u := by simpa [pow_two] using heq
    have hu0 : 1 = u * Complex.exp (-q) := by
      dsimp [u]
      rw [← Complex.exp_add]
      simp
    calc
      e - 1 = u*u - u*Complex.exp (-q) := by rw [hu2, hu0]
      _ = u * (u - Complex.exp (-q)) := by ring
      _ = u * (2*Complex.sinh q) := by rw [← Complex.two_sinh]
      _ = u*s := by rfl
  have hnorme : ‖u‖^2 = ‖e‖ := by
    calc
    ‖u‖^2 = ‖u^2‖ := by rw [norm_pow]
    _ = ‖e‖ := by rw [← heq]
  have hnorm : ‖e-1‖^2 = ‖e‖ * ‖s‖^2 := by
    calc
      ‖e-1‖^2 = (‖u‖*‖s‖)^2 := by rw [he,norm_mul]
      _ = (‖u‖^2) * ‖s‖^2 := by ring
      _ = ‖e‖ * ‖s‖^2 := by rw [hnorme]
  have hnorms : ‖(4:ℂ) * Complex.sinh q^2‖ = ‖s‖^2 := by
    dsimp [s]
    rw [norm_mul, norm_pow, norm_mul]
    norm_num
    ring
  have hterm : ‖(1:ℂ) / (4 * Complex.sinh q^2)‖ = ‖e‖ / ‖e-1‖^2 := by
    rw [norm_div, norm_one, hnorms, hnorm]
    have hs0 : ‖s‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      dsimp [s,q]
      exact mul_ne_zero (by norm_num) hs
    have he0 : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero z)
    field_simp [hs0, he0]
  have heLower : 2 ≤ ‖e‖ := by
    rw [Complex.norm_exp]
    linarith [Real.add_one_le_exp z.re]
  have hdenLower : ‖e‖ - 1 ≤ ‖e-1‖ := by
    simpa [e] using norm_sub_norm_le e (1:ℂ)
  have hratio : ‖e‖ / ‖e-1‖^2 ≤ 2 := by
    have hdpos : 0 < ‖e-1‖ := by
      have : 1 ≤ ‖e‖ := le_trans (by norm_num) heLower
      linarith [hdenLower]
    have hsq : (‖e‖ - 1)^2 ≤ ‖e-1‖^2 := by
      nlinarith [sq_nonneg (‖e-1‖ - (‖e‖ - 1))]
    apply (div_le_iff₀ (sq_pos_of_pos hdpos)).2
    nlinarith [hsq, sq_nonneg (‖e‖ - 2)]
  have hzNorm : 1 ≤ ‖z‖ := by
    exact (le_trans hx (le_abs_self z.re)).trans (Complex.abs_re_le_norm z)
  have hfirst : ‖(1:ℂ)/z^2‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_pow]
    calc
      1 / ‖z‖^2 ≤ 1 / 1 := by
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith [hzNorm]
      _ = 1 := by norm_num
  calc
    ‖deriv poleCenteredLogDerivative z‖ = ‖(1:ℂ)/z^2 - (1:ℂ)/(4*Complex.sinh q^2)‖ := by
      rw [poleCenteredLogDerivative_deriv hz hs]
    _ ≤ ‖(1:ℂ)/z^2‖ + ‖(1:ℂ)/(4*Complex.sinh q^2)‖ := norm_sub_le _ _
    _ ≤ 1+2 := add_le_add hfirst (by rw [hterm]; exact hratio)
    _ = 3 := by norm_num

theorem poleCenteredLogDerivative_fderiv_bound_right_tail {z : ℂ} (hx : 1 ≤ z.re) :
    DifferentiableAt ℝ poleCenteredLogDerivative z ∧
      ‖fderiv ℝ poleCenteredLogDerivative z‖ ≤ 3 := by
  have hz : z ≠ 0 := by
    intro h
    rw [h] at hx
    norm_num at hx
  have hs : Complex.sinh (z/2) ≠ 0 :=
    poleCenteredLogDerivative_sinh_ne_zero_of_re_pos (lt_of_lt_of_le (by norm_num) hx)
  have hnum : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh (w/2)) z := by fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ => 2 * Complex.sinh (w/2)) z := by fun_prop
  have hden0 : 2 * Complex.sinh (z/2) ≠ 0 := mul_ne_zero (by norm_num) hs
  have hconst : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) z := differentiableAt_const _
  have hinv : DifferentiableAt ℂ ((fun _ : ℂ => (1:ℂ)) / id) z := hconst.div differentiableAt_id hz
  have hD : DifferentiableAt ℂ poleCenteredLogDerivative z := by
    change DifferentiableAt ℂ (((fun w : ℂ => Complex.cosh (w/2)) /
      (fun w : ℂ => 2 * Complex.sinh (w/2))) - ((fun _ : ℂ => (1:ℂ)) / id)) z
    exact (hnum.div hden hden0).sub hinv
  have hF := hD.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hDreal : DifferentiableAt ℝ poleCenteredLogDerivative z := hF.differentiableAt
  refine ⟨hDreal, ?_⟩
  rw [hF.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  change ‖w • deriv poleCenteredLogDerivative z‖ ≤ 3 * ‖w‖
  rw [norm_smul]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (poleCenteredLogDerivative_deriv_norm_le_right_tail hx) (norm_nonneg w)

theorem poleCenteredLogDerivative_lipschitz_right_tail :
    LipschitzOnWith ⟨3, by norm_num⟩ poleCenteredLogDerivative
      {z : ℂ | 1 ≤ z.re} := by
  let S : Set ℂ := {z : ℂ | 1 ≤ z.re}
  have hconv : Convex ℝ S := by
    change Convex ℝ (Complex.reCLM.toLinearMap ⁻¹' Set.Ici (1:ℝ))
    exact (convex_Ici (1:ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ poleCenteredLogDerivative z := by
    intro z hz
    exact (poleCenteredLogDerivative_fderiv_bound_right_tail hz).1
  have hbound : ∀ z : ℂ, z ∈ S → ‖fderiv ℝ poleCenteredLogDerivative z‖₊ ≤ (3 : NNReal) := by
    intro z hz
    have hh := (poleCenteredLogDerivative_fderiv_bound_right_tail hz).2
    exact_mod_cast hh
  exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le hdiff hbound hconv

/-- On a broad angular strip, the gradient of the actual centered logarithmic
Green-pole correction is uniformly Lipschitz along the radial tail. This is a
second-derivative estimate for that correction alone. -/
theorem smoothLogarithmicPoleCorrection_gradient_lipschitz_on_right_tail :
    LipschitzOnWith (12 : NNReal)
      (fun p : ℝ × ℝ => fderiv ℝ smoothLogarithmicPoleCorrection p)
      {p : ℝ × ℝ | 1 ≤ p.1 ∧ |p.2| ≤ (3/2:ℝ)*Real.pi} := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro p hp q hq
  rcases hp with ⟨hpx,hpy⟩
  rcases hq with ⟨hqx,hqy⟩
  let zp := poleComplexCoordinates p
  let zq := poleComplexCoordinates q
  have hpθwide : |p.2| < 2 * Real.pi := by
    rw [abs_lt]
    rcases abs_le.mp hpy with ⟨hL,hR⟩
    constructor <;> nlinarith [Real.pi_pos]
  have hqθwide : |q.2| < 2 * Real.pi := by
    rw [abs_lt]
    rcases abs_le.mp hqy with ⟨hL,hR⟩
    constructor <;> nlinarith [Real.pi_pos]
  have hzpRe : 1 ≤ zp.re := by simpa [zp,poleComplexCoordinates] using hpx
  have hzqRe : 1 ≤ zq.re := by simpa [zq,poleComplexCoordinates] using hqx
  have hzp : zp ∈ {z : ℂ | 1 ≤ z.re} := hzpRe
  have hzq : zq ∈ {z : ℂ | 1 ≤ z.re} := hzqRe
  have hDlip := poleCenteredLogDerivative_lipschitz_right_tail
  have hDdiff : ‖poleCenteredLogDerivative zp - poleCenteredLogDerivative zq‖ ≤
      3 * dist zp zq := by
    have h := (lipschitzOnWith_iff_norm_sub_le.mp hDlip) hzp hzq
    have hc : (↑(⟨3, by norm_num⟩ : NNReal) : ℝ) = 3 := rfl
    change ‖poleCenteredLogDerivative zp - poleCenteredLogDerivative zq‖ ≤
      (↑(⟨3, by norm_num⟩ : NNReal) : ℝ) * ‖zp-zq‖ at h
    rw [hc] at h
    simpa [dist_eq_norm] using h
  have hcoord : dist zp zq ≤ 2 * dist p q := by
    rw [dist_eq_norm, dist_eq_norm]
    have hzexp : zp-zq = ((p.1-q.1:ℝ):ℂ) + ((p.2-q.2:ℝ):ℂ)*Complex.I := by
      simp [zp,zq,poleComplexCoordinates, Complex.ofReal_sub]
      ring
    rw [hzexp]
    calc
      ‖((p.1-q.1:ℝ):ℂ) + ((p.2-q.2:ℝ):ℂ)*Complex.I‖ ≤
          ‖((p.1-q.1:ℝ):ℂ)‖ + ‖((p.2-q.2:ℝ):ℂ)*Complex.I‖ := norm_add_le _ _
      _ = ‖(p-q).1‖ + ‖(p-q).2‖ := by
        rw [Prod.fst_sub, Prod.snd_sub]
        simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one,
          Real.norm_eq_abs]
      _ ≤ ‖p-q‖ + ‖p-q‖ := add_le_add (norm_fst_le (p-q)) (norm_snd_le (p-q))
      _ = 2*‖p-q‖ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hzNonzeroP : zp ≠ 0 := by
    intro hz
    have hre : zp.re=0 := congrArg Complex.re hz
    rw [hre] at hzpRe
    norm_num at hzpRe
  have hzNonzeroQ : zq ≠ 0 := by
    intro hz
    have hre : zq.re=0 := congrArg Complex.re hz
    rw [hre] at hzqRe
    norm_num at hzqRe
  have hsP : poleSinch (zp/2) ≠ 0 := poleSinch_ne_zero_of_im_lt_two_pi zp (by
    simpa [poleComplexCoordinates,zp] using hpθwide)
  have hsQ : poleSinch (zq/2) ≠ 0 := poleSinch_ne_zero_of_im_lt_two_pi zq (by
    simpa [poleComplexCoordinates,zq] using hqθwide)
  have hformP := smoothLogarithmicPoleCorrection_fderiv_apply_eq p v hzNonzeroP hsP hpθwide
  have hformQ := smoothLogarithmicPoleCorrection_fderiv_apply_eq q v hzNonzeroQ hsQ hqθwide
  rw [ContinuousLinearMap.sub_apply, hformP, hformQ, Real.norm_eq_abs]
  let w : ℂ := (v.1:ℂ)+(v.2:ℂ)*Complex.I
  have hw : ‖w‖ ≤ 2*‖v‖ := by
    dsimp [w]
    calc
      ‖(v.1:ℂ)+(v.2:ℂ)*Complex.I‖ ≤ ‖(v.1:ℂ)‖+‖(v.2:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = ‖v.1‖+‖v.2‖ := by simp
      _ ≤ ‖v‖+‖v‖ := add_le_add (norm_fst_le v) (norm_snd_le v)
      _ = 2*‖v‖ := by ring
  have hreal : (poleCenteredLogDerivative zp*w).re - (poleCenteredLogDerivative zq*w).re =
      ((poleCenteredLogDerivative zp-poleCenteredLogDerivative zq)*w).re := by
    rw [sub_mul]
    simp only [Complex.sub_re, Complex.mul_re]
  calc
    |(poleCenteredLogDerivative zp*w).re-(poleCenteredLogDerivative zq*w).re| ≤
        ‖(poleCenteredLogDerivative zp-poleCenteredLogDerivative zq)*w‖ := by
      rw [hreal]
      exact Complex.abs_re_le_norm _
    _ = ‖poleCenteredLogDerivative zp-poleCenteredLogDerivative zq‖*‖w‖ := norm_mul _ _
    _ ≤ (3*dist zp zq)*(2*‖v‖) := by
      calc
        _ ≤ (3*dist zp zq)*‖w‖ := mul_le_mul_of_nonneg_right hDdiff (norm_nonneg w)
        _ ≤ (3*dist zp zq)*(2*‖v‖) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ (3*(2*dist p q))*(2*‖v‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hcoord (by norm_num)
    _ = 12*dist p q*‖v‖ := by ring

/-- On the interior of the wider right-tail strip, the actual second Frechet
derivative of the centered logarithmic correction has operator norm at most
12. -/
theorem smoothLogarithmicPoleCorrection_iteratedFDeriv_two_norm_le_right_tail
    (p : ℝ × ℝ) (hx : 1 < p.1) (hθ : |p.2| < (3/2:ℝ)*Real.pi) :
    ‖iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection p‖ ≤ 12 := by
  let a : ℝ := (3/2:ℝ)*Real.pi
  let S : Set (ℝ × ℝ) := {q | 1 ≤ q.1 ∧ |q.2| ≤ a}
  have hxN : Set.Ioi (1:ℝ) ∈ 𝓝 p.1 := isOpen_Ioi.mem_nhds hx
  have hθlow : -a < p.2 := by
    rw [abs_lt] at hθ
    dsimp [a]
    exact hθ.1
  have hθhigh : p.2 < a := by
    rw [abs_lt] at hθ
    dsimp [a]
    exact hθ.2
  have hθN : Set.Ioo (-a) a ∈ 𝓝 p.2 := Ioo_mem_nhds hθlow hθhigh
  have hprod : Set.Ioi (1:ℝ) ×ˢ Set.Ioo (-a) a ∈ 𝓝 p := by
    exact prod_mem_nhds hxN hθN
  have hS : S ∈ 𝓝 p := by
    apply Filter.mem_of_superset hprod
    intro q hq
    rcases hq with ⟨hq1,hq2⟩
    change 1 < q.1 at hq1
    change -a < q.2 ∧ q.2 < a at hq2
    constructor
    · exact hq1.le
    · rw [abs_le]
      exact ⟨hq2.1.le, hq2.2.le⟩
  have hLip := smoothLogarithmicPoleCorrection_gradient_lipschitz_on_right_tail
  have hLipS : LipschitzOnWith (12:NNReal)
      (fun q : ℝ × ℝ => fderiv ℝ smoothLogarithmicPoleCorrection q) S := hLip
  have hgrad : ‖fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ smoothLogarithmicPoleCorrection q) p‖ ≤ 12 :=
    norm_fderiv_le_of_lipschitzOn ℝ hS hLipS
  have hnorm : ‖iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection p‖ =
      ‖fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ smoothLogarithmicPoleCorrection q) p‖ := by
    calc
      ‖iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection p‖ =
          ‖iteratedFDeriv ℝ 1 (fderiv ℝ smoothLogarithmicPoleCorrection) p‖ := by
        symm
        exact norm_iteratedFDeriv_fderiv (𝕜 := ℝ)
          (f := smoothLogarithmicPoleCorrection) (x := p) (n := 1)
      _ = ‖fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ smoothLogarithmicPoleCorrection q) p‖ := by
        rw [norm_iteratedFDeriv_one]
  exact hnorm.trans_le hgrad

/-- The actual centered logarithmic correction is even under simultaneous
reflection of its radial and angular coordinates. -/
theorem smoothLogarithmicPoleCorrection_neg (p : ℝ × ℝ) :
    smoothLogarithmicPoleCorrection (-p) = smoothLogarithmicPoleCorrection p := by
  have hcoord : poleComplexCoordinates (-p) = -poleComplexCoordinates p := by
    simp [poleComplexCoordinates]
    ring
  rw [smoothLogarithmicPoleCorrection, smoothLogarithmicPoleCorrection, hcoord]
  exact poleCenteredLogCorrection_even _

/-- Every iterated Frechet derivative of the actual centered correction has
the same norm at opposite points. This is composition by the negation linear
isometry, applied to the exact evenness identity. -/
theorem smoothLogarithmicPoleCorrection_iteratedFDeriv_norm_eq_neg
    (p : ℝ × ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n smoothLogarithmicPoleCorrection p‖ =
      ‖iteratedFDeriv ℝ n smoothLogarithmicPoleCorrection (-p)‖ := by
  let N : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) := LinearIsometryEquiv.neg ℝ
  have heven : smoothLogarithmicPoleCorrection ∘ (N : (ℝ × ℝ) → (ℝ × ℝ)) =
      smoothLogarithmicPoleCorrection := by
    funext q
    simpa [N] using smoothLogarithmicPoleCorrection_neg q
  have hnorm := N.norm_iteratedFDeriv_comp_right
    smoothLogarithmicPoleCorrection p n
  rw [heven] at hnorm
  simpa [N] using hnorm

/-- The genuine second Frechet derivative of the actual centered logarithmic
correction has the same uniform bound on both radial tails of the physical
angular strip. -/
theorem smoothLogarithmicPoleCorrection_iteratedFDeriv_two_norm_le_two_sided_tail
    (p : ℝ × ℝ) (hx : 1 < |p.1|) (hθ : |p.2| ≤ Real.pi) :
    ‖iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection p‖ ≤ 12 := by
  have hθwide (q : ℝ × ℝ) (hq : |q.2| ≤ Real.pi) :
      |q.2| < (3 / 2 : ℝ) * Real.pi := by
    calc
      |q.2| ≤ Real.pi := hq
      _ < (3 / 2 : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  by_cases hpos : 0 ≤ p.1
  · have habs : |p.1| = p.1 := abs_of_nonneg hpos
    rw [habs] at hx
    exact smoothLogarithmicPoleCorrection_iteratedFDeriv_two_norm_le_right_tail
      p hx (hθwide p hθ)
  · have hneg : p.1 < 0 := lt_of_not_ge hpos
    have hleft : 1 < (-p).1 := by
      have habs : |p.1| = -p.1 := abs_of_neg hneg
      rw [habs] at hx
      simpa using hx
    rw [smoothLogarithmicPoleCorrection_iteratedFDeriv_norm_eq_neg p 2]
    exact smoothLogarithmicPoleCorrection_iteratedFDeriv_two_norm_le_right_tail
      (-p) hleft (hθwide (-p) (by simpa using hθ))

/-- Compactness controls the central radial window and the two-sided tail
estimate controls its complement, giving one global C2 bound for the actual
centered logarithmic correction on the physical angular strip. -/
theorem exists_smoothLogarithmicPoleCorrection_global_iteratedFDeriv_two_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × ℝ,
      |p.2| ≤ Real.pi →
        ‖iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection p‖ ≤ C := by
  obtain ⟨C, hC, hcompact⟩ :=
    exists_smoothLogarithmicPoleCorrection_iteratedFDeriv_bound_on_compact_strip 2 1
  refine ⟨max C 12, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro p hθ
  by_cases hwindow : |p.1| ≤ 1
  · exact (hcompact p hwindow hθ).trans (le_max_left _ _)
  · have htail : 1 < |p.1| := lt_of_not_ge hwindow
    exact (smoothLogarithmicPoleCorrection_iteratedFDeriv_two_norm_le_two_sided_tail
      p htail hθ).trans (le_max_right _ _)


end SteklovLean.Realization.Finite
