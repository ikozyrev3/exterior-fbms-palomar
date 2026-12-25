module

public import SteklovLean.Realization.Finite.AnnulusGraphRemainder

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

theorem second_vector {X T n : ℝ → Ambient} {g k : ℝ → ℝ} {z d : ℝ}
    {R : Ambient} (hX : ∀ x, HasDerivAt X (T x) x) (hT : HasDerivAt T R z)
    (hn : ∀ x, HasDerivAt n (k x • T x) x) (hk : HasDerivAt k d z)
    (hg : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ g x) (hgg : DifferentiableAt ℝ (deriv g) z) :
    deriv (deriv (fun x => X x + g x • n x)) z =
      R + (g z*k z) • R + (g z*d + 2*deriv g z*k z) • T z + deriv (deriv g) z • n z := by
  have he : deriv (fun x => X x + g x • n x) =ᶠ[𝓝 z]
      T + (g • (k • T) + deriv g • n) := by
    filter_upwards [hg] with x hx
    exact ((hX x).add (hx.hasDerivAt.smul (hn x))).deriv
  have hy := hT.add ((hg.self_of_nhds.hasDerivAt.smul (hk.smul hT)).add
    (hgg.hasDerivAt.smul (hn z)))
  rw [he.deriv_eq,hy.deriv,show (k • T) z = k z • T z from rfl]
  module

theorem curvature_deriv (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    HasDerivAt (curvature c) (-2*Real.tanh t * curvature c t) t := by
  have hl := (annulusRadius_pos hc hc1 t).ne'
  have hs := (neckScale_pos hc hc1).ne'
  have hh := (Real.cosh_pos t).ne'
  convert (hasDerivAt_const t (neckScale c)).div ((annulusRadius_derivative c t).pow 2)
    (pow_ne_zero _ hl) using 1
  · rfl
  · simp only [Pi.pow_apply,curvature,annulusRadius,Real.tanh_eq_sinh_div_cosh]
    push_cast
    field_simp
    ring

theorem radial_decomposition (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    radial c t θ = Real.tanh t • annulusTimeVector c t θ -
      (curvature c t * annulusRadius c t ^ 2) • annulusNormal t θ := by
  have hs := (neckScale_pos hc hc1).ne'
  have hh := (Real.cosh_pos t).ne'
  ext i
  fin_cases i <;> simp [radial,annulusNormal,annulusTimeVector,curvature,annulusRadius,
    Real.tanh_eq_sinh_div_cosh] <;> field_simp <;>
    first | ring1 | rw [show Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 by linarith [Real.cosh_sq_sub_sinh_sq t],mul_comm]

theorem linear_tangent (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    (hj : deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ +
      2 * f t θ * (Real.cosh t)⁻¹ ^ 2 = 0)
    {U V : Ambient}
    (hu : deriv (deriv (fun x => graph c f x θ)) t = radial c t θ + U)
    (hv : deriv (deriv (graph c f t)) θ = -radial c t θ + V) :
    let L := annulusRadius c t
    let k := curvature c t
    linear L (f t θ*k) (radial c t θ) U V =
      L^2 • (((2*p-4*f t θ*Real.tanh t)*k) • annulusTimeVector c t θ -
        (2*q*k) • annulusAngleVector c t θ) := by
  have ht' := second_vector (fun x => annulus_time_derivative c x θ)
    (time_second c t θ) (fun x => normal_time hc hc1 x θ) (curvature_deriv hc hc1 t) ht htt
  have ha' := second_vector (annulus_angle_derivative c t)
    (angle_second c t θ) (normal_angle hc hc1 t) (hasDerivAt_const θ (-curvature c t)) ha haa
  unfold graph at hu hv
  rw [ht',hp.deriv] at hu
  change deriv (deriv (fun y => annulusPosition c t y + f t y • annulusNormal t y)) θ = _ at hv
  rw [ha',hq.deriv] at hv
  rw [← potential hc hc1] at hj
  have hu' := eq_sub_of_add_eq' hu.symm
  have hv' := eq_sub_of_add_eq' hv.symm
  dsimp only
  unfold linear
  rw [hu',hv',radial_decomposition hc hc1,show deriv (deriv (f t)) θ =
    -(2*f t θ*(curvature c t ^ 2 * annulusRadius c t ^ 2)) -
      deriv (deriv (fun u => f u θ)) t by linarith]
  module

theorem linear_bound (hc : 0 < c) (hc1 : c < 1) {M v : ℝ}
    (hf : |v| ≤ M) (hp : |p| ≤ M) (hq : |q| ≤ M) (t θ : ℝ) :
    let L := annulusRadius c t
    let k := curvature c t
    ‖L^2 • (((2*p-4*v*Real.tanh t)*k) • annulusTimeVector c t θ -
        (2*q*k) • annulusAngleVector c t θ)‖ ≤ 8*L^2*M := by
  let L := annulusRadius c t
  have hl : 0 < L := annulusRadius_pos hc hc1 t
  have hM := (abs_nonneg _).trans hf
  have ht : ‖annulusTimeVector c t θ‖ = L := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hl.le,← real_inner_self_eq_norm_sq]
    exact annulus_time_metric hc hc1 t θ
  have ha : ‖annulusAngleVector c t θ‖ = L := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hl.le,← real_inner_self_eq_norm_sq]
    exact annulus_angle_metric hc hc1 t θ
  have hk : |curvature c t| * L ≤ 1 := by
    have h := neckScale_pos hc hc1
    have hL : neckScale c ≤ L := le_mul_of_one_le_right h.le (Real.one_le_cosh _)
    change |neckScale c / L^2| * L ≤ 1
    rw [abs_of_pos (by positivity : 0 < neckScale c / L^2)]
    field_simp
    exact hL
  have hw : |Real.tanh t| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos t),div_le_iff₀ (Real.cosh_pos t)]
    nlinarith [Real.cosh_sq_sub_sinh_sq t,sq_abs (Real.sinh t),Real.cosh_pos t]
  have hb : |2*p-4*v*Real.tanh t| ≤ 6*M := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ 2*M+4*M*1 := by gcongr
      _ = _ := by ring
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans
  rw [norm_smul,norm_smul,ht,ha,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul (2*q),
    mul_assoc _ _ L,mul_assoc |2*q| _ L,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ annulusRadius c t ^ 2 * (6*M*1 + 2*M*1) := by gcongr
    _ = _ := by ring

theorem nonlinear_bounds {L w M P Q : ℝ} {X R U V Z : Ambient}
    (hl : 0 < L) (hw : L*|w| ≤ M) (hmp : M ≤ P) (hp : |p| ≤ P) (hq : |q| ≤ P)
    (hx : ‖X‖ ≤ L) (hr : ‖R‖ ≤ L) (hu : ‖U‖ ≤ Q) (hv : ‖V‖ ≤ Q) (hz : ‖Z‖ ≤ Q) :
    ‖quadratic L w p q X U V R‖ ≤ 4*L*(P^2+M*Q) ∧
    ‖cubic L w p q U V Z‖ ≤ 6*P^2*Q := by
  have hm : 0 ≤ M := le_trans (by positivity) hw
  have hP := hm.trans hmp
  have hQ := (norm_nonneg _).trans hu
  have h1 : L^2*|w| ≤ L*M := by rw [sq,mul_assoc]; gcongr
  have h2 : L^2*w^2 ≤ P^2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (hw.trans hmp) 2
  have h3 : p^2 ≤ P^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2
  have h4 : q^2 ≤ P^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hq 2
  have h5 : |2*p*q| ≤ 2*P*P := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  constructor
  · unfold quadratic
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_smul,Real.norm_eq_abs]
    rw [abs_mul (2*L^2),abs_of_nonneg (by positivity : 0 ≤ 2*L^2),mul_assoc 2 (L^2)]
    have hd : |q^2-p^2| ≤ P^2+P^2 := (abs_sub _ _).trans (by simpa using add_le_add h4 h3)
    have := (norm_sub_le V U).trans (add_le_add hv hu)
    calc
      _ ≤ (P^2+P^2)*L + 2*(L*M)*(Q+Q) + 2*P*P*L := by gcongr
      _ = _ := by ring
  · unfold cubic
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_smul,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ L^2*w^2+q^2),
      abs_of_nonneg (by positivity : 0 ≤ L^2*w^2+p^2)]
    calc
      _ ≤ (P^2+P^2)*Q + (P^2+P^2)*Q + 2*P*P*Q := by gcongr
      _ = _ := by ring


