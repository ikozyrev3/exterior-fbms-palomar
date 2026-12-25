module

public import SteklovLean.Realization.Finite.AnnulusGraphLinear
public import SteklovLean.Realization.Finite.AnnulusGraphUniform

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem scaled_quotient {L M P Q a : ℝ} {W J B C D : Ambient}
    (hl : 0 < L) (hm : 0 ≤ M) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hw : L^2*(3/4) ≤ ‖W‖) (hj : ‖J‖ ≤ 4*L*P)
    (hb : ‖B‖ ≤ 8*L^2*P) (hc : ‖C‖ ≤ 4*L*(P^2+M*Q)) (hd : ‖D‖ ≤ 6*P^2*Q) :
    |a^2 * (inner ℝ J B + inner ℝ W (C + a • D)) / ‖W‖^3| ≤
      100*a^2*(P^2+M*Q+|a| *P^2*Q/L)/L^3 := by
  have hW : 0 < ‖W‖ := lt_of_lt_of_le (by positivity) hw
  have h1 : |inner ℝ J B| ≤ ‖W‖*(44*L*P^2) := by
    calc
      _ ≤ 4*L*P*(8*L^2*P) := (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ ≤ L^2*(3/4)*(44*L*P^2) := by
        have hpos : 0 ≤ L^3*P^2 := by positivity
        linear_combination hpos
      _ ≤ _ := by gcongr
  let S := P^2+M*Q+|a| *P^2*Q/L
  have hs : 0 ≤ S := by unfold S; positivity
  have h2 : 44*L*P^2 + ‖C+a • D‖ ≤ 48*L*S := by
    refine (add_le_add_right (norm_add_le _ _) _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ 44*L*P^2 + (4*L*(P^2+M*Q) + |a| *(6*P^2*Q)) := by gcongr
      _ ≤ _ := by
        unfold S
        field_simp
        ring_nf
        gcongr <;> norm_num
  have h3 := (abs_add_le (inner ℝ J B) (inner ℝ W (C+a • D))).trans
    (add_le_add h1 (abs_real_inner_le_norm _ _))
  rw [← mul_add] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 hW.le)
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < ‖W‖^3),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ a^2*(‖W‖*(48*L*S))*L^3 := by gcongr
    _ ≤ 100*a^2*S*‖W‖*(L^2*(3/4))^2 := by
      have hpos : 0 ≤ a^2*S*‖W‖*L^4 := by positivity
      linear_combination 33 / 4 * hpos
    _ ≤ 100*a^2*S*‖W‖*‖W‖^2 := by gcongr
    _ = 100*a^2*S*‖W‖^3 := by ring

variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

theorem separated_trace (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    (hj : deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ +
      2 * f t θ * (Real.cosh t)⁻¹ ^ 2 = 0)
    {M P Q a : ℝ} (hf : |f t θ| ≤ M) (hmp : M ≤ P) (hw : annulusRadius c t * |f t θ * curvature c t| ≤ M)
    (hpM : |p| ≤ P) (hqM : |q| ≤ P)
    (huM : ‖deriv (deriv (fun x => graph c f x θ)) t - radial c t θ‖ ≤ Q)
    (hvM : ‖deriv (deriv (graph c f t)) θ + radial c t θ‖ ≤ Q)
    (hzM : ‖deriv (fun x => deriv (graph c f x) θ) t -
      deriv (fun x => annulusAngleVector c x θ) t‖ ≤ Q)
    (haM : |a| * M ≤ annulusRadius c t / 2) :
    |trace c f t θ p q a| ≤ 100*a^2*(P^2+M*Q+|a| *P^2*Q/annulusRadius c t) / annulusRadius c t ^ 3 := by
  obtain ⟨U,V,R,Z,hu,hv,hz,h⟩ := jacobi_remainder hc hc1 hp hq ht ha haθ hm htt haa hj
  have hR : deriv (fun x => annulusAngleVector c x θ) t = R := by
    have h0 := hz 0
    have he : (fun x => deriv (graph c (fun u v => 0*f u v) x) θ) =
        fun x => annulusAngleVector c x θ := by
      funext x
      change deriv (fun y => graph c (fun u v => 0*f u v) x y) θ = _
      simp only [graph,zero_mul,zero_smul,add_zero]
      exact (annulus_angle_derivative c x θ).deriv
    rwa [he,zero_smul,add_zero] at h0
  have h1 : graph c (fun u v => 1*f u v) = graph c f := by simp
  have hu' := hu 1
  have hv' := hv 1
  have hz' := hz 1
  rw [h1,one_smul] at hu' hv' hz'
  rw [hu',add_sub_cancel_left] at huM
  rw [hv',neg_add_cancel_comm] at hvM
  rw [hz',hR,add_sub_cancel_left] at hzM
  have hl := annulusRadius_pos hc hc1 t
  have hr := mixed_norm hc hc1 t θ
  rw [hR] at hr
  have hb := linear_tangent hc hc1 hp hq ht ha htt haa hj hu' hv'
  have hB := linear_bound hc hc1 (hf.trans hmp) hpM hqM t θ
  dsimp only at hb hB
  rw [← hb] at hB
  obtain ⟨hc',hd⟩ := nonlinear_bounds hl hw hmp hpM hqM
    (radial_norm hc hc1 t θ).le hr huM hvM hzM
  have ha' : |a*(f t θ * curvature c t)| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hl
    rw [abs_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg a)).trans (by linarith)
  have hl' := gram_lower (f := fun u v => a*f u v) hc hc1 (hp.const_mul a)
    (hq.const_mul a) (by rwa [mul_assoc])
  rw [← areaNormal_sq (f := fun u v => a*f u v) hc hc1 (hp.const_mul a) (hq.const_mul a),
    mul_assoc a] at hl'
  rw [h a]
  apply scaled_quotient hl ((abs_nonneg _).trans hf) ((abs_nonneg _).trans hpM)
    ((norm_nonneg _).trans huM) _
    (increment_bound hc hc1 (hw.trans hmp) hpM hqM ha' θ) hB hc' hd
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by convert hl' using 1; ring)


