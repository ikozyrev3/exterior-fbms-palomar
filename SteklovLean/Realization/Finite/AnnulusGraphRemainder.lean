module

public import SteklovLean.Realization.Finite.AnnulusGraphTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

def linear (L w : ℝ) (X U V : Ambient) :=
  L^2 • (U+V) - (4*L^2*w) • X

def quadratic (L w p q : ℝ) (X U V R : Ambient) :=
  (q^2-p^2) • X + (2*L^2*w) • (V-U) - (2*p*q) • R

def cubic (L w p q : ℝ) (U V Z : Ambient) :=
  (L^2*w^2+q^2) • U + (L^2*w^2+p^2) • V - (2*p*q) • Z

theorem contraction (L w p q a : ℝ) (X U V R Z : Ambient) :
    (L^2*(1-a*w)^2+(a*q)^2) • (X+a • U) +
    (L^2*(1+a*w)^2+(a*p)^2) • (-X+a • V) -
    (2*(a*p*(a*q))) • (R+a • Z) =
    a • linear L w X U V + a^2 • (quadratic L w p q X U V R + a • cubic L w p q U V Z) := by
  unfold linear quadratic cubic
  module

def normalIncrement (c t θ w p q a : ℝ) : Ambient :=
  -(a * annulusRadius c t ^ 2 * w^2) • annulusNormal t θ -
    (p*(1-a*w)) • annulusTimeVector c t θ - (q*(1+a*w)) • annulusAngleVector c t θ

theorem normal_split (c t θ w p q a : ℝ) :
    areaNormal c t θ (a*w) (a*p) (a*q) =
    annulusRadius c t ^ 2 • annulusNormal t θ + a • normalIncrement c t θ w p q a := by
  unfold areaNormal normalIncrement
  module

theorem trace_split {L w a : ℝ} {X U V R Z W n J : Ambient}
    (hW : W = L^2 • n + a • J) (hlin : inner ℝ n (linear L w X U V) = 0) :
    let E := L^2*(1+a*w)^2+(a*p)^2
    let G := L^2*(1-a*w)^2+(a*q)^2
    let F := a*p*(a*q)
    let N := ‖W‖⁻¹ • W
    traceForm E F G (inner ℝ N (X+a • U)) (inner ℝ N (-X+a • V))
      (inner ℝ N (R+a • Z)) =
    a^2 * (inner ℝ J (linear L w X U V) +
      inner ℝ W (quadratic L w p q X U V R + a • cubic L w p q U V Z)) /
      (‖W‖*(E*G-F^2)) := by
  dsimp only [traceForm]
  rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,
    ← real_inner_smul_right,← inner_sub_right,contraction,real_inner_smul_left,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hh : inner ℝ W (linear L w X U V) = a * inner ℝ J (linear L w X U V) := by
    rw [hW,inner_add_left,real_inner_smul_left,real_inner_smul_left,hlin]
    ring
  rw [hh]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem jacobi_remainder (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    (hj : deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ +
      2 * f t θ * (Real.cosh t)⁻¹ ^ 2 = 0) :
    let L := annulusRadius c t
    let w := f t θ * curvature c t
    let X := radial c t θ
    ∃ U V R Z : Ambient,
      (∀ a : ℝ, deriv (deriv (fun x => graph c (fun u v => a*f u v) x θ)) t = X+a • U) ∧
      (∀ a : ℝ, deriv (deriv (graph c (fun u v => a*f u v) t)) θ = -X+a • V) ∧
      (∀ a : ℝ, deriv (fun x => deriv (graph c (fun u v => a*f u v) x) θ) t = R+a • Z) ∧
      ∀ a : ℝ,
      let W := areaNormal c t θ (a*w) (a*p) (a*q)
      let J := normalIncrement c t θ w p q a
      let B := linear L w X U V
      let C := quadratic L w p q X U V R
      let D := cubic L w p q U V Z
      trace c f t θ p q a =
        a^2 * (inner ℝ J B + inner ℝ W (C + a • D)) / ‖W‖^3 := by
  have hk : DifferentiableAt ℝ (curvature c) t :=
    (differentiableAt_const _).div ((annulusRadius_derivative c t).differentiableAt.pow 2)
      (pow_ne_zero _ (annulusRadius_pos hc hc1 t).ne')
  obtain ⟨U,hU,hu⟩ := principal_second (fun x => annulus_time_derivative c x θ)
    (time_second c t θ) (fun x => normal_time hc hc1 x θ) hk
    (fun x => annulusNormal_inner_time hc hc1 x θ) (annulusNormal_unit t θ) ht htt
  obtain ⟨V,hV,hv⟩ := principal_second (annulus_angle_derivative c t)
    (angle_second c t θ) (normal_angle hc hc1 t) (differentiableAt_const _)
    (annulusNormal_inner_angle hc hc1 t) (annulusNormal_unit t θ) ha haa
  obtain ⟨R,Z,hz⟩ := mixed_affine hc hc1 hp haθ hm
  intro L w X
  refine ⟨U,V,R,Z,hu,hv,hz,?_⟩
  rw [annulus_time_metric hc hc1] at hU
  rw [annulus_angle_metric hc hc1] at hV
  have hlin : inner ℝ (annulusNormal t θ) (linear L w X U V) = 0 := by
    unfold linear L w X
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_add_right,
      hU,hV,radial_projection hc hc1]
    rw [← potential hc hc1] at hj
    linear_combination annulusRadius c t ^ 2 * hj
  intro a W J B C D
  have hW := normal_split c t θ w p q a
  have h := trace_split (p := p) (q := q) (R := R) (Z := Z) hW hlin
  obtain ⟨h₁,h₂,h₃⟩ := metric (f := fun x y => a*f x y) hc hc1
    (hp.const_mul a) (hq.const_mul a)
  have hs : ‖W‖^2 = (L^2*(1+a*w)^2+(a*p)^2)*(L^2*(1-a*w)^2+(a*q)^2) -
      (a*p*(a*q))^2 := by
    have hs := areaNormal_sq (f := fun x y => a*f x y) hc hc1
      (hp.const_mul a) (hq.const_mul a)
    unfold gram at hs
    dsimp only at hs
    rw [h₁,h₂,h₃] at hs
    simpa only [W,L,w,mul_assoc] using hs
  rw [show ‖W‖^3 = ‖W‖*‖W‖^2 by ring,hs]
  unfold trace
  dsimp only
  rw [h₁,h₂,h₃,hz]
  unfold graph
  rw [hu,hv]
  simpa only [W,L,w,X,B,C,D,J,unitNormal,mul_assoc] using h


