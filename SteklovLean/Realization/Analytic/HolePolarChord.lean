module

public import SteklovLean.Realization.Analytic.HoleDyadicPoissonCoordinates
public import SteklovLean.Realization.Analytic.NeckAngularChord
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! Scaled Euclidean chord comparisons for full quotient-circle dyadic annuli. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_de7d008e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holePolarPoint (s x : ℝ) (θ : AddCircle (2*Real.pi)) : ℂ :=
  ⟨s*x*circleCosine (2*Real.pi) 1 θ,s*x*circleSine (2*Real.pi) 1 θ⟩

theorem holeCircleCosine_distance (θ φ : AddCircle (2*Real.pi)) :
    circleCosine (2*Real.pi) 1 (θ-φ)=Real.cos (dist θ φ) := by
  obtain ⟨h,he,hd⟩ := exists_circle_difference_lift θ φ
  have hz : θ-φ=(h : AddCircle (2*Real.pi)) := by rw [← he]; abel
  rw [hz,circleFirstCosine_real,← Real.cos_abs,hd]

theorem holePolarPoint_dist_sq (s x y : ℝ) (θ φ : AddCircle (2*Real.pi)) :
    dist (holePolarPoint s x θ) (holePolarPoint s y φ)^2 =
      (s*(x-y))^2+2*s^2*x*y*(1-Real.cos (dist θ φ)) := by
  rw [← holeCircleCosine_distance]
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [← AddCircle.coe_sub,circleFirstCosine_real]
  rw [dist_eq_norm,← Complex.normSq_eq_norm_sq]
  simp only [holePolarPoint,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    circleFirstCosine_real,circleFirstSine_real,Real.cos_sub]
  nlinarith only [congrArg (fun z : ℝ => (s*x)^2*z) (Real.cos_sq_add_sin_sq θ),
    congrArg (fun z : ℝ => (s*y)^2*z) (Real.cos_sq_add_sin_sq φ)]

theorem holePolarPoint_radial_inverse {s x y : ℝ} (hs : 0≤s) (hx : 0≤x) (hy : 0≤y)
    (θ φ : AddCircle (2*Real.pi)) :
    s*|x-y|≤dist (holePolarPoint s x θ) (holePolarPoint s y φ) := by
  apply (sq_le_sq₀ (mul_nonneg hs (abs_nonneg _)) dist_nonneg).mp
  rw [mul_pow,sq_abs,holePolarPoint_dist_sq]
  have h := mul_nonneg (show 0≤2*s^2*x*y by positivity)
    (sub_nonneg.mpr (Real.cos_le_one (dist θ φ)))
  nlinarith only [h]

theorem holePolarPoint_angular_inverse {s x y : ℝ} (hs : 0≤s) (hx : 1≤x) (hy : 1≤y)
    (θ φ : AddCircle (2*Real.pi)) :
    s*dist θ φ≤Real.pi*dist (holePolarPoint s x θ) (holePolarPoint s y φ) := by
  have hd : dist θ φ≤Real.pi := by
    rw [dist_eq_norm]
    simpa only [abs_of_pos (show 0<2*Real.pi by positivity),mul_div_cancel_left₀ _ (show (2 : ℝ)≠0 by norm_num)] using
      AddCircle.norm_le_half_period (2*Real.pi) (x := θ-φ) (show 2*Real.pi≠0 by positivity)
  have ha := angle_sq_le_pi_sq_one_sub_cos (z := dist θ φ) (by rwa [abs_of_nonneg dist_nonneg])
  have hm := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
  have hcos := sub_nonneg.mpr (Real.cos_le_one (dist θ φ))
  have hxy := one_le_mul_of_one_le_of_one_le hx hy
  have hc : s^2*(1-Real.cos (dist θ φ))≤2*s^2*x*y*(1-Real.cos (dist θ φ)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hxy (mul_nonneg (sq_nonneg s) hcos),
      mul_nonneg (sq_nonneg s) hcos]
  have he := holePolarPoint_dist_sq s x y θ φ
  apply (sq_le_sq₀ (mul_nonneg hs dist_nonneg) (mul_nonneg Real.pi_pos.le dist_nonneg)).mp
  rw [mul_pow,mul_pow]
  nlinarith only [hm,mul_le_mul_of_nonneg_left hc (sq_nonneg Real.pi),
    mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (s*(x-y))),he]

theorem holePolarPoint_dyadic_inverse {s : ℝ} (hs : 0<s) (p q : HoleDyadicCylinder) :
    dist p q≤(Real.pi/s)*dist (holePolarPoint s p.1.val p.2) (holePolarPoint s q.1.val q.2) := by
  have hr := holePolarPoint_radial_inverse (x := p.1.val) (y := q.1.val) hs.le (by linarith [p.1.property.1]) (by linarith [q.1.property.1]) p.2 q.2
  have ha := holePolarPoint_angular_inverse hs.le p.1.property.1 q.1.property.1 p.2 q.2
  change max |p.1.val-q.1.val| (dist p.2 q.2)≤_
  rw [div_mul_eq_mul_div,(le_div_iff₀ hs)]
  have hp : 1≤Real.pi := by linarith [Real.pi_gt_three]
  have hD : 0≤dist (holePolarPoint s p.1.val p.2) (holePolarPoint s q.1.val q.2) := dist_nonneg
  rw [max_mul_of_nonneg _ _ hs.le]
  apply max_le
  · nlinarith
  · nlinarith

end Steklov.Realization.Analytic
