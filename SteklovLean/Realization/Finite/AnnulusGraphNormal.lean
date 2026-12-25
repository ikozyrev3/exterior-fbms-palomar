module

public import SteklovLean.Realization.Finite.AnnulusGraphMetric

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
set_option backward.isDefEq.respectTransparency false
variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

/-- Oriented normal with the area density built in. Here w = fκ
and p,q are derivatives in the two conformal coordinates. -/
def areaNormal (c t θ w p q : ℝ) : Ambient :=
  (annulusRadius c t ^ 2 * (1-w^2)) • annulusNormal t θ -
    (p*(1-w)) • annulusTimeVector c t θ - (q*(1+w)) • annulusAngleVector c t θ

theorem projections (hc : 0 < c) (hc1 : c < 1) (t θ w p q : ℝ) :
    let W := areaNormal c t θ w p q
    let L := annulusRadius c t
    inner ℝ W (annulusNormal t θ) = L^2*(1-w^2) ∧
    inner ℝ W (annulusTimeVector c t θ) = -(p*(1-w))*L^2 ∧
    inner ℝ W (annulusAngleVector c t θ) = -(q*(1+w))*L^2 := by
  have ht := annulusNormal_inner_time hc hc1 t θ
  have ha := annulusNormal_inner_angle hc hc1 t θ
  have hm := annulus_metric_orthogonal hc hc1 t θ
  simp only [areaNormal,inner_sub_left,real_inner_smul_left,annulusNormal_unit,
    ht,ha,hm,(real_inner_comm _ _).trans ht,(real_inner_comm _ _).trans ha,
    (real_inner_comm _ _).trans hm,annulus_time_metric hc hc1,annulus_angle_metric hc hc1]
  constructor
  · ring
  constructor <;> ring

theorem orthogonal (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) :
    let W := areaNormal c t θ (f t θ * curvature c t) p q
    inner ℝ W (deriv (fun u => graph c f u θ) t) = 0 ∧
    inner ℝ W (deriv (graph c f t) θ) = 0 := by
  obtain ⟨hn,ht,ha⟩ := projections hc hc1 t θ (f t θ * curvature c t) p q
  dsimp only
  rw [(time hc hc1 hp).deriv,(angle hc hc1 hq).deriv]
  simp only [inner_add_right,real_inner_smul_right,hn,ht,ha]
  constructor <;> ring

theorem areaNormal_sq (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) :
    ‖areaNormal c t θ (f t θ * curvature c t) p q‖ ^ 2 = gram c f t θ := by
  obtain ⟨hn,ht,ha⟩ := projections hc hc1 t θ (f t θ * curvature c t) p q
  rw [← real_inner_self_eq_norm_sq,determinant hc hc1 hp hq]
  conv_lhs => rhs; unfold areaNormal
  simp only [inner_sub_right,real_inner_smul_right,hn,ht,ha]
  ring

def unitNormal (c t θ w p q : ℝ) : Ambient :=
  ‖areaNormal c t θ w p q‖⁻¹ • areaNormal c t θ w p q

theorem unit_normal (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (hf : |f t θ * curvature c t| ≤ 1/2) :
    let n := unitNormal c t θ (f t θ * curvature c t) p q
    ‖n‖ = 1 ∧ inner ℝ n (deriv (fun u => graph c f u θ) t) = 0 ∧
      inner ℝ n (deriv (graph c f t) θ) = 0 := by
  have hL := annulusRadius_pos hc hc1 t
  have hpos := (show 0 < annulusRadius c t ^ 4 * (9/16) by positivity).trans_le
    (gram_lower hc hc1 hp hq hf)
  rw [← areaNormal_sq hc hc1 hp hq] at hpos
  have hne := (sq_pos_iff.mp hpos)
  obtain ⟨ht,ha⟩ := orthogonal hc hc1 hp hq
  simp [unitNormal,norm_smul,real_inner_smul_left,ht,ha,hne]

theorem areaNormal_variation (c t θ w p q : ℝ) :
    HasDerivAt (fun a : ℝ => areaNormal c t θ (a*w) (a*p) (a*q))
      (-(p • annulusTimeVector c t θ) - q • annulusAngleVector c t θ) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have hw := h.mul_const w
  unfold areaNormal
  convert (((((hw.pow 2).const_sub 1).const_mul (annulusRadius c t ^ 2)).smul_const
    (annulusNormal t θ)).sub (((h.mul_const p).mul (hw.const_sub 1)).smul_const
    (annulusTimeVector c t θ))).sub (((h.mul_const q).mul (hw.const_add 1)).smul_const
    (annulusAngleVector c t θ)) using 1; simp

theorem normal_zero (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    unitNormal c t θ 0 0 0 = annulusNormal t θ := by
  have hL := (annulusRadius_pos hc hc1 t).ne'
  have hn : ‖annulusNormal t θ‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t θ)]
  simp [unitNormal,areaNormal,norm_smul,hn,smul_smul,hL,abs_of_pos (annulusRadius_pos hc hc1 t)]

theorem normal_variation (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) :
    HasDerivAt (fun a : ℝ => unitNormal c t θ (a*(f t θ*curvature c t)) (a*p) (a*q))
      ((annulusRadius c t ^ 2)⁻¹ •
        (-(p • annulusTimeVector c t θ) - q • annulusAngleVector c t θ)) 0 := by
  let w := f t θ * curvature c t
  let W := fun a : ℝ => areaNormal c t θ (a*w) (a*p) (a*q)
  have he : (fun a => ‖W a‖) =
      (fun a => Real.sqrt (gram c (fun u v => a*f u v) t θ)) := by
    funext a
    rw [← areaNormal_sq (f := fun u v => a*f u v) hc hc1 (hp.const_mul a) (hq.const_mul a),
      Real.sqrt_sq (norm_nonneg _)]
    simp only [W,w,mul_assoc]
  have hn := area_variation hc hc1 hp hq
  rw [← he] at hn
  have h0 : ‖W 0‖ = annulusRadius c t ^ 2 := by
    change (fun a => ‖W a‖) 0 = _
    rw [he]
    dsimp only
    rw [determinant (f := fun u v => 0*f u v) hc hc1 (hp.const_mul 0) (hq.const_mul 0)]
    simp [show annulusRadius c t ^ 4 = (annulusRadius c t ^ 2)^2 by ring]
    exact Real.sqrt_sq (sq_nonneg _)
  have hne : ‖W 0‖ ≠ 0 := by rw [h0]; exact pow_ne_zero _ (annulusRadius_pos hc hc1 t).ne'
  have h := (hn.inv hne).smul (areaNormal_variation c t θ w p q)
  simp only [Pi.inv_apply,h0,neg_zero,zero_div,zero_smul,add_zero] at h
  exact h


