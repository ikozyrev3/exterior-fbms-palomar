module

public import SteklovLean.Realization.Finite.ArticleInitialErrorEndTube

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
set_option backward.isDefEq.respectTransparency false
variable {c t θ p q : ℝ}

def curvature (c t : ℝ) := neckScale c / annulusRadius c t ^ 2

def graph (c : ℝ) (f : ℝ → ℝ → ℝ) (t θ : ℝ) : Ambient :=
  annulusPosition c t θ + f t θ • annulusNormal t θ

theorem normal_time (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    HasDerivAt (fun u => annulusNormal u θ)
      (curvature c t • annulusTimeVector c t θ) t := by
  have hs := (neckScale_pos hc hc1).ne'
  have h := (Real.cosh_pos t).ne'
  have hD := ((Real.hasDerivAt_cosh t).inv h).neg
  have ht : HasDerivAt Real.tanh ((Real.cosh t)^2)⁻¹ t := by
    simp_rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) h using 1
    rw [← sq,← sq,Real.cosh_sq_sub_sinh_sq,one_div]
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert hD.mul_const (Real.cos θ) using 1
    · rfl
    · change curvature c t * (neckScale c * Real.sinh t * Real.cos θ) = _
      unfold curvature annulusRadius
      field_simp
  · convert hD.mul_const (Real.sin θ) using 1
    · rfl
    · change curvature c t * (neckScale c * Real.sinh t * Real.sin θ) = _
      unfold curvature annulusRadius
      field_simp
  · convert ht using 1
    · rfl
    · change curvature c t * neckScale c = _
      unfold curvature annulusRadius
      field_simp

theorem normal_angle (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    HasDerivAt (fun u => annulusNormal t u)
      ((-curvature c t) • annulusAngleVector c t θ) θ := by
  have hs := (neckScale_pos hc hc1).ne'
  have h := (Real.cosh_pos t).ne'
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (Real.hasDerivAt_cos θ).const_mul (-(Real.cosh t)⁻¹) using 1
    · rfl
    · change -curvature c t * (-annulusRadius c t * Real.sin θ) = _
      unfold curvature annulusRadius
      field_simp
  · convert (Real.hasDerivAt_sin θ).const_mul (-(Real.cosh t)⁻¹) using 1
    · rfl
    · change -curvature c t * (annulusRadius c t * Real.cos θ) = _
      unfold curvature annulusRadius
      field_simp
  · convert hasDerivAt_const θ (Real.tanh t) using 1
    · rfl
    · change -curvature c t * 0 = _
      ring

variable {f : ℝ → ℝ → ℝ}

theorem time (hc : 0 < c) (hc1 : c < 1) (hp : HasDerivAt (fun u => f u θ) p t) :
    HasDerivAt (fun u => graph c f u θ)
      ((1+f t θ * curvature c t) • annulusTimeVector c t θ + p • annulusNormal t θ) t := by
  convert (annulus_time_derivative c t θ).add (hp.smul (normal_time hc hc1 t θ)) using 1
  · rfl
  module

theorem angle (hc : 0 < c) (hc1 : c < 1) (hq : HasDerivAt (f t) q θ) :
    HasDerivAt (graph c f t)
      ((1-f t θ * curvature c t) • annulusAngleVector c t θ + q • annulusNormal t θ) θ := by
  convert (annulus_angle_derivative c t θ).add (hq.smul (normal_angle hc hc1 t θ)) using 1
  · rfl
  module

theorem tube (t : Set.Ici (Real.artanh c)) (θ : ℝ) :
    articleEndNormalTubeMap c (t, (θ : AddCircle (2 * Real.pi))) (f t θ) =
      graph c f t θ := by
  rw [articleEndNormalTubeMap_eq_position_add_normal,annulusCylinderPosition_coe,
    articleAnnulusCylinderNormal_coe,graph]

theorem metric (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) :
    let T := deriv (fun u => graph c f u θ) t
    let A := deriv (graph c f t) θ
    let k := curvature c t
    let L := annulusRadius c t
    inner ℝ T T = L^2*(1+f t θ*k)^2 + p^2 ∧
    inner ℝ T A = p*q ∧
    inner ℝ A A = L^2*(1-f t θ*k)^2 + q^2 := by
  dsimp only
  rw [(time hc hc1 hp).deriv,(angle hc hc1 hq).deriv]
  have ht := annulusNormal_inner_time hc hc1 t θ
  have ha := annulusNormal_inner_angle hc hc1 t θ
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    annulus_time_metric hc hc1,annulus_angle_metric hc hc1,annulus_metric_orthogonal hc hc1,
    annulusNormal_unit,ht,ha,(real_inner_comm _ _).trans ht,(real_inner_comm _ _).trans ha]
  constructor
  · ring
  constructor <;> ring

def gram (c : ℝ) (f : ℝ → ℝ → ℝ) (t θ : ℝ) :=
  let T := deriv (fun u => graph c f u θ) t
  let A := deriv (graph c f t) θ
  inner ℝ T T * inner ℝ A A - inner ℝ T A ^ 2

theorem determinant (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) :
    let w := f t θ * curvature c t
    let L := annulusRadius c t
    gram c f t θ = L^4*(1-w^2)^2 + L^2*((1+w)^2*q^2 + (1-w)^2*p^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := metric hc hc1 hp hq
  unfold gram
  dsimp only
  rw [h₁,h₂,h₃]
  ring

theorem gram_lower (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (hf : |f t θ * curvature c t| ≤ 1/2) :
    annulusRadius c t ^ 4 * (9/16) ≤ gram c f t θ := by
  rw [determinant hc hc1 hp hq]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  have h : 3/4 ≤ 1-(f t θ * curvature c t)^2 := by
    nlinarith [sq_abs (f t θ * curvature c t),abs_nonneg (f t θ * curvature c t)]
  nlinarith

theorem gram_variation (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) :
    HasDerivAt (fun a : ℝ => gram c (fun u v => a*f u v) t θ) 0 0 := by
  let L := annulusRadius c t
  let w := f t θ * curvature c t
  have he : (fun a : ℝ => gram c (fun u v => a*f u v) t θ) =
      fun a => L^4*(1-(a*w)^2)^2 + L^2*((1+a*w)^2*(a*q)^2 + (1-a*w)^2*(a*p)^2) := by
    funext a
    rw [determinant (f := fun u v => a*f u v) hc hc1 (hp.const_mul a) (hq.const_mul a)]
    simp only [L,w,mul_assoc]
  rw [he]
  have h := (hasDerivAt_id' (0:ℝ)).mul_const w
  have hi := hasDerivAt_id' (0:ℝ)
  convert ((((h.pow 2).const_sub 1).pow 2).const_mul (L^4)).add
    (((((h.const_add 1).pow 2).mul ((hi.mul_const q).pow 2)).add
      (((h.const_sub 1).pow 2).mul ((hi.mul_const p).pow 2))).const_mul (L^2)) using 1; simp

theorem area_variation (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) :
    HasDerivAt (fun a : ℝ => Real.sqrt (gram c (fun u v => a*f u v) t θ)) 0 0 := by
  have h0 : gram c (fun u v => 0*f u v) t θ ≠ 0 := by
    rw [determinant (f := fun u v => 0*f u v) hc hc1 (hp.const_mul 0) (hq.const_mul 0)]
    simp [ne_of_gt (annulusRadius_pos hc hc1 t)]
  simpa using (gram_variation hc hc1 hp hq).sqrt h0


