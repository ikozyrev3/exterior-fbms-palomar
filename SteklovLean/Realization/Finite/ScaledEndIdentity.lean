module

public import SteklovLean.Realization.Finite.AnnulusGraphEndJet
public import SteklovLean.Realization.Finite.ScaledTraceProfile

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 2000000


theorem pieces_dilate (s L k h v p q r a b e : ℝ) (hs : 0 < s)
    (T A X R N U V Z : E) :
    scaledPieces (s*L) k h v p q r a b e (s • T) (s • A) (s • X) (s • R) N U V Z =
      (s^3)⁻¹ * scaledPieces L (s*k) h v p q r (a/s) (b/s) (e/s) T A X R N U V Z := by
  let w := v*k
  have hw : v*(s*k) = s*w := by unfold w; ring
  have hc : quadratic (s*L) w p q (s • X) U V (s • R) =
      s • quadratic L (s*w) p q X U V R := by unfold quadratic; module
  have hd : cubic (s*L) (r*w) p q U V Z = cubic L (r*(s*w)) p q U V Z := by
    unfold cubic; module
  have hW : ((s*L)^2*(1-(a*w)^2)) • N - (b*p*(1-a*w)) • s • T - (b*q*(1+a*w)) • s • A =
      s^2 • ((L^2*(1-(a*w)^2)) • N - (b/s*p*(1-a*w)) • T - (b/s*q*(1+a*w)) • A) := by
    generalize he : b/s = b₀
    rw [div_eq_iff hs.ne'] at he
    rw [he]
    module
  have hJ : -(r*a*(s*L)^2*w^2) • N - (p*(1-a*w)) • s • T - (q*(1+a*w)) • s • A =
      s • (-(r*(a/s)*L^2*(s*w)^2) • N - (p*(1-a*w)) • T - (q*(1+a*w)) • A) := by
    rw [show r*(a/s)*L^2*(s*w)^2 = r*a*L^2*s*w^2 by field_simp]
    module
  have hB : (s*L)^2 • (((2*p-4*r*v*h)*k) • s • T - (2*q*k) • s • A) =
      s^2 • L^2 • (((2*p-4*r*v*h)*(s*k)) • T - (2*q*(s*k)) • A) := by module
  unfold scaledPieces
  dsimp only
  rw [hw,show a/s*(s*w) = a*w by field_simp,hW,hJ,hB,hc,hd]
  rw [show ∀ Y : E, e • Y = s • ((e/s) • Y) from fun Y => by rw [smul_smul,mul_div_cancel₀ _ hs.ne']]
  rw [← smul_add,real_inner_smul_left,real_inner_smul_right _ _ (s^2),real_inner_smul_left,
    real_inner_smul_right _ _ s,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [mul_pow,← mul_div_assoc]
  field_simp

def endPoint (c s r a M : ℝ) (u : Plane → ℝ) (x : Plane) : ProfileData :=
  let Y := variationJet u x
  profilePoint (s⁻¹*annulusRadius c x.1) (s*curvature c x.1) (Real.tanh x.1) (M⁻¹*u x)
    (M⁻¹*(r*fderiv ℝ u x (1,0))) (M⁻¹*(r*fderiv ℝ u x (0,1))) r
    (a/s*M) (a/r/s*M) (a/r^2/s) M⁻¹
    (s⁻¹ • annulusTimeVector c x.1 x.2) (s⁻¹ • annulusAngleVector c x.1 x.2)
    (s⁻¹ • radial c x.1 x.2) (s⁻¹ • deriv (fun t => annulusAngleVector c t x.2) x.1)
    (annulusNormal x.1 x.2)
    (M⁻¹ • r^2 • Y.2.2.2.1) (M⁻¹ • r^2 • Y.2.2.2.2.1) (M⁻¹ • r^2 • Y.2.2.2.2.2)

theorem endPoint_eq {c s t r a M : ℝ} {u : Plane → ℝ} {x : Plane} (hc : 0 < c) (hc1 : c < 1)
    (hj : EndJacobiAt c t u x) (hs : 0 < s) (hr : 0 < r) (hm : 0 < M) (hv : |a*u x| ≤ 1/4) :
    r^2 * euclideanTrace c (a • u) x =
      a^2 * ((s^3)⁻¹ * (M^3 * profileTrace (endPoint c s r a M u x))) := by
  rw [scaled_formula_general hc hc1 hj.1 hj.2.1 hj.2.2.2 hr hv]
  unfold scaledFormula endPoint
  dsimp only
  rw [← profile_factor _ _ _ _ _ _ _ _ _ _ _ hm]
  simp only [mul_inv_cancel_left₀ hm.ne',smul_inv_smul₀ hm.ne']
  rw [← pieces_dilate _ _ _ _ _ _ _ _ _ _ _ hs]
  simp only [mul_inv_cancel_left₀ hs.ne',smul_inv_smul₀ hs.ne']

theorem endPoint_regular {c s r a M : ℝ} {u : Plane → ℝ} {x : Plane}
    (hc : 0 < c) (hc1 : c < 1) (hl : 1/2 ≤ annulusRadius c x.1)
    (hs : 0 < s) (hL : s ≤ 2*annulusRadius c x.1)
    (hm : 0 < M) (hv : |a*u x| ≤ 1/4) :
    1/8 ≤ ‖profileArea (endPoint c s r a M u x)‖ := by
  let w := a*u x*curvature c x.1
  let p := a/r*(r*fderiv ℝ u x (1,0))
  let q := a/r*(r*fderiv ℝ u x (0,1))
  have h : profileArea (endPoint c s r a M u x) =
      (s⁻¹)^2 • areaNormal c x.1 x.2 w p q := by
    have he : a/s*M*(M⁻¹*u x*(s*curvature c x.1)) = w := by unfold w; field_simp
    simp [profileArea,endPoint,profilePoint]
    rw [he]
    simp [areaNormal,p,q,mul_assoc,mul_inv_cancel_left₀ hm.ne',div_eq_mul_inv]
    module
  have hk : |curvature c x.1| ≤ 2 := by
    have hn := neckScale_pos hc hc1
    have hp := annulusRadius_pos hc hc1 x.1
    have he : neckScale c ≤ annulusRadius c x.1 :=
      le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
    rw [curvature,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    nlinarith
  have hw : |w| ≤ 1/2 := by
    unfold w
    rw [abs_mul]
    exact (mul_le_mul hv hk (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [h]
  have hi := real_inner_le_norm (areaNormal c x.1 x.2 w p q) (annulusNormal x.1 x.2)
  have hu : ‖annulusNormal x.1 x.2‖ = 1 := by
    have hh := annulusNormal_unit x.1 x.2
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (annulusNormal x.1 x.2)]
  rw [(projections hc hc1 x.1 x.2 w p q).1,hu,mul_one] at hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
  have h2 : w^2 ≤ 1/4 := by nlinarith [sq_abs w,abs_nonneg w]
  rw [← mul_assoc,← mul_pow]
  have hlow : 1/2 ≤ s⁻¹ * annulusRadius c x.1 := by
    rw [inv_mul_eq_div,le_div_iff₀ hs]
    linarith
  nlinarith [mul_le_mul (show 1/4 ≤ (s⁻¹*annulusRadius c x.1)^2 by nlinarith)
    (show 3/4 ≤ 1-w^2 by linarith) (by norm_num) (sq_nonneg _)]


