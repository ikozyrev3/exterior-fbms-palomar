module

public import SteklovLean.Realization.Finite.AnnulusGraphScaledIdentity

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 2000000

abbrev ProfileData := (Fin 11 → ℝ) × (Fin 8 → E)

def profileArea (x : ProfileData) : E :=
  let z := x.1
  let w := z 3*z 1
  ((z 0)^2*(1-(z 7*w)^2)) • x.2 4 -
    (z 8*z 4*(1-z 7*w)) • x.2 0 - (z 8*z 5*(1+z 7*w)) • x.2 1

def profileNumerator (x : ProfileData) : ℝ :=
  let z := x.1
  let L := z 0
  let k := z 1
  let w := z 3*k
  let J := -(z 6*z 7*L^2*w^2) • x.2 4 -
    (z 4*(1-z 7*w)) • x.2 0 - (z 5*(1+z 7*w)) • x.2 1
  let B := L^2 • (((2*z 4-4*z 6*z 3*z 2)*k) • x.2 0 - (2*z 5*k) • x.2 1)
  let C := quadratic L w (z 4) (z 5) (x.2 2) (x.2 5) (x.2 6) (x.2 3)
  let D := cubic L (z 6*w) (z 4) (z 5) (x.2 5) (x.2 6) (x.2 7)
  z 10 * inner ℝ J B + inner ℝ (profileArea x) (z 10 • C + z 9 • D)

def profileTrace (x : ProfileData) := profileNumerator x / ‖profileArea x‖^3

def profilePoint (L k h v p q r a b e m : ℝ) (T A X R N U V Z : E) : ProfileData :=
  (![L,k,h,v,p,q,r,a,b,e,m],![T,A,X,R,N,U,V,Z])

theorem profile_factor (L k h v p q r a b e M : ℝ) (hm : 0 < M) (T A X R N U V Z : E) :
    scaledPieces L k h (M*v) (M*p) (M*q) r a b e T A X R N (M • U) (M • V) (M • Z) =
    M^3 * profileTrace (profilePoint L k h v p q r (a*M) (b*M) e M⁻¹ T A X R N U V Z) := by
  let w := v*k
  let W := (L^2*(1-(a*M*w)^2)) • N - (b*M*p*(1-a*M*w)) • T - (b*M*q*(1+a*M*w)) • A
  let J := -(r*(a*M)*L^2*w^2) • N - (p*(1-a*M*w)) • T - (q*(1+a*M*w)) • A
  let B := L^2 • (((2*p-4*r*v*h)*k) • T - (2*q*k) • A)
  let C := quadratic L w p q X U V R
  let D := cubic L (r*w) p q U V Z
  have hw : (L^2*(1-(a*(M*v*k))^2)) • N - (b*(M*p)*(1-a*(M*v*k))) • T -
      (b*(M*q)*(1+a*(M*v*k))) • A = W := by unfold W w; module
  have hj : -(r*a*L^2*(M*v*k)^2) • N - (M*p*(1-a*(M*v*k))) • T -
      (M*q*(1+a*(M*v*k))) • A = M • J := by unfold J w; module
  have hb : L^2 • (((2*(M*p)-4*r*(M*v)*h)*k) • T - (2*(M*q)*k) • A) = M • B := by
    unfold B; module
  have hc : quadratic L (M*v*k) (M*p) (M*q) X (M • U) (M • V) R = M^2 • C := by
    unfold C quadratic w; module
  have hd : cubic L (r*(M*v*k)) (M*p) (M*q) (M • U) (M • V) (M • Z) = M^3 • D := by
    unfold D cubic w; module
  unfold scaledPieces
  dsimp only
  rw [hw,hj,hb,hc,hd]
  change _ = M^3 * ((M⁻¹ * inner ℝ J B + inner ℝ W (M⁻¹ • C + e • D)) / ‖W‖^3)
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_div_assoc]
  congr 1
  field_simp

theorem profile_control (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      let S := {x : ProfileData | ‖x‖ ≤ B ∧ 1/8 ≤ ‖profileArea x‖}
      (∀ x ∈ S, |profileTrace x| ≤ C) ∧
      ∀ x ∈ S, ∀ y ∈ S, |profileTrace x-profileTrace y| ≤ C*dist x y := by
  have ha : ContDiff ℝ 1 profileArea := by unfold profileArea; dsimp only; fun_prop
  have hn : ContDiff ℝ 1 profileNumerator := by
    unfold profileNumerator
    dsimp only
    unfold quadratic cubic
    apply ContDiff.add
    · apply ContDiff.mul
      · fun_prop
      · apply ContDiff.inner ℝ <;> fun_prop
    · apply ContDiff.inner ℝ <;> fun_prop
  let K := closedBall (0 : ProfileData) B ∩ {x | 1/8 ≤ ‖profileArea x‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ha.continuous.norm)
  have hl : LocallyLipschitzOn K profileTrace := by
    intro p hp
    have hpos : 0 < ‖profileArea p‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) hp.2
    have hh : ContDiffAt ℝ 1 profileTrace p := hn.contDiffAt.div
      ((ha.contDiffAt.norm ℝ (norm_pos_iff.mp hpos)).pow 3) (by positivity)
    obtain ⟨M,V,hV,hM⟩ := hh.exists_lipschitzOnWith
    exact ⟨M,V,mem_nhdsWithin_of_mem_nhds hV,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact hk
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨max C M,le_trans (by positivity) (le_max_right _ _),?_⟩
  intro S
  have sub : S ⊆ K := fun x hx => ⟨by simpa using hx.1,hx.2⟩
  refine ⟨fun x hx => (hC x (sub hx)).trans (le_max_left _ _),?_⟩
  intro x hx y hy
  rw [← Real.dist_eq]
  exact (hM.dist_le_mul x (sub hx) y (sub hy)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

def normalizedPoint (c r a M : ℝ) (u : Plane → ℝ) (x : Plane) : ProfileData :=
  let Y := variationJet u x
  profilePoint (annulusRadius c x.1) (curvature c x.1) (Real.tanh x.1) (M⁻¹*u x)
    (M⁻¹*(r*fderiv ℝ u x (1,0))) (M⁻¹*(r*fderiv ℝ u x (0,1))) r (a*M) (a/r*M) (a/r^2) M⁻¹
    (annulusTimeVector c x.1 x.2) (annulusAngleVector c x.1 x.2) (radial c x.1 x.2)
    (deriv (fun s => annulusAngleVector c s x.2) x.1) (annulusNormal x.1 x.2)
    (M⁻¹ • r^2 • Y.2.2.2.1) (M⁻¹ • r^2 • Y.2.2.2.2.1) (M⁻¹ • r^2 • Y.2.2.2.2.2)

theorem normalized_eq {c r a M : ℝ} {u : Plane → ℝ} {x : Plane} (hc : 0 < c) (hc1 : c < 1)
    (hj : JacobiAt c u x) (hr : 0 < r) (hm : 0 < M) (hs : |a*u x| ≤ 1/4) :
    r^2 * euclideanTrace c (a • u) x =
      a^2 * (M^3 * profileTrace (normalizedPoint c r a M u x)) := by
  rw [scaled_formula hc hc1 hj hr hs]
  unfold normalizedPoint
  dsimp only
  rw [← profile_factor _ _ _ _ _ _ _ _ _ _ _ hm]
  simp only [mul_inv_cancel_left₀ hm.ne',smul_inv_smul₀ hm.ne']
  rfl

theorem normalized_regular {c r a M : ℝ} {u : Plane → ℝ} {x : Plane}
    (hc : 0 < c) (hc1 : c < 1) (hl : 1/2 ≤ annulusRadius c x.1)
    (hm : 0 < M) (hs : |a*u x| ≤ 1/4) :
    1/8 ≤ ‖profileArea (normalizedPoint c r a M u x)‖ := by
  let w := a*u x*curvature c x.1
  let p := a/r*(r*fderiv ℝ u x (1,0))
  let q := a/r*(r*fderiv ℝ u x (0,1))
  have h : profileArea (normalizedPoint c r a M u x) = areaNormal c x.1 x.2 w p q := by
    simp [profileArea,normalizedPoint,profilePoint,areaNormal,w,p,q,mul_assoc,
      mul_inv_cancel_left₀ hm.ne']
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
    exact (mul_le_mul hs hk (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [h]
  have hi := real_inner_le_norm (areaNormal c x.1 x.2 w p q) (annulusNormal x.1 x.2)
  have hu : ‖annulusNormal x.1 x.2‖ = 1 := by
    have hh := annulusNormal_unit x.1 x.2
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (annulusNormal x.1 x.2)]
  rw [(projections hc hc1 x.1 x.2 w p q).1,hu,mul_one] at hi
  refine le_trans ?_ hi
  have h2 : w^2 ≤ 1/4 := by nlinarith [sq_abs w,abs_nonneg w]
  nlinarith [mul_le_mul (show 1/4 ≤ annulusRadius c x.1 ^ 2 by nlinarith)
    (show 3/4 ≤ 1-w^2 by linarith) (by norm_num) (sq_nonneg _)]


