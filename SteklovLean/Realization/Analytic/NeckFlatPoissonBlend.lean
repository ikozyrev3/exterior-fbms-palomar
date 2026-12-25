module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryCorrection
public import SteklovLean.Realization.Analytic.NeckFlatDirichletMaximum

@[expose] public section

/-! Actual exponential mode blend and uniqueness against the scalar finite Dirichlet correction. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic.Neck
open Set

def flatPoissonBlend (k S a b s : ℝ) : ℝ :=
  a*Real.exp (-k*(s+S))+b*Real.exp (-k*(S-s))

def flatPoissonBlendFirst (k S a b s : ℝ) : ℝ :=
  (-k*a)*Real.exp (-k*(s+S))+(k*b)*Real.exp (-k*(S-s))

theorem hasDerivAt_flatPoissonBlend (k S a b s : ℝ) :
    HasDerivAt (flatPoissonBlend k S a b) (flatPoissonBlendFirst k S a b s) s := by
  have hL := (((hasDerivAt_id s).add_const S).const_mul (-k)).exp
  have hR := (((hasDerivAt_const s S).sub (hasDerivAt_id s)).const_mul (-k)).exp
  convert! (hL.const_mul a).add (hR.const_mul b) using 1
  dsimp [flatPoissonBlendFirst]
  ring

theorem hasDerivAt_flatPoissonBlendFirst (k S a b s : ℝ) :
    HasDerivAt (flatPoissonBlendFirst k S a b) (k^2*flatPoissonBlend k S a b s) s := by
  have hL := (((hasDerivAt_id s).add_const S).const_mul (-k)).exp
  have hR := (((hasDerivAt_const s S).sub (hasDerivAt_id s)).const_mul (-k)).exp
  convert! (hL.const_mul (-k*a)).add (hR.const_mul (k*b)) using 1
  dsimp [flatPoissonBlend]
  ring

theorem flatPoissonBlend_equation (k S a b s : ℝ) :
    deriv (deriv (flatPoissonBlend k S a b)) s-k^2*flatPoissonBlend k S a b s = 0 := by
  have he : deriv (flatPoissonBlend k S a b) = flatPoissonBlendFirst k S a b :=
    funext fun t => (hasDerivAt_flatPoissonBlend k S a b t).deriv
  rw [he,(hasDerivAt_flatPoissonBlendFirst k S a b s).deriv,sub_self]

theorem contDiff_flatPoissonBlend (k S a b : ℝ) : ContDiff ℝ 2 (flatPoissonBlend k S a b) := by
  unfold flatPoissonBlend
  fun_prop

theorem flatBoundaryCorrection_unique {k S A B : ℝ} (hk : 0 < k) (hS : 0 < S)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Ioo (-S) S, deriv (deriv u) t-k^2*u t = 0)
    (hl : u (-S) = A) (hr : u S = B) (s : ℝ) (hs : s ∈ Icc (-S) S) :
    u s = flatBoundaryCorrection k S A B s := by
  have hv := (contDiff_flatBoundaryCorrection k S A B : ContDiff ℝ 2 _)
  have hd : deriv (u-flatBoundaryCorrection k S A B) = deriv u-deriv (flatBoundaryCorrection k S A B) :=
    funext fun t => deriv_sub (hu.differentiable (by norm_num) t) (hv.differentiable (by norm_num) t)
  have hdd (t : ℝ) : deriv (deriv (u-flatBoundaryCorrection k S A B)) t =
      deriv (deriv u) t-deriv (deriv (flatBoundaryCorrection k S A B)) t := by
    rw [hd]
    exact deriv_sub (hu.differentiable_deriv_two t) (hv.differentiable_deriv_two t)
  have hz := flat_zero_dirichlet_eq_zero hk hS (hu.continuous.sub hv.continuous).continuousOn
    (u := u-flatBoundaryCorrection k S A B)
    (fun t ht => by
      rw [hdd]
      change deriv (deriv u) t-deriv (deriv (flatBoundaryCorrection k S A B)) t-
        k^2*(u t-flatBoundaryCorrection k S A B t) = 0
      linarith [heq t ht,flatBoundaryCorrection_equation k S A B t])
    (by change u (-S)-flatBoundaryCorrection k S A B (-S) = 0; rw [hl,flatBoundaryCorrection_left hk hS,sub_self])
    (by change u S-flatBoundaryCorrection k S A B S = 0; rw [hr,flatBoundaryCorrection_right hk hS,sub_self]) s hs
  exact sub_eq_zero.mp hz

theorem flatPoissonBlend_eq_boundaryCorrection {k S a b A B : ℝ} (hk : 0 < k) (hS : 0 < S)
    (hL : a+b*Real.exp (-(2*k*S)) = A) (hR : b+a*Real.exp (-(2*k*S)) = B)
    (s : ℝ) (hs : s ∈ Icc (-S) S) : flatPoissonBlend k S a b s = flatBoundaryCorrection k S A B s := by
  apply flatBoundaryCorrection_unique hk hS (contDiff_flatPoissonBlend k S a b)
    (fun t _ => flatPoissonBlend_equation k S a b t) _ _ s hs
  · unfold flatPoissonBlend
    rw [show -k*(-S+S)=0 by ring,show -k*(S-(-S))= -(2*k*S) by ring,Real.exp_zero,mul_one]
    exact hL
  · unfold flatPoissonBlend
    rw [show -k*(S-S)=0 by ring,show -k*(S+S)= -(2*k*S) by ring,Real.exp_zero,mul_one]
    linarith

end Steklov.Realization.Analytic.Neck
