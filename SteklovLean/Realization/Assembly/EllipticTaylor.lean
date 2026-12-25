module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SteklovLean.Realization.Assembly.EllipticDifference

@[expose] public section

/-! # The quadratic Taylor polynomial has no third differences -/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Taylor polynomial.** -/
theorem taylor_two {w : E → ℝ} {z : E} {R M : ℝ} (hR : 0 < R) (cw : ContDiffOn ℝ 2 w (ball z R))
    (hM : ∀ y ∈ ball z R, ‖D2 w y-D2 w z‖ ≤ M) : ∃ v : E → ℝ, ContDiffOn ℝ 2 v (ball z R) ∧ (∀ y ∈ ball z R, |v y| ≤ M*R^2) ∧
    (∀ y ∈ ball z R, D2 v y = D2 w y-D2 w z) ∧
    ∀ a b h x, secondDiff v a b (x+h)-secondDiff v a b x = secondDiff w a b (x+h)-secondDiff w a b x := by
  have at' {y : E} (hy : y ∈ ball z R) : ContDiffAt ℝ 2 w y := cw.contDiffAt (isOpen_ball.mem_nhds hy)
  have hz := mem_ball_self (x := z) hR
  have M0 : 0 ≤ M := (norm_nonneg (D2 w z-D2 w z)).trans (hM z hz)
  have sy : ∀ a b, D2 w z a b = D2 w z b a := (at' hz).isSymmSndFDerivAt (by simp)
  let B := D2 w z
  let l := fderiv ℝ w z
  let v : E → ℝ := fun y => w y-(w z+l (y-z)+1/2*B (y-z) (y-z))
  have dp (y : E) : HasFDerivAt (fun y => w z+l (y-z)+1/2*B (y-z) (y-z)) (l+B (y-z)) y := by
    have i : HasFDerivAt (fun y : E => y-z) (ContinuousLinearMap.id ℝ E) y := (hasFDerivAt_id y).sub_const z
    have h₁ := (B.hasFDerivAt.comp y i).clm_apply i
    have h₂ := ((l.hasFDerivAt.comp y i).const_add (w z)).add (h₁.const_mul (1/2:ℝ))
    refine h₂.congr_fderiv ?_
    ext a
    simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
      Function.comp_apply]
    rw [show B a (y-z) = B (y-z) a from sy _ _]
    ring
  have dv {y : E} (hy : y ∈ ball z R) : HasFDerivAt v (fderiv ℝ w y-(l+B (y-z))) y :=
    (((at' hy).differentiableAt (by norm_num)).hasFDerivAt).sub (dp y)
  have dv₂ {y : E} (hy : y ∈ ball z R) : HasFDerivAt (fderiv ℝ v) (D2 w y-B) y := by
    have ev : fderiv ℝ v =ᶠ[𝓝 y] fun y => fderiv ℝ w y-(l+B (y-z)) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x hx using (dv hx).fderiv
    have i : HasFDerivAt (fun y : E => y-z) (ContinuousLinearMap.id ℝ E) y := (hasFDerivAt_id y).sub_const z
    have h₁ := (((at' hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.sub
      ((B.hasFDerivAt.comp y i).const_add l)
    exact (h₁.congr_of_eventuallyEq ev).congr_fderiv (by ext; simp)
  refine ⟨v,?_,fun y hy => ?_,fun y hy => (dv₂ hy).fderiv,fun a b h x => ?_⟩
  · refine cw.sub (ContDiff.contDiffOn ?_)
    have i : ContDiff ℝ 2 fun y : E => y-z := contDiff_id.sub contDiff_const
    exact (contDiff_const.add (l.contDiff.comp i)).add (contDiff_const.mul ((B.contDiff.comp i).clm_apply i))
  · have g {x : E} (hx : x ∈ ball z R) : ‖fderiv ℝ v x‖ ≤ M*R := by
      have h := (convex_ball z R).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fderiv ℝ v) (C := M)
        (fun y hy => (dv₂ hy).hasFDerivWithinAt) hM hz hx
      have z0 : fderiv ℝ v z = 0 := by rw [(dv hz).fderiv]; simp [l]
      rw [z0,sub_zero] at h
      rw [mem_ball,dist_eq_norm] at hx
      exact h.trans (by gcongr)
    have h := (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v) (C := M*R)
      (fun y hy => (dv hy).differentiableAt) (fun y hy => g hy) hz hy
    have z0 : v z = 0 := by simp [v]
    rw [z0,sub_zero,Real.norm_eq_abs] at h
    rw [mem_ball,dist_eq_norm] at hy
    calc _ ≤ M*R*‖y-z‖ := h
      _ ≤ M*R*R := by gcongr
      _ = _ := by ring
  · unfold secondDiff
    simp only [v,map_add,map_sub,add_apply,sub_apply]
    ring
end

end SteklovLean.Realization.Assembly
