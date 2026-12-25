module

public import Mathlib
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

/-!
# Limits of difference quotients

`w ∈ C²` in a ball, and the difference quotients of `w` in a direction `e` have second derivatives with a common Hölder bound. Then `∂_e w` is
`C²`, and `D²w` has the derivative `D²(∂_e w)` in the direction `e`, with the same bounds. The second derivatives of the quotients converge by
interpolation.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ

/-- The difference quotient. -/
def quot {F : Type*} [AddCommGroup F] [Module ℝ F] (e : Plane) (h : ℝ) (g : Plane → F) (y : Plane) : F := h⁻¹ • (g (y+h • e)-g y)

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- A family which is uniformly Cauchy for `h → 0`, `h ≠ 0`, has a uniform limit. -/
theorem uniform_limit [CompleteSpace F] {q : ℝ → Plane → F} {U : Set Plane}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ, s ≠ 0 → t ≠ 0 → |s| < δ → |t| < δ → ∀ y ∈ U, ‖q s y-q t y‖ ≤ ε) :
    ∃ G : Plane → F, TendstoUniformlyOn q G (𝓝[≠] 0) U := by
  have small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 ∧ |s| < δ := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) hδ)] with s h₁ h₂
    exact ⟨h₁,by simpa using h₂⟩
  have lim (y : Plane) (hy : y ∈ U) : ∃ g, Tendsto (fun s => q s y) (𝓝[≠] 0) (𝓝 g) := by
    refine cauchy_map_iff_exists_tendsto.mp ?_
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    obtain ⟨δ,hδ,k⟩ := h (ε/2) (by positivity)
    refine ⟨(fun s => q s y) '' {s | s ≠ 0 ∧ |s| < δ},image_mem_map (small hδ),?_⟩
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [dist_eq_norm]
    exact (k s t hs.1 ht.1 hs.2 ht.2 y hy).trans_lt (by linarith)
  choose! G hG using lim
  refine ⟨G,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨δ,hδ,k⟩ := h (ε/2) (by positivity)
  filter_upwards [small hδ] with s hs y hy
  have l : ‖G y-q s y‖ ≤ ε/2 := by
    refine le_of_tendsto ((hG y hy).sub_const (q s y)).norm ?_
    filter_upwards [small hδ] with t ht
    exact k t s ht.1 hs.1 ht.2 hs.2 y hy
  rw [dist_eq_norm]
  linarith

theorem quot_hasFDerivAt {g : Plane → F} {e : Plane} {h : ℝ} {y : Plane} (h₁ : DifferentiableAt ℝ g y) (h₂ : DifferentiableAt ℝ g (y+h • e)) :
    HasFDerivAt (quot e h g) (quot e h (fderiv ℝ g) y) y :=
  (((hasFDerivAt_comp_add_right (h • e)).mpr h₂.hasFDerivAt).sub h₁.hasFDerivAt).const_smul h⁻¹

/-- The quotient is close to the derivative. -/
theorem quot_near {g : Plane → F} {e : Plane} (he : ‖e‖ = 1) {y : Plane} {r M h : ℝ} (h0 : h ≠ 0) (hr : |h| < r)
    (d : ∀ z ∈ ball y r, DifferentiableAt ℝ g z) (o : ∀ z ∈ ball y r, ‖fderiv ℝ g z-fderiv ℝ g y‖ ≤ M*‖z-y‖) (hM : 0 ≤ M) :
    ‖quot e h g y-fderiv ℝ g y e‖ ≤ M*|h| := by
  have nh : ‖h • e‖ = |h| := by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  have ah : 0 < |h| := abs_pos.mpr h0
  have k := (convex_closedBall y |h|).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z => g z-fderiv ℝ g y z) (C := M*|h|)
    (f' := fun z => fderiv ℝ g z-fderiv ℝ g y)
    (fun z hz => ((d z (closedBall_subset_ball hr hz)).hasFDerivAt.sub (fderiv ℝ g y).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz => (o z (closedBall_subset_ball hr hz)).trans (by rw [mem_closedBall,dist_eq_norm] at hz; gcongr))
    (mem_closedBall_self ah.le) (y := y+h • e) (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,nh])
  rw [add_sub_cancel_left,nh,map_add,map_smul] at k
  have e₁ : quot e h g y-fderiv ℝ g y e = h⁻¹ • (g (y+h • e)-(fderiv ℝ g y y+h • fderiv ℝ g y e)-(g y-fderiv ℝ g y y)) := by
    have : fderiv ℝ g y e = h⁻¹ • (h • fderiv ℝ g y e) := by rw [smul_smul,inv_mul_cancel₀ h0,one_smul]
    unfold quot
    conv_lhs => rw [this]
    rw [← smul_sub]; congr 1; abel
  rw [e₁,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ ah]
  linarith

theorem quot_tendsto {g : Plane → F} {g' : Plane →L[ℝ] F} {y : Plane} (h : HasFDerivAt g g' y) (e : Plane) :
    Tendsto (fun s => quot e s g y) (𝓝[≠] 0) (𝓝 (g' e)) := by
  have l : HasDerivAt (fun t : ℝ => g (y+t • e)) (g' e) 0 := h.hasLineDerivAt e
  have k := hasDerivAt_iff_tendsto_slope_zero.mp l
  simpa [quot] using k

/-- **The derivative in the direction `e` is differentiable**, if the quotients of the derivative are uniformly Cauchy. -/
theorem limit_derivative [CompleteSpace F] {g : Plane → F} {e x : Plane} {R r : ℝ} (he : ‖e‖ = 1) (hr : r < R)
    (d : ∀ y ∈ ball x R, DifferentiableAt ℝ g y)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ, s ≠ 0 → t ≠ 0 → |s| < δ → |t| < δ → ∀ y ∈ ball x r, ‖quot e s (fderiv ℝ g) y-quot e t (fderiv ℝ g) y‖ ≤ ε) :
    ∃ G : Plane → Plane →L[ℝ] F, TendstoUniformlyOn (fun s => quot e s (fderiv ℝ g)) G (𝓝[≠] 0) (ball x r) ∧
      ∀ y ∈ ball x r, HasFDerivAt (fun z => fderiv ℝ g z e) (G y) y := by
  obtain ⟨G,hG⟩ := uniform_limit h
  refine ⟨G,hG,fun y hy => ?_⟩
  have nb : ball x r ∈ 𝓝 y := isOpen_ball.mem_nhds hy
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (𝕜 := ℝ) (f := fun s => quot e s g) (f' := fun s => quot e s (fderiv ℝ g)) (l := 𝓝[≠] (0:ℝ))
    ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mp hG).mono_right (le_principal_iff.mpr nb)) ?_ ?_
  · have small : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| < R-r := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) (sub_pos.mpr hr))] with s h₂
      simpa using h₂
    filter_upwards [small.prod_mk nb] with p hp
    obtain ⟨h₁,h₂⟩ := hp
    rw [dist_eq_norm] at h₂
    refine quot_hasFDerivAt (d _ (by rw [mem_ball,dist_eq_norm]; linarith)) (d _ ?_)
    rw [mem_ball,dist_eq_norm,add_sub_right_comm]
    have := norm_add_le (p.2-x) (p.1 • e)
    rw [norm_smul,he,mul_one,Real.norm_eq_abs] at this
    linarith
  · filter_upwards [nb] with z hz
    exact quot_tendsto (d z (ball_subset_ball hr.le hz)).hasFDerivAt e
end

end SteklovLean.Realization.Assembly
