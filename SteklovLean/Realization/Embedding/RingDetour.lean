module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-! Two close points outside a disc are joined by two segments outside the disc. -/
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
namespace SteklovLean.Realization.Embedding

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Motion away from the origin does not decrease the norm. -/
theorem norm_le_add_smul {u v : V} (h : 0 ≤ ⟪u,v⟫) {s : ℝ} (hs : 0 ≤ s) : ‖u‖ ≤ ‖u+s • v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right]
  have := mul_nonneg hs h
  have := sq_nonneg ‖s • v‖
  linarith

theorem segment_outside {u z : V} (h : 0 ≤ ⟪u,z-u⟫) {w : V} (hw : w ∈ segment ℝ u z) : ‖u‖ ≤ ‖w‖ := by
  obtain ⟨s,hs,rfl⟩ := (segment_eq_image' ℝ u z) ▸ hw
  exact norm_le_add_smul h hs.1

/-- The intermediate point. -/
def detour (x y : V) : V := x+(‖x-y‖/‖y‖) • y

/-- **The detour.** Both segments stay outside the disc of radius `r`, and all lengths are comparable with
the distance of the two points. -/
theorem detour_spec {x y : V} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) (h : ‖x-y‖ ≤ r) :
    ‖x-detour x y‖ = ‖x-y‖ ∧ ‖detour x y-y‖ ≤ 2*‖x-y‖ ∧
    (∀ w ∈ segment ℝ x (detour x y), r ≤ ‖w‖ ∧ ‖w‖ ≤ ‖x‖+‖x-y‖) ∧
    ∀ w ∈ segment ℝ y (detour x y), r ≤ ‖w‖ ∧ ‖w‖ ≤ ‖x‖+‖x-y‖ := by
  have y0 : 0 < ‖y‖ := hr.trans_le hy
  have s0 : 0 ≤ ‖x-y‖/‖y‖ := by positivity
  have ns : ‖(‖x-y‖/‖y‖) • y‖ = ‖x-y‖ := by
    rw [norm_smul,Real.norm_of_nonneg s0,div_mul_cancel₀ _ y0.ne']
  have hxy : 0 ≤ ⟪x,y⟫ := by
    have e := norm_sub_sq_real x y
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h₂ := pow_le_pow_left₀ hr.le hx 2
    have h₃ := sq_nonneg ‖y‖
    linarith
  have e₁ : detour x y-x = (‖x-y‖/‖y‖) • y := add_sub_cancel_left _ _
  have nz : ‖detour x y‖ ≤ ‖x‖+‖x-y‖ := (norm_add_le _ _).trans (by rw [ns])
  have ball {u : V} (hu : ‖u‖ ≤ ‖x‖+‖x-y‖) {w : V} (hw : w ∈ segment ℝ u (detour x y)) :
      ‖w‖ ≤ ‖x‖+‖x-y‖ :=
    mem_closedBall_zero_iff.mp ((convex_closedBall (0:V) _).segment_subset
      (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr nz) hw)
  have hyx : ‖y‖ ≤ ‖x‖+‖x-y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  refine ⟨by rw [norm_sub_rev,e₁,ns],?_,fun w hw => ⟨hx.trans (segment_outside ?_ hw),ball (by
    linarith [norm_nonneg (x-y)]) hw⟩,fun w hw => ⟨hy.trans (segment_outside ?_ hw),ball hyx hw⟩⟩
  · have e : detour x y-y = (x-y)+(‖x-y‖/‖y‖) • y := by unfold detour; abel
    rw [e]
    exact (norm_add_le _ _).trans (by rw [ns]; linarith)
  · rw [e₁,real_inner_smul_right]
    exact mul_nonneg s0 hxy
  · have e : detour x y-y = (x-y)+(‖x-y‖/‖y‖) • y := by unfold detour; abel
    rw [e,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have h₁ := (abs_le.mp (abs_real_inner_le_norm y (x-y))).1
    have h₂ : ‖x-y‖/‖y‖*‖y‖^2 = ‖y‖*‖x-y‖ := by field_simp
    linarith

end SteklovLean.Realization.Embedding
