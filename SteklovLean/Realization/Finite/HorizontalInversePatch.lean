module

public import SteklovLean.Realization.Finite.GraphChangeLocalInverse
public import SteklovLean.Realization.Finite.GraphChangeSmoothInverse
public import SteklovLean.Realization.Finite.HorizontalTargetBall

@[expose] public section

/-! Target subpatches of an actual horizontal change. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function
open scoped NNReal ContDiff
namespace SteklovLean.Realization.Finite


/-- Smooth local inverses agree with the chosen inverse on a larger
injective open source. A covered ball therefore inherits smoothness. -/
theorem displacement_inverse_patch_smooth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d : E → E) (p : E) {R : ℝ} (hR : 0 < R)
    {q : ℝ≥0} (hq : q < 1) (hl : LipschitzOnWith q d (Metric.closedBall p R))
    {S : Set E} (hS : IsOpen S) (hsub : Metric.closedBall p R ⊆ S)
    (hi : InjOn (fun x => x+d x) S)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hd : ∀ x ∈ S, ContDiffAt ℝ n d x)
    {Q : ℝ≥0} (hQ : Q < 1)
    (hLip : LipschitzOnWith Q d S) :
    ∀ y ∈ Metric.ball (p+d p) ((1-(q:ℝ))*R),
      ContDiffAt ℝ n (invFunOn (fun x => x+d x) S) y := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := displacement_target_ball d p hR hq hl hy
  have hxS := hsub hx
  have he : invFunOn (fun z => z+d z) S y = x := by
    rw [← hxy]
    exact hi.leftInvOn_invFunOn hxS
  have hsm : ∀ z ∈ S, ∀ w ∈ S, ‖d z-d w‖ ≤ (Q:ℝ)*‖z-w‖ := by
    intro z hz w hw
    simpa only [dist_eq_norm] using hLip.dist_le_mul z hz w hw
  have hloc : ∀ z ∈ S, ∃ e : OpenPartialHomeomorph E E,
      z ∈ e.source ∧ (e : E → E) = (fun w => w+d w) ∧
        ContDiffAt ℝ n e.symm (z+d z) := by
    intro z hz
    exact exists_local_chart_of_small_displacement d S hS z hz hn (hd z hz)
      Q.coe_nonneg (by exact_mod_cast hQ) hsm
  have hh := smooth_inverse_of_local_inverse hS (fun z => z+d z) hi
    (fun z hz => by obtain ⟨e,he,heq,hc⟩ := hloc z hz; exact ⟨e,he,heq,hc⟩) x hxS
  rw [← hxy]
  exact hh

end SteklovLean.Realization.Finite


