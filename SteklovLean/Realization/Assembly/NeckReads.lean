module

public import SteklovLean.Realization.Assembly.PieceHeight
public import SteklovLean.Realization.Nonlinear.ClosedJetExtension
public import SteklovLean.Realization.Nonlinear.SurfaceFreeBoundary

@[expose] public section

/-! **The height of `X_M` on the surface, at the points of the necks.** `ReadsHeight` for the closed necks away from the cuts: `C²`, the gradient measured on the surface is at most `2 ‖U‖ / r`, where `r` is the lower bound of the chart, and the Neumann condition holds on the sphere. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_c3d435e2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The angular derivative of an even height vanishes at the edges of the half neck. -/
theorem heightJet_angular_edge {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : neckAngularInvariantJetSubmodule hS α) {q : Pl} (hq : |q.2| = Real.pi / 2) : Jets.heightJet hS U.val 2 q = 0 := by
  have h := (mem_neckAngularInvariantJetSubmodule_iff hS α U.val).mp U.property
  have e : neckC2CoordinateLinear S α 2 (neckC2AngularReflectionCLM hS α U.val).val = -(neckAngularReflectionCLM S α (neckC2CoordinateLinear S α 2 U.val.val)) := rfl
  rw [h] at e
  have k : Jets.heightJet hS U.val 2 q = -Holder.values (neckC2CoordinateLinear S α 2 U.val.val) (neckAngularReflectionPoint S (projIcc (-S) S (by linarith) q.1, (q.2 : AddCircle (2 * Real.pi)))) :=
    congrArg (fun F => Holder.values F (projIcc (-S) S (by linarith) q.1, (q.2 : AddCircle (2 * Real.pi)))) e
  have fix : neckAngularReflectionPoint S (projIcc (-S) S (by linarith) q.1, (q.2 : AddCircle (2 * Real.pi))) = (projIcc (-S) S (by linarith) q.1, (q.2 : AddCircle (2 * Real.pi))) := by
    refine Prod.ext rfl ?_
    change ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) - (q.2 : AddCircle (2 * Real.pi)) = q.2
    rw [← AddCircle.coe_sub]
    rcases (abs_eq (by positivity)).mp hq with e | e
    · rw [e]; congr 1; ring
    · rw [e, show Real.pi - -(Real.pi / 2) = -(Real.pi / 2) + 2 * Real.pi by ring, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [fix] at k
  change Jets.heightJet hS U.val 2 q = -Jets.heightJet hS U.val 2 q at k
  linarith


theorem heightJet_slope {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (q v : Pl) : |realCoordinateDifferential (Jets.heightJet hS U 1 q) (Jets.heightJet hS U 2 q) v| ≤ 2 * ‖U‖ * ‖v‖ := by
  have b (m : Fin 6) : |Jets.heightJet hS U m q| ≤ ‖U‖ := (Jets.heightJet_HB hS U m univ).1 q trivial
  rw [realCoordinateDifferential_apply]
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  calc _ ≤ |Jets.heightJet hS U 1 q * v.1| + |Jets.heightJet hS U 2 q * v.2| := abs_add_le _ _
    _ ≤ ‖U‖ * ‖v‖ + ‖U‖ * ‖v‖ := by rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul (b 1) h1 (abs_nonneg _) (norm_nonneg _)) (mul_le_mul (b 2) h2 (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- **The points of a neck**, for a domain `D` in the closed neck; `ε` is the sign of the normal of the neck. -/
theorem neck_reads {M : Set ExteriorAmbient} {w : ExteriorAmbient → ℝ} {N : Pl → ExteriorAmbient} {S r ε : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (hε : |ε| = 1) {D : Set Pl} (sub : D ⊆ {q | |q.1| ≤ S}) (ww : ∀ q ∈ D, w (N q) = ε * Jets.heightJet hS.le U 0 q)
    {q : Pl} (ch : EdgeChart M D (0, 1) r N q) (hr : 0 < r) (ud : UniqueDiffWithinAt ℝ D q) (cov : 𝓝[M] (N q) ≤ map N (𝓝[D] q)) (nm : ‖N q‖ = 1 → Jets.heightJet hS.le U 2 q = 0) : ReadsHeight M w D N (2 * ‖U‖ / r) (0, 1) q := by
  have d : HasFDerivWithinAt (fun q => ε * Jets.heightJet hS.le U 0 q) (ε • realCoordinateDifferential (Jets.heightJet hS.le U 1 q) (Jets.heightJet hS.le U 2 q)) D q := ((heightJet_gradient_closed hS U (sub ch.mem)).mono sub).const_mul ε
  refine .of_covers ch hr ud cov (eventually_mem_nhdsWithin.mono ww) (contDiffWithinAt_const.mul ((heightJet_contDiffOn_closed hS U q (sub ch.mem)).mono sub)) (grad_of_lower ch hr ud (fun v => ?_) (by positivity)) fun n => ?_
  · rw [d.fderivWithin ud, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, hε, one_mul]
    exact heightJet_slope hS.le U q v
  · rw [d.fderivWithin ud, ContinuousLinearMap.smul_apply, realCoordinateDifferential_apply, nm n]
    simp


end Steklov.Realization.Nonlinear
