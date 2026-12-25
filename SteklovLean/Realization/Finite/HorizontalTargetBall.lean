module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! Actual target balls contained in the image of a small displacement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function
open scoped NNReal
namespace SteklovLean.Realization.Finite

/-- A small Lipschitz displacement on a closed ball covers a smaller ball
around the displaced center. -/
theorem displacement_target_ball
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d : E → E) (p : E) {R : ℝ} (hR : 0 < R)
    {q : ℝ≥0} (hq : q < 1)
    (hl : LipschitzOnWith q d (Metric.closedBall p R)) :
    Metric.ball (p+d p) ((1-(q:ℝ))*R) ⊆
      (fun x => x+d x) '' Metric.closedBall p R := by
  let S := Metric.closedBall p R
  have hp : p ∈ S := Metric.mem_closedBall_self hR.le
  letI : Nonempty S := ⟨⟨p,hp⟩⟩
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  intro y hy
  have hy' : dist y (p+d p) < (1-(q:ℝ))*R := Metric.mem_ball.mp hy
  let t : E → E := fun x => y-d x
  have ht : MapsTo t S S := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    have hh : dist (t x) p ≤ dist y (p+d p) + (q:ℝ)*R := by
      calc
        dist (t x) p ≤ dist (t x) (t p) + dist (t p) p := dist_triangle _ _ _
        _ ≤ (q:ℝ)*R + dist y (p+d p) := by
          have h1 : dist (t x) (t p) = dist (d x) (d p) := by
            simp only [t, dist_eq_norm]
            rw [show y-d x-(y-d p) = -(d x-d p) by abel, norm_neg]
          have h2 : dist (t p) p = dist y (p+d p) := by
            simp only [t, dist_eq_norm]
            congr 1
            abel
          rw [h1,h2]
          exact add_le_add_left ((hl.dist_le_mul x hx p hp).trans
            (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) q.coe_nonneg)) _
        _ = _ := add_comm _ _
    exact hh.trans (by linarith)
  let T : S → S := ht.restrict t S S
  have hT : ContractingWith q T := by
    refine ⟨hq,LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    change dist (y-d (x:E)) (y-d (z:E)) ≤ (q:ℝ)*dist (x:E) z
    rw [dist_eq_norm, show y-d (x:E)-(y-d (z:E)) = -(d x-d z) by abel,
      norm_neg, ← dist_eq_norm]
    exact hl.dist_le_mul x x.property z z.property
  let x : S := hT.fixedPoint T
  have hx := hT.fixedPoint_isFixedPt
  have hx' : y-d (x:E) = x := congrArg Subtype.val hx
  refine ⟨x,x.property,?_⟩
  change (x:E) + d x = y
  calc
    (x:E) + d x = (y-d x) + d x := congrArg (fun z => z+d x) hx'.symm
    _ = y := by abel

end SteklovLean.Realization.Finite


