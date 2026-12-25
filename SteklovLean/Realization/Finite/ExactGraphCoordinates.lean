module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Realization.Finite.ArticleGraphChangeCore
public import SteklovLean.Realization.Finite.ArticleGraphChangeReparam
public import SteklovLean.Realization.Finite.HorizontalTargetBall

@[expose] public section

/-! Actual graph coordinates after the horizontal inverse. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped NNReal
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The vertical discrepancy of the exact point is the residual read
through the actual horizontal inverse. -/
theorem exactGraph_actual_mismatch
    (b u : Plane → ℝ) (g : Plane → Plane) (z : Plane → Plane × ℝ)
    {S : Set Plane} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall 0 R ⊆ S)
    {d : Plane → Plane}
    (hd : ∀ x ∈ S, d x = (z x).1-x)
    (hl : LipschitzOnWith (1/2 : ℝ≥0) d S) :
    let p := invFunOn (fun x => x+d x) S
    ∀ y ∈ Metric.ball (d 0) (R/2),
      (z (p y)).1 = y ∧
      (z (p y)).2 - b y - u y =
        b (p y) + (articleGraphChangeFirstVariation (g (p y)) (u (p y))).2 +
          (z (p y) - (p y,b (p y)) -
            articleGraphChangeFirstVariation (g (p y)) (u (p y))).2 -
          b (p y+d (p y)) - u (p y+d (p y)) := by
  dsimp only
  have hsub := displacement_target_ball d (0:Plane) hR
    (by norm_num : (1/2:ℝ≥0) < 1) (hl.mono hball)
  have hsub' : Metric.ball (d 0) (R/2) ⊆ (fun x => x+d x) '' S := by
    have he : (1-(↑(1/2 : ℝ≥0) : ℝ))*R = R/2 := by norm_num; ring
    simpa only [zero_add, he] using hsub.trans (image_mono hball)
  intro y hy
  let p := invFunOn (fun x => x+d x) S
  have hp : p y ∈ S := invFunOn_mem (hsub' hy)
  have heq : p y + d (p y) = y := invFunOn_eq (hsub' hy)
  have hz : (z (p y)).1 = y := by
    calc
      _ = p y + d (p y) := by rw [hd _ hp]; abel
      _ = y := heq
  refine ⟨hz,?_⟩
  change (z (p y)).2 - b y - u y = b (p y) +
    (articleGraphChangeFirstVariation (g (p y)) (u (p y))).2 +
    ((z (p y)).2 - b (p y) - (articleGraphChangeFirstVariation (g (p y)) (u (p y))).2) -
    b (p y+d (p y)) - u (p y+d (p y))
  rw [heq]
  ring


/-- The horizontal displacement defined by the linear term and the
coordinate remainder equals the displacement of the actual point. -/
theorem exactGraph_displacement_eq
    (b u : Plane → ℝ) (g : Plane → Plane) (z : Plane → Plane × ℝ) (x : Plane) :
    articleGraphChangeHorizontalShift (g x) (u x) +
      (z x - (x,b x) - articleGraphChangeFirstVariation (g x) (u x)).1 =
        (z x).1 - x := by
  change (articleGraphChangeFirstVariation (g x) (u x)).1 +
    ((z x).1 - x - (articleGraphChangeFirstVariation (g x) (u x)).1) = _
  abel


end SteklovLean.Realization.Finite


