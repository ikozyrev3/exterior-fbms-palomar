module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Contractive averaging of a genuine linear isometric involution. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def involutionAverageCLM (R : E →L[ℝ] E) : E →L[ℝ] E :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ E+R)

theorem involutionAverageCLM_invariant (R : E →L[ℝ] E)
    (hR : ∀ u, R (R u) = u) (u : E) : R (involutionAverageCLM R u) = involutionAverageCLM R u := by
  change R ((1/2 : ℝ) • (u+R u)) = (1/2 : ℝ) • (u+R u)
  rw [map_smul,map_add,hR]
  congr 1
  exact add_comm _ _


theorem norm_involutionAverageCLM_apply_le (R : E →L[ℝ] E) (hR : ∀ u, ‖R u‖ = ‖u‖) (u : E) :
    ‖involutionAverageCLM R u‖ ≤ ‖u‖ := by
  change ‖(1/2 : ℝ) • (u+R u)‖ ≤ ‖u‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have h := norm_add_le u (R u)
  rw [hR] at h
  linarith

theorem involutionAverageCLM_commute (A : E →L[ℝ] F) (R : E →L[ℝ] E) (T : F →L[ℝ] F)
    (h : ∀ u, A (R u) = T (A u)) (u : E) :
    A (involutionAverageCLM R u) = involutionAverageCLM T (A u) := by
  change A ((1/2 : ℝ) • (u+R u)) = (1/2 : ℝ) • (A u+T (A u))
  rw [map_smul,map_add,h]

end Steklov.Realization.Analytic.Holder
