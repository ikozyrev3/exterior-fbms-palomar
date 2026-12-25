module

public import SteklovLean.Realization.Finite.RegularPolygonDoublingData

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false


/-- The exact source mean-block matrix, ordered (varsigma, mean kappa, background). -/
def doublingMeanBlock (gamma b : ℕ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (v.1+(b : ℝ)/2*v.2.1+2*realizationCriticalParameter 0*v.2.2,
    realizationCriticalParameter 0*v.1+
      ((b : ℝ)*realizationCriticalParameter 0/2-doublingSourceGamma gamma b)*v.2.1+v.2.2,
    -v.2.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' a v := by ext <;> simp <;> ring


/-- Source mean block has zero kernel for EVERY allowed count, including gamma=1. -/
theorem doublingMeanBlock_kernel_zero (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : ℝ × ℝ × ℝ) (hv : doublingMeanBlock gamma b v = 0) : v = 0 := by
  have h1 := congrArg (fun x : ℝ × ℝ × ℝ => x.1) hv
  have h2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hv
  have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hv
  simp [doublingMeanBlock] at h1 h2 h3
  have hb : v.2.2 = 0 := by linarith
  have hk : v.2.1 = 0 := by
    have he : doublingSourceGamma gamma b*v.2.1 = 0 := by
      linear_combination realizationCriticalParameter 0*h1-h2-
        (2*realizationCriticalParameter 0^2-1)*hb
    exact (mul_eq_zero.mp he).resolve_left (doublingSourceGamma_pos gamma b).ne'
  have hs : v.1 = 0 := by rw [hb, hk] at h1; simpa using h1
  exact Prod.ext hs (Prod.ext hk hb)


end SteklovLean.Realization.Finite


