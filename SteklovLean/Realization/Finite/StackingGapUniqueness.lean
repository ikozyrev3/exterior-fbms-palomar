module

public import SteklovLean.Realization.Finite.StackingGapPotential

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

/-- The genuine source force is strictly decreasing throughout any gap
with consistent real phase lifts. No monotonicity is assumed. -/
theorem stackingGapForce_strictAntiOn {I : Type*} [Fintype I] [Nonempty I]
    (v : I → ℝ) (a b : ℝ)
    (hgap : ∀ t ∈ Ioo a b, ∀ j, t-v j ∈ Ioo 0 (2*Real.pi)) :
    StrictAntiOn (stackingGapForce v) (Ioo a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo a b)
  · intro t ht
    exact (stackingGapForce_hasDerivAt_neg v t (hgap t ht)).1.continuousAt.continuousWithinAt
  · intro t ht
    have hh := stackingGapForce_hasDerivAt_neg v t (hgap t (interior_subset ht))
    rw [hh.1.deriv]
    exact hh.2


end SteklovLean.Realization.Finite


