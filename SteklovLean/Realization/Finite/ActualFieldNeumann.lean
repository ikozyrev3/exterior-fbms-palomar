module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BoundaryRobinLimit
public import SteklovLean.Realization.Finite.InteriorBoundaryRobin

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite


end SteklovLean.Realization.Finite


namespace SteklovLean.Realization.Finite

/-- A finite linear combination of actual pole fields satisfies the
physical Robin condition on a boundary arc separated from its poles. -/
theorem finitePolePullbacks_hasDerivWithinAt_robin {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : I → InteriorCylinderPole c)
    (v : J → AddCircle (2*Real.pi)) (α : J → ℝ) (β : I → ℝ)
    (w : I → ℝ) (z : J → ℝ) (b θ : ℝ)
    (hsep : ∀ j, Complex.exp (((θ-α j : ℝ) : ℂ)*Complex.I) ≠ 1) :
    HasDerivWithinAt
      (fun t => b * upsilon c t +
        (∑ i, w i * interiorCylinderPolePullback c (p i) t (θ-β i)) +
        ∑ j, z j * boundaryCylinderPolePullback c (v j) t (θ-α j))
      (c * (b * upsilon c (Real.artanh c) +
        (∑ i, w i * interiorCylinderPolePullback c (p i) (Real.artanh c) (θ-β i)) +
        ∑ j, z j * boundaryCylinderPolePullback c (v j) (Real.artanh c) (θ-α j)))
      (Ici (Real.artanh c)) (Real.artanh c) := by
  classical
  have hc0 : 0 < c := by linarith
  have hu : HasDerivAt (upsilon c) (c * upsilon c (Real.artanh c)) (Real.artanh c) := by
    have hh := upsilon_derivative c (Real.artanh c)
    have hr := upsilon_robin hc0 hc1
    dsimp only [radialRobin] at hr
    rw [(upsilon_derivative c _).deriv] at hr
    have he : -criticality c * radialW (Real.artanh c) +
        (2*c-criticality c*(Real.artanh c-Real.artanh c)) *
          (1-radialW (Real.artanh c)^2) = c * upsilon c (Real.artanh c) := by linarith
    rw [he] at hh
    exact hh
  have hi := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    (interiorCylinderPolePullback_hasDerivWithinAt_robin hc0 hc1 (p i) (θ-β i)).const_mul (w i))
  have hj := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
    (boundaryCylinderPolePullback_hasDerivWithinAt_robin hc hc1 hd (v j) (hsep j)).const_mul (z j))
  have hh := ((hu.const_mul b).hasDerivWithinAt.add hi).add hj
  have he : b * (c * upsilon c (Real.artanh c)) +
        (∑ i, w i * (c * interiorCylinderPolePullback c (p i) (Real.artanh c) (θ-β i))) +
        (∑ j, z j * (c * boundaryCylinderPolePullback c (v j) (Real.artanh c) (θ-α j))) =
        c * (b * upsilon c (Real.artanh c) +
          (∑ i, w i * interiorCylinderPolePullback c (p i) (Real.artanh c) (θ-β i)) +
          ∑ j, z j * boundaryCylinderPolePullback c (v j) (Real.artanh c) (θ-α j)) := by
    simp only [mul_add, Finset.mul_sum]
    have hi' (i : I) : w i * (c * interiorCylinderPolePullback c (p i) (Real.artanh c) (θ-β i)) =
        c * (w i * interiorCylinderPolePullback c (p i) (Real.artanh c) (θ-β i)) := by ring
    have hj' (j : J) : z j * (c * boundaryCylinderPolePullback c (v j) (Real.artanh c) (θ-α j)) =
        c * (z j * boundaryCylinderPolePullback c (v j) (Real.artanh c) (θ-α j)) := by ring
    simp_rw [hi', hj']
    ring
  rw [he] at hh
  exact hh


end SteklovLean.Realization.Finite


