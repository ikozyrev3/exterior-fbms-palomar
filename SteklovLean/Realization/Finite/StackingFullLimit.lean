module

public import SteklovLean.Realization.Finite.StackingHeightLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Explicit limiting radial/waist coordinates, computed from original fields. -/
def stackingCanonicalLimitHeight (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (x : StackingFinitePhases n m) : StackingHeightVariables n m :=
  (stackingFiniteHeightEquiv n m).symm (-stackingHeightLimitConstant n m v rho x)

theorem stackingCanonicalLimitHeight_solves (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (x : StackingFinitePhases n m) :
    stackingNormalizedHeightRows n m v rho (0,(x,stackingCanonicalLimitHeight n m v rho x)) = 0 := by
  rw [stackingNormalizedHeightRows_zero]
  change stackingFiniteHeightEquiv n m
    ((stackingFiniteHeightEquiv n m).symm (-stackingHeightLimitConstant n m v rho x)) + _ = 0
  rw [ContinuousLinearEquiv.apply_symm_apply,neg_add_cancel]

/-- The full actual limiting map is triangular, with its exact geometric constant. -/
theorem stackingFullMatchingMap_zero_parameter (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hv : v 0 = stackingFirstPolygon (n 0+1)) (q : ℝ)
    (f x : StackingFinitePhases n m) (Y : StackingHeightVariables n m) :
    stackingFullMatchingMap n m v q f (0,(x,Y)) =
      (stackingFiniteRatioForce n m v (q,x) - stackingFiniteScaledForcing n m (q,f),
       stackingFiniteHeightEquiv n m Y + stackingHeightLimitConstant n m v (fun r => q^(r-1)) x) := by
  apply Prod.ext
  · exact stackingFullMatchingMap_force_zero_parameter n m v hv q f x Y
  · exact stackingNormalizedHeightRows_zero n m v _ x Y

theorem stackingFullMatchingMap_canonical_zero_iff (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hv : v 0 = stackingFirstPolygon (n 0+1)) (q : ℝ)
    (f x : StackingFinitePhases n m) :
    stackingFullMatchingMap n m v q f
      (0,(x,stackingCanonicalLimitHeight n m v (fun r => q^(r-1)) x)) = 0 ↔
      stackingFiniteRatioForce n m v (q,x) = stackingFiniteScaledForcing n m (q,f) := by
  have hh := stackingCanonicalLimitHeight_solves n m v (fun r => q^(r-1)) x
  have hf := stackingFullMatchingMap_force_zero_parameter n m v hv q f x
    (stackingCanonicalLimitHeight n m v (fun r => q^(r-1)) x)
  constructor
  · intro h
    have hfst := congrArg Prod.fst h
    rw [hf] at hfst
    exact sub_eq_zero.mp hfst
  · intro h
    apply Prod.ext
    · rw [hf,h,sub_self]
      rfl
    · exact hh


/-- Inverse of the source triangular derivative for any phase-to-height
cross block; the phase and height diagonal inverses are already explicit. -/
def stackingFullTriangularEquiv (n : ℕ → ℕ) (m : ℕ)
    (e : StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m)
    (B : StackingFinitePhases n m →L[ℝ] ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)) :
    (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
      (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)) :=
  (e.toLinearEquiv.skewProd (stackingFiniteHeightEquiv n m).toLinearEquiv
    B.toLinearMap).toContinuousLinearEquiv


end SteklovLean.Realization.Finite
