module

public import SteklovLean.Realization.Finite.StackingForceNormalization

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual native centres depend only on phases, not on radial/waist unknowns. -/
theorem stackingPhysicalAngle_height_independent (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : StackingFinitePhases n m) (Y : StackingHeightVariables n m) :
    stackingPhysicalAngle n m v (0,(x,Y)) = stackingPhysicalAngle n m v (0,(x,0)) := by
  funext r k
  unfold stackingPhysicalAngle stackingHeightChartAngle stackingNormalizedHeightEmbedding
  split_ifs <;> simp only [Prod.fst,Prod.snd]
  split_ifs <;> rfl

/-- Geometric constant term of the limiting height system, evaluated on
original regular fields and fixed source waists. -/
def stackingHeightLimitConstant (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (x : StackingFinitePhases n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  stackingHeightKernelValue (m+2) (stackingHeightSourceCount n)
    (stackingPhysicalAngle n m v (0,(x,0))) (fun r _ => rho r) (i.val+1) j / rho (i.val+1) -
    Real.log (2*(4/5:ℝ)/rho (i.val+1))

/-- Exact limiting height map on the original zero-mean waist space. -/
theorem stackingNormalizedHeightRows_zero (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (x : StackingFinitePhases n m) (Y : StackingHeightVariables n m) :
    stackingNormalizedHeightRows n m v rho (0,(x,Y)) =
      stackingFiniteHeightEquiv n m Y + stackingHeightLimitConstant n m v rho x := by
  funext i j
  have hh : ((stackingNormalizedHeightEmbedding n m v (0,(x,Y))).2
      ⟨i.val+1,by omega⟩).1 = (Y i).1 := by
    have hi : i.val+1 < m+2 := by have := i.isLt; omega
    have hp : (0 : Fin (m+3)) < ⟨i.val+1,by omega⟩ := by change 0 < i.val+1; omega
    simp [stackingNormalizedHeightEmbedding,hi,hp]
  unfold stackingNormalizedHeightRows stackingFiniteHeightRow
  rw [hh]
  change stackingHeightExtension (m+2) (stackingHeightSourceCount n)
    (stackingPhysicalAngle n m v (0,(x,Y))) rho
    (fun r k => stackingHeightChartXi (stackingHeightSourceCount n) (m+2) r k
      (stackingNormalizedHeightEmbedding n m v (0,(x,Y)))) (i.val+1) j 0 (Y i).1 = _
  rw [stackingHeightExtension_zero,stackingPhysicalXi_active,
    stackingPhysicalAngle_height_independent]
  change (Y i).1 - (Y i).2.val j + _ - _ =
    ((Y i).1 - (Y i).2.val j) + stackingHeightLimitConstant n m v rho x i j
  unfold stackingHeightLimitConstant
  ring


end SteklovLean.Realization.Finite
