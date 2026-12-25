module

public import SteklovLean.Realization.Analytic.FilledCylinderPaperFullInverse
public import SteklovLean.Realization.Analytic.FilledCylinderPaperRangeReadings
public import SteklovLean.Realization.Analytic.FilledPeriodizedCylinderForcing

@[expose] public section

/-! Actual cylindrical inverse applied to the correctly transformed compact
periodized residual. The critical pole and source norm remain explicit. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem exists_filledPeriodizedCylinderCorrection {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    ∃ (G : Source (FilledCylinder (filledDoublingA d)) α) (C : ℝ)
      (U : FilledC2HolderJet (filledDoublingA d) α),
      (∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p) ∧
      HasCompactSupport (fun p ↦ values G p) ∧
      (∀ p, filledWeightedEndJacobi δ C U p=filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p) ∧
      (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0) ∧
      (∀ p, |Real.exp (δ*p.1.val)*(filledWeightedEndValue δ C U p-C)|≤‖U.val 0‖) ∧
      |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖values G‖+(nnHolderNorm α (values G) : ℝ)) := by
  obtain ⟨G,hG,hcompact⟩ := exists_filledPeriodizedCylinderForcingSource (δ := δ) hd0.le hd hα1.le t0 θ0 q hq
  let Q : FilledCylinder (filledDoublingA d) → ℝ := fun p ↦
    filledNativeToCylinderFactor d p.1.val*filledPhysicalPeriodizedForcing t0 θ0 q p
  have hweight (p) : values G p=Real.exp (δ*p.1.val)*Q p := by
    rw [hG p]
    dsimp only [Q]
    ring
  have hc := filledDoublingC_pos hd
  have hc1 : filledDoublingC d<1 := lt_of_le_of_lt (filledDoublingC_upper hd0.le) (by norm_num)
  have hcrit : 1-2*(filledDoublingC d)^2=d := (filledDoubling_critical_relation hd).symm
  have hcrit0 : 1-2*(filledDoublingC d)^2≠0 := by rw [hcrit]; exact hd0.ne'
  obtain ⟨C,U,hP,hR,_,_,hN,_⟩ := exists_paperFilled_full_classical_Holder_inverse
    hα hα1 hc hc1 hcrit0 hδ hδ1 Q (values G) (source_values_memHolder G) hweight
  have hn := (hN (filledDoublingC_lower hd) (filledDoublingC_upper hd0.le)).1
  rw [hcrit] at hn
  exact ⟨G,C,U,hG,hcompact,hP,hR,filledWeightedEndValue_weighted_residual_bound U,hn⟩

end Steklov.Realization.Analytic
