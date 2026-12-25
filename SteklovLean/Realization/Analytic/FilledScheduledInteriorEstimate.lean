module

public import SteklovLean.Realization.Analytic.FilledInteriorLocalForcing
public import SteklovLean.Realization.Analytic.FilledQuantitativeInteriorSchauder

@[expose] public section

/-! The actual scheduled interior local estimates with one fixed compact source.
Every radial parameter is supplied by the proved concrete schedule. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledScheduled_interior_estimate {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    ∃ D : ℝ, 0<D ∧ ∀ {a s A ρ : ℝ} (hs : a+2≤s)
      (hρ : 0<ρ) (hρ1 : ρ≤1) (U : FilledC2HolderJet a α),
      0≤A →
      (∀ p : FilledCylinder a, p.1.val∈Icc (s-2) (s+3) → |values (U.val 0) p|≤A) → ∀ n : ℕ,
      ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le n) U‖≤
        (98304*D*filledIntervalCutoffProfileBound*(8 : ℝ)^n*ρ^(1-(α : ℝ)))*
          ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le (n+1)) U‖+
        D*((2048*filledIntervalCutoffProfileBound*(8 : ℝ)^n)*
            ‖filledInteriorLocalSource s hα1.le (filledJetJacobiSource hα1.le U)‖+
          (1+122880*filledIntervalCutoffProfileBound*(8 : ℝ)^n/ρ^2)*A) := by
  obtain ⟨D,hD,hbound⟩ := filledNested_interior_quantitative_schauder hα hα1
  refine ⟨D,hD,?_⟩
  intro a s A ρ hs hρ hρ1 U hA hv n
  have hk := filledBoundaryCutoffInverseWidth_one_le n
  have hκ : 0≤filledBoundaryCutoffInverseWidth (n+1) :=
    (by norm_num : (0 : ℝ)≤1).trans (filledBoundaryCutoffInverseWidth_one_le (n+1))
  have hnested := filledBoundaryCutoff_nested s n
  have hgaps := filledBoundaryCutoff_gaps s n
  have ha := filledInteriorCutoff_boundary_gap hs n
  have hstep := hbound hk hρ hρ1 hκ
    (filledBoundaryCutoff_ordered s n) (filledBoundaryCutoff_ordered s (n+1)) ha.1 ha.2
    hnested.1 hnested.2
    (by rw [hgaps.1]; norm_num) (by rw [hgaps.2]; norm_num)
    (by norm_num : (0 : ℝ)<1/4) (filledBoundaryCutoff_outer_support_gap n)
    U hA (fun p hp => hv p (filledBoundaryCutoff_outer_strip s n hp))
  have hsource := norm_filledInteriorScheduledSource_le s hα1.le (filledJetJacobiSource hα1.le U) n
  have hsource' := mul_le_mul_of_nonneg_left hsource hD.le
  change ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le n) U‖≤
    (192*D*(filledBoundaryCutoffInverseWidth n)^3*filledIntervalCutoffProfileBound*ρ^(1-(α : ℝ)))*
      ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le (n+1)) U‖+
    D*(‖sourceProduct ((filledInteriorScheduledCutoff a s hα1.le n).val 0)
      (filledJetJacobiSource hα1.le U)‖+
      (1+240*(filledBoundaryCutoffInverseWidth n)^3*filledIntervalCutoffProfileBound/ρ^2)*A) at hstep
  rw [filledBoundaryCutoffInverseWidth_cube] at hstep
  calc
    _ ≤ (192*D*(512*(8 : ℝ)^n)*filledIntervalCutoffProfileBound*ρ^(1-(α : ℝ)))*
        ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le (n+1)) U‖+
      D*((2048*filledIntervalCutoffProfileBound*‖filledInteriorLocalSource s hα1.le
        (filledJetJacobiSource hα1.le U)‖)*(8 : ℝ)^n+
        (1+240*(512*(8 : ℝ)^n)*filledIntervalCutoffProfileBound/ρ^2)*A) := by
      have hs := mul_le_mul_of_nonneg_left hsource hD.le
      nlinarith only [hstep,hs]
    _ = _ := by ring

end Steklov.Realization.Analytic
