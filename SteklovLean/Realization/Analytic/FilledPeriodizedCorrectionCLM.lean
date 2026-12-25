module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.CanonicalFilledPeriodizedCorrection
public import SteklovLean.Realization.Analytic.FilledPeriodizedForcingCLM

@[expose] public section

/-! The entire compact-source-to-correction construction is bounded linear.
The actual closed equation, Robin data and critical-pole norm are retained. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_bb98e20d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hδ : 0<δ) (hδ1 : δ<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ)

def filledPeriodizedCorrectionCLM : CompactFourSource α →L[ℝ]
    ℝ×FilledC2HolderJet (filledDoublingA d) α :=
  (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1).comp
    (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0)

local notation "G" => filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0
local notation "Z" => filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0

def filledPeriodizedCorrectionSpec (q : CompactFourSource α)
    (z : ℝ×FilledC2HolderJet (filledDoublingA d) α) : Prop :=
  (∀ p, filledWeightedEndJacobi δ z.1 z.2 p=filledNativeToCylinderFactor d p.1.val*
    filledPhysicalPeriodizedForcing t θ0 q.val p) ∧
  (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ z.1 z.2 θ=0) ∧
  (∀ p, |Real.exp (δ*p.1.val)*(filledWeightedEndValue δ z.1 z.2 p-z.1)|≤‖z.2.val 0‖) ∧
  |z.1|+‖z.2‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
    (‖values (G q)‖+(nnHolderNorm α (values (G q)) : ℝ))

theorem filledPeriodizedCorrectionCLM_spec (q : CompactFourSource α) :
    filledPeriodizedCorrectionSpec (δ := δ) hd0 hd hα1 t θ0 q (Z q) := by
  obtain ⟨g,hg,hcompact,hz⟩ := exists_filledPeriodizedCylinderCorrection_canonical_inverse
    hd0 hd hα hα1 hδ hδ1 t θ0 q.val q.property
  have he : g=G q := filledPeriodizedForcing_eq_CLM hd0.le hd hα1.le t θ0 q g hg
  subst g
  exact hz


end
end Steklov.Realization.Analytic
