module

public import SteklovLean.Realization.Analytic.FilledDoublingInverseCLM
public import SteklovLean.Realization.Analytic.FilledPeriodizedCylinderCorrection

@[expose] public section

/-! The periodized correction can be returned as the actual bounded linear
inverse of its weighted cylindrical source, retaining EVERY property of
the previous periodized-correction theorem, including the CLOSED equation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f35b74cb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_filledPeriodizedCylinderCorrection_canonical_inverse {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    ∃ G : FilledCylinderSource (filledDoublingA d) α,
      (∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p) ∧
      HasCompactSupport (fun p => values G p) ∧
      let Z := filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G
      (∀ p, filledWeightedEndJacobi δ Z.1 Z.2 p=filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p) ∧
      (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ Z.1 Z.2 θ=0) ∧
      (∀ p, |Real.exp (δ*p.1.val)*(filledWeightedEndValue δ Z.1 Z.2 p-Z.1)|≤‖Z.2.val 0‖) ∧
      |Z.1|+‖Z.2‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖values G‖+(nnHolderNorm α (values G) : ℝ)) := by
  obtain ⟨G,C,U,hG,hcompact,hP,hRobin,htail,hN⟩ :=
    exists_filledPeriodizedCylinderCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 q hq
  have he := filledPeriodizedCorrection_eq_filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 t0 θ0 q G C U hG hP hRobin
  have hC := congrArg Prod.fst he
  have hU := congrArg Prod.snd he
  refine ⟨G,hG,hcompact,?_⟩
  dsimp only
  simpa only [← hC,← hU] using (show
    (∀ p, filledWeightedEndJacobi δ C U p=filledNativeToCylinderFactor d p.1.val*filledPhysicalPeriodizedForcing t0 θ0 q p) ∧
    (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0) ∧
    (∀ p, |Real.exp (δ*p.1.val)*(filledWeightedEndValue δ C U p-C)|≤‖U.val 0‖) ∧
    |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*(‖values G‖+(nnHolderNorm α (values G) : ℝ)) from
    ⟨hP,hRobin,htail,hN⟩)

end Steklov.Realization.Analytic
