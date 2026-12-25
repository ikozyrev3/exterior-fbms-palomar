module

public import SteklovLean.Realization.Analytic.FilledCylinderLowModes
public import SteklovLean.Realization.Analytic.FilledFirstAngularC2Jet
public import SteklovLean.Realization.Analytic.FilledZeroCompleteC2Jet

@[expose] public section

/-! Actual weighted first sine/cosine Green modes, with uniform complete
C2 Holder control on the closed end. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck Set

def scalarSourceOfHolder {a : ℝ} {α H : ℝ≥0}
    (f : Ici a →ᵇ ℝ) (hh : HolderWith H α f) : Source (Ici a) α :=
  ofBounded f H (fun x y => by simpa only [Real.dist_eq] using! hh.dist_le x y)

theorem norm_scalarSourceOfHolder_le {a : ℝ} {α H : ℝ≥0}
    (f : Ici a →ᵇ ℝ) (hh : HolderWith H α f) :
    ‖scalarSourceOfHolder f hh‖≤max ‖f‖ (H : ℝ) := norm_ofBounded_le _ H.coe_nonneg _

theorem exists_filledCylinderFirst_complete_C2_jet {a c δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (ha : 0≤a)
    (hw : zeroField a=c) (hδ : 0≤δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (sine : Bool) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=
        Real.exp (δ*p.1.val)*filledCylinderFirstMode hα c δ f sine p.1.val*
          filledCircleWeight sine 1 p.2) ∧
      ‖U‖≤6*((90+220*filledFirstSizeConstant δ)*‖f‖) := by
  obtain ⟨f0,f1,f2,hv0,hv1,hv2,hh,hn⟩ :=
    exists_filledCylinderFirst_classical_norm_data hα hα1 hc ha hw hδ hδ1 f sine
  let B := (90+220*filledFirstSizeConstant δ)*‖f‖
  have hB : 0≤B := by dsimp [B]; positivity [filledFirstSizeConstant_nonneg hδ1]
  change ‖f0‖+‖f1‖+‖f2‖+(nnHolderNorm α f2 : ℝ)≤B at hn
  have h0 : ‖f0‖≤B := by linarith only [hn,norm_nonneg f1,norm_nonneg f2,(nnHolderNorm α f2).coe_nonneg]
  have h1 : ‖f1‖≤B := by linarith only [hn,norm_nonneg f0,norm_nonneg f2,(nnHolderNorm α f2).coe_nonneg]
  have h2 : ‖f2‖≤B := by linarith only [hn,norm_nonneg f0,norm_nonneg f1,(nnHolderNorm α f2).coe_nonneg]
  have hH : (nnHolderNorm α f2 : ℝ)≤B := by linarith only [hn,norm_nonneg f0,norm_nonneg f1,norm_nonneg f2]
  have hq := continuous_filledCylinderModeSource hα δ f sine 1
  have hdecay := fun t (_ht : a≤t) => filledCylinderModeSource_decay hα δ f sine 1 t
  have hA : 0≤2*‖f‖ := by positivity
  have hden := (filledFirstDenominator_pos (by linarith : 0<c) hw).ne'
  have dv := fun t (ht : a≤t) => hasDerivWithinAt_filledFirstWeightedValue (c := c) hδ hA ht hq hdecay
  have dr := fun t (ht : a≤t) => hasDerivWithinAt_filledFirstWeightedJetFirst hden hδ hA ht hq hdecay
  let V := scalarSourceOfHolder f0 (scalar_derivative_holder hB hα1 f0 f1 _ _ hv0 hv1 dv h0 h1)
  let R := scalarSourceOfHolder f1 (scalar_derivative_holder hB hα1 f1 f2 _ _ hv1 hv2 dr h1 h2)
  let RR := scalarSourceOfHolder f2 hh.holderWith
  let U := filledFirstAngularC2Jet hα1 sine V R RR _ _ _ hv0 hv1 hv2 dv dr
  refine ⟨U,?_,?_⟩
  · intro p
    exact filledFirstAngularC2Jet_value hα1 sine V R RR _ _ _ hv0 hv1 hv2 dv dr p
  · have hu : ‖U‖≤3*(2*B) := by
      apply norm_filledFirstAngularC2Jet_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity)
      · exact (norm_scalarSourceOfHolder_le _ _).trans (max_le (h0.trans (by linarith)) le_rfl)
      · exact (norm_scalarSourceOfHolder_le _ _).trans (max_le (h1.trans (by linarith)) le_rfl)
      · exact (norm_scalarSourceOfHolder_le _ _).trans (max_le (h2.trans (by linarith)) (hH.trans (by linarith)))
    change ‖U‖≤6*B
    linarith
end Steklov.Realization.Analytic
