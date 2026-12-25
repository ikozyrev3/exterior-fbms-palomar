module

public import SteklovLean.Realization.Analytic.FilledCylinderLowModes
public import SteklovLean.Realization.Analytic.FilledFirstAngularC2Jet
public import SteklovLean.Realization.Analytic.FilledFirstPositiveClassicalNorm
public import SteklovLean.Realization.Analytic.FilledZeroCompleteC2Jet

@[expose] public section

/-! Actual first angular Green modes in the complete weighted C2 Holder
carrier for every positive c, with explicit c-dependent norm control. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Set Holder Neck

theorem exists_filledCylinderFirst_positive_classical_norm_data {a c δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (ha : 0≤a)
    (hw : zeroField a=c) (hδ : 0≤δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (sine : Bool) :
    ∃ f0 f1 f2 : Ici a →ᵇ ℝ,
      (∀ t, f0 t=filledFirstWeightedValue c δ a (filledCylinderModeSource hα δ f sine 1) t.val) ∧
      (∀ t, f1 t=filledFirstWeightedJetFirst c δ a (filledCylinderModeSource hα δ f sine 1) t.val) ∧
      (∀ t, f2 t=filledFirstWeightedJetSecond c δ a (filledCylinderModeSource hα δ f sine 1) t.val) ∧
      MemHolder α f2 ∧
      ‖f0‖+‖f1‖+‖f2‖+(nnHolderNorm α f2 : ℝ)≤(90+220*filledFirstPositiveSizeConstant c δ)*‖f‖ := by
  obtain ⟨f0,f1,f2,hv0,hv1,hv2,hh,hn⟩ := exists_filledFirst_positive_halfLine_source_norm_data
    hc ha hw hδ hδ1 hα hα1 (filledCylinderCoefficientSource hα f sine 1)
  refine ⟨f0,f1,f2,hv0,hv1,hv2,hh,?_⟩
  have hv : ‖values (filledCylinderCoefficientSource hα f sine 1)‖≤2*‖f‖ :=
    (norm_fst_le (filledCylinderCoefficientSource hα f sine 1).val).trans
      (norm_filledCylinderCoefficientSource_le hα f sine 1)
  have hq : ‖quotient (filledCylinderCoefficientSource hα f sine 1)‖≤2*‖f‖ :=
    (norm_snd_le (filledCylinderCoefficientSource hα f sine 1).val).trans
      (norm_filledCylinderCoefficientSource_le hα f sine 1)
  have hC : 0≤44+110*filledFirstPositiveSizeConstant c δ := by positivity [filledFirstPositiveSizeConstant_nonneg hc hδ1]
  have hm := mul_le_mul_of_nonneg_left hv hC
  nlinarith only [hn,hq,hm]

def positiveScalarSourceOfHolder {a : ℝ} {α H : ℝ≥0}
    (f : Ici a →ᵇ ℝ) (hh : HolderWith H α f) : Source (Ici a) α :=
  ofBounded f H (fun x y => by simpa only [Real.dist_eq] using! hh.dist_le x y)

theorem norm_positiveScalarSourceOfHolder_le {a : ℝ} {α H : ℝ≥0}
    (f : Ici a →ᵇ ℝ) (hh : HolderWith H α f) :
    ‖positiveScalarSourceOfHolder f hh‖≤max ‖f‖ (H : ℝ) := norm_ofBounded_le _ H.coe_nonneg _

theorem exists_filledCylinderFirst_positive_complete_C2_jet {a c δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (ha : 0≤a)
    (hw : zeroField a=c) (hδ : 0≤δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (sine : Bool) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=
        Real.exp (δ*p.1.val)*filledCylinderFirstMode hα c δ f sine p.1.val*
          filledCircleWeight sine 1 p.2) ∧
      ‖U‖≤6*((90+220*filledFirstPositiveSizeConstant c δ)*‖f‖) := by
  obtain ⟨f0,f1,f2,hv0,hv1,hv2,hh,hn⟩ :=
    exists_filledCylinderFirst_positive_classical_norm_data hα hα1 hc ha hw hδ hδ1 f sine
  let B := (90+220*filledFirstPositiveSizeConstant c δ)*‖f‖
  have hB : 0≤B := by dsimp [B]; positivity [filledFirstPositiveSizeConstant_nonneg hc hδ1]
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
  let V := positiveScalarSourceOfHolder f0 (scalar_derivative_holder hB hα1 f0 f1 _ _ hv0 hv1 dv h0 h1)
  let R := positiveScalarSourceOfHolder f1 (scalar_derivative_holder hB hα1 f1 f2 _ _ hv1 hv2 dr h1 h2)
  let RR := positiveScalarSourceOfHolder f2 hh.holderWith
  let U := filledFirstAngularC2Jet hα1 sine V R RR _ _ _ hv0 hv1 hv2 dv dr
  refine ⟨U,?_,?_⟩
  · intro p
    exact filledFirstAngularC2Jet_value hα1 sine V R RR _ _ _ hv0 hv1 hv2 dv dr p
  · have hu : ‖U‖≤3*(2*B) := by
      apply norm_filledFirstAngularC2Jet_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity)
      · exact (norm_positiveScalarSourceOfHolder_le _ _).trans (max_le (h0.trans (by linarith)) le_rfl)
      · exact (norm_positiveScalarSourceOfHolder_le _ _).trans (max_le (h1.trans (by linarith)) le_rfl)
      · exact (norm_positiveScalarSourceOfHolder_le _ _).trans (max_le (h2.trans (by linarith)) (hH.trans (by linarith)))
    change ‖U‖≤6*B
    linarith

end Steklov.Realization.Analytic
