module

public import SteklovLean.Realization.Analytic.FilledCorrectionGlobalReflectedStripPatch
public import SteklovLean.Realization.Analytic.ReceivingFoldedPhysicalStripPatch
public import SteklovLean.Realization.Analytic.ReceivingHalfLiftTraceIdentity

@[expose] public section

/-! Complete source-to-receiving HALF trace estimate for SAME correction,
with explicit original-data budget, BOTH corners, and exact complete-lift
readings under support separation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_7001bed5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def receivingHalfTraceConclusion {d δ R S L m : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α) (hR1 : R≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d)
    (θ1 : ℝ) (hS : 0<S) (hSR : S≤R) : Prop :=
    let k1 := filledDoublingScale d t1.val
          let hk1 := filledDoublingScale_pos hd0.le hd t1.property
          let hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t1.property)
          let V := filledNativeHalfCutValueErrorJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin
            hk1 hklo hS.le (hSR.trans hR1) θ1
          let E := receivingNativeHalfConormalJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin
            t1 θ1 hS.le (hSR.trans hR1)
          ‖V‖+‖E‖≤receivingValueConormalTraceFactor*(1024*holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d+2) R ‖f‖) ∧
          ‖V‖+‖E‖≤receivingValueConormalTraceFactor*(1024*(m*|holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d+2) R 1|)) ∧
          (2+filledDoublingScale d t.val*(S/k1)<filledDoublingScale d t.val*dist (t1.val,(θ1 : AddCircle (2*Real.pi))) (t.val,(θ0 : AddCircle (2*Real.pi))) →
            ∀ x : NeckHalfAngle,
              let hend := holePolarPoint_half_mem_end hk1 hS.le (t1.val,θ1) hcentre1 x
              let p := filledDoublingPhysicalEndCylinderMap d k1 (t1.val,θ1)
                ⟨holePolarPoint S 1 (x.val : AddCircle (2*Real.pi)),hend⟩
              (V.val.1 x=filledHomogeneousQuotient hd hα1.le hδ.le hδ1.le t θ0 R f C U p) ∧
              (E.val.1 x=filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S
                (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f C U)))

theorem filledPeriodizedCorrection_receiving_half_trace_bound {d δ C R : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α)
    (hR : 0<R) (hR1 : R≤1) {L : ℝ} (htrunc : t.val≤filledDoublingT d+L)
    (q : Source ℂ α) (hsupp : ∀ z, 4≤‖z‖ → values q z=0)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t θ0 q p)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hNorm : |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values G‖+(nnHolderNorm α (values G) : ℝ)))
    (hqscaled : sourceScaledHolderNorm R q≤(holeResidualSharpCompactConstant α/R)*‖f‖)
    (hglobal : ∀ p : FilledCylinder (filledDoublingA d), |filledWeightedEndValue δ C U p|≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R ‖f‖)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d)
    (θ1 S : ℝ) (hS : 0<S) (hSR : S≤R) (m : ℝ) (hm : ‖f‖≤m) :
    receivingHalfTraceConclusion (L:=L) (m:=m) hd0 hd hδ hδ1 hα hα1 t θ0 f hR1 C U hRobin
      t1 hcentre1 θ1 hS hSR := by
  unfold receivingHalfTraceConclusion
  intro k1 hk1 hklo V E
  let ZB := filledBoundaryCirclePatch d k1 θ1
  let J := filledNativeShiftedNeumannJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin 3
  have hZcap := filledReceivingFoldedUnitPatch_radial_cap hk1 hklo θ1 ZB (fun z hz => hz)
  have hstrip (D : Set (FilledCylinder (filledDoublingA d)))
      (hD : ∀ p∈D, (filledShiftedFold (filledDoublingA d) 3 p).1.val≤filledDoublingA d+2)
      (h : ℝ) (hh : 0<h) (hhR : h≤R/4) :
      filledScaledPatchC2Norm h D J≤2*holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d+2) R ‖f‖ :=
    filledPeriodizedCorrection_global_reflected_strip_C2_bound hd0 hd hδ hδ1 hα hα1 t θ0 f
      hR hR1 htrunc q hsupp G hG U hNorm hqscaled hglobal hRobin D hD hh hhR
  have hp := filledPhysicalScaledPatchC2Norm_of_folded_global_strip hk1 hklo hS hSR hα1.le
    (filledDoublingA d+3,θ1) ZB J hZcap hstrip
  have ht := receivingNativeHalfJets_pair_norm_le hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin
    t1 θ1 hS.le (hSR.trans hR1)
  have hb0 := ht.trans (mul_le_mul_of_nonneg_left hp receivingValueConormalTraceFactor_pos.le)
  have hb := hb0.trans_eq (show receivingValueConormalTraceFactor*(512*(2*
      holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d+2) R ‖f‖))=
      receivingValueConormalTraceFactor*(1024*holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d+2) R ‖f‖) by ring)
  have hc := holeGlobalNativeStripPatchBound_data_norm_le α δ L d t.val (filledDoublingA d+2) R ‖f‖ m (norm_nonneg f) hm
  have hnorm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
    (by norm_num : (0 : ℝ)≤1024)) receivingValueConormalTraceFactor_pos.le
  have hbo := hb.trans hnorm
  constructor
  · simpa only [V,E] using hb
  constructor
  · simpa only [V,E] using hbo
  intro hsep
  exact receivingNativeHalfJets_same_lift_of_separation hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin
    t t1 hcentre1 θ0 θ1 f hS (hSR.trans hR1) hsep


end Steklov.Realization.Analytic
