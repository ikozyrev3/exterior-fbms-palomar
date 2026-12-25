module

public import SteklovLean.Realization.Analytic.FilledCorrectionGlobalPotentialBound
public import SteklovLean.Realization.Analytic.HalfBoundaryCanonicalResidualEstimates
public import SteklovLean.Realization.Analytic.HoleNativeLiftHalfFiniteExplicitRate
public import SteklovLean.Realization.Analytic.ReceivingCommonRadiusFullTrace

@[expose] public section

/-! Receiving-trace adapter for the actual canonical half-data correction.
The source is the canonical compact residual, the target is its canonical
periodized correction, and the conclusion retains the article's geometric
separation hypothesis through `receivingHalfTraceConclusion`. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_d46cc000_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem canonicalHalfBoundaryReceivingTraceConclusion
    {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hR1 : R≤1)
    {L : ℝ} (htrunc : t.val≤filledDoublingT d+L)
    (f : CircleMeanZeroC2Jet α)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d)
    (θ1 : ℝ) (hS : 0<S) (hSR : S≤R) :
    receivingHalfTraceConclusion (L:=L) (m:=‖f‖)
      hd0 hd hδ hδ1 hα hα1 t θ0 f.val hR1
      (halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).1
      (halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2
      (halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2.1
      t1 hcentre1 θ1 hS hSR := by
  let q := halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f
  let Z := halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  let G := filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q
  have hsource := halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f
  rcases hsource with ⟨_, _, hzeroS, hzero, _, hscaled, hqabs, _, _⟩
  have hint : Integrable (fun z : ℂ => |values q.val z|) volume := by
    exact halfBoundaryCompactResidual_integrable hd0 hd t θ0 hcentre hR hR1 hα hα1 f
  have hmass := halfBoundaryCompactResidual_mass_le hd0 hd t θ0 hcentre hR hR1 hα hα1 f
  have hspec := halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  rcases hspec with ⟨hP, hRobin, _, hN⟩
  have hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t θ0 q.val p := by
    exact filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q
  have hglobal : ∀ p : FilledCylinder (filledDoublingA d),
      |filledWeightedEndValue δ Z.1 Z.2 p|≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R ‖f‖ := by
    intro p
    exact filledPeriodizedCorrection_global_value_bound hd0 hd hδ hδ1 hα hα1 t θ0
      q.val hint hR (holeResidualSharpCompactConstant_nonneg hα) (norm_nonneg f)
      hqabs hzero hzeroS hmass G hG Z.2 (fun p hp => hP p) hRobin p
  have hF : ‖f.val‖≤‖f‖ := by
    exact le_of_eq (by rfl)
  have htrace := filledPeriodizedCorrection_receiving_half_trace_bound
    hd0 hd hδ hδ1 hα hα1 t θ0 f.val hR hR1 htrunc q.val hzero G hG Z.2 hN
    hscaled hglobal hRobin t1 hcentre1 θ1 S hS hSR ‖f‖ hF
  simpa only [q, Z] using htrace

/-- Increase only the source-norm envelope in the receiving-trace conclusion.
The actual solution, cut, and first bound are unchanged. -/
theorem receivingHalfTraceConclusion_mono_bound
    {d δ R S L m M : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α)
    (hR1 : R≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d)
    (θ1 : ℝ) (hS : 0<S) (hSR : S≤R) (hm : m≤M)
    (h : receivingHalfTraceConclusion (L:=L) (m:=m) hd0 hd hδ hδ1 hα hα1
      t θ0 f hR1 C U hRobin t1 hcentre1 θ1 hS hSR) :
    receivingHalfTraceConclusion (L:=L) (m:=M) hd0 hd hδ hδ1 hα hα1
      t θ0 f hR1 C U hRobin t1 hcentre1 θ1 hS hSR := by
  unfold receivingHalfTraceConclusion at h ⊢
  rcases h with ⟨hfirst, hsecond, hread⟩
  refine ⟨hfirst, ?_, hread⟩
  calc
    _≤receivingValueConormalTraceFactor*(1024*(m*
        |holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d+2) R 1|)) := hsecond
    _≤receivingValueConormalTraceFactor*(1024*(M*
        |holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d+2) R 1|)) := by
      apply mul_le_mul_of_nonneg_left
      · apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        · norm_num
      · exact receivingValueConormalTraceFactor_pos.le

theorem halfDataCanonicalReceivingHalfTraceConclusion
    {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hR1 : R≤1)
    {L : ℝ} (htrunc : t.val≤filledDoublingT d+L)
    (F : HalfMeanZeroC2Jet α)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d)
    (θ1 : ℝ) (hS : 0<S) (hSR : S≤R) :
    receivingHalfTraceConclusion (L:=L)
      (m:=halfNeumannC2ExtensionConstant*‖F‖)
      hd0 hd hδ hδ1 hα hα1 t θ0 (halfNeumannC2EvenExtension F.val).val hR1
      (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).1
      (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2
      (halfDataCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2.1
      t1 hcentre1 θ1 hS hSR := by
  let f := halfMeanZeroC2ExtensionCLM α F
  have htrace := canonicalHalfBoundaryReceivingTraceConclusion hd0 hd hδ hδ1 hα hα1
    t θ0 hcentre hR hR1 htrunc f t1 hcentre1 θ1 hS hSR
  have hnorm : ‖f‖≤halfNeumannC2ExtensionConstant*‖F‖ := by
    exact norm_halfMeanZeroC2_even_extension_le F
  have hpair : halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F=
      halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f := rfl
  have hsource : f.val=(halfNeumannC2EvenExtension F.val).val := rfl
  have htrace' : receivingHalfTraceConclusion (L:=L) (m:=‖f‖)
      hd0 hd hδ hδ1 hα hα1 t θ0 (halfNeumannC2EvenExtension F.val).val hR1
      (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).1
      (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2
      (halfDataCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2.1
      t1 hcentre1 θ1 hS hSR := by
    simpa only [hsource, hpair] using htrace
  exact receivingHalfTraceConclusion_mono_bound hd0 hd hδ hδ1 hα hα1 t θ0
    (halfNeumannC2EvenExtension F.val).val hR1
    (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).1
    (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2
    ((halfDataCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2.1)
    t1 hcentre1 θ1 hS hSR hnorm htrace'

theorem halfDataCanonicalReceivingTrace_at_common_radius
    {d δ R b L : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hsmall : 2*R<1)
    (hR1 : R≤1) (htrunc : t.val≤filledDoublingT d+L)
    (F : HalfMeanZeroC2Jet α)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d)
    (θ1 : ℝ) (hb : R<b) :
    let k := filledDoublingScale d t.val
    let k1 := filledDoublingScale d t1.val
    let a := k/k1
    (b+a*R≤k*dist (t1.val,(θ1 : AddCircle (2*Real.pi)))
      (t.val,(θ0 : AddCircle (2*Real.pi)))) →
      ∃ (V : HalfIntervalC2Jet α) (N : HalfIntervalC1Jet α),
        (∀ θ, V.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R
          (halfNeumannC2EvenExtension F.val).val
          (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).1
          (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2
          (filledPhysicalRadialCurve k1 (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) R)) ∧
        (∀ θ, N.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1)
          (θ.val : AddCircle (2*Real.pi)) R
          (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R
            (halfNeumannC2EvenExtension F.val).val
            (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).1
            (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2)) ∧
        ‖V‖+‖N‖≤receivingHalfCommonRadiusTraceCoefficient α δ L d t.val b a R*‖F‖ := by
  dsimp only
  exact receivingHalf_common_radius_full_trace_bound hd0 hd hδ hδ1 t θ0 hR hsmall hR1
    hα hα1 F
    (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).1
    (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2
    (halfDataCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 F).2.1
    t1 hcentre1 θ1 hb
    (halfDataCanonicalReceivingHalfTraceConclusion hd0 hd hδ hδ1 hα hα1 t θ0
      hcentre hR hR1 htrunc F t1 hcentre1 θ1 hR le_rfl)

theorem articleFiniteCanonicalCrossTraceMatrix
    {b : ℕ} {d δ R L : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ : Fin b→ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hsmall : 2*R<1)
    (hR1 : R≤1) (htrunc : t.val≤filledDoublingT d+L)
    (hgeometry : ∀ i j : Fin b, i≠j →
      2*R<filledDoublingScale d t.val*
        dist (t.val,(θ j : AddCircle (2*Real.pi)))
          (t.val,(θ i : AddCircle (2*Real.pi))))
    (F : Fin b→HalfMeanZeroC2Jet α) :
    let k := filledDoublingScale d t.val
    let a := k/k
    let β : Fin b×Fin b→ℝ := fun ij =>
      k*dist (t.val,(θ ij.2 : AddCircle (2*Real.pi)))
        (t.val,(θ ij.1 : AddCircle (2*Real.pi)))/2
    let bParam : Fin b×Fin b→ℝ := fun ij => β ij
    let aParam : Fin b×Fin b→ℝ := fun _ => a
    ∃ M : ℝ, M=finiteReceivingHalfExplicitLogRateConstant Finset.univ α δ L d t.val bParam aParam ∧
      0≤M ∧ ∀ i j : Fin b, i≠j →
      ∃ (V : HalfIntervalC2Jet α) (N : HalfIntervalC1Jet α),
        (∀ x, V.val.1 x=filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t (θ i) R
          (halfNeumannC2EvenExtension (F i).val).val
          (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).1
          (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).2
          (filledPhysicalRadialCurve k (t.val,θ j)
            (x.val : AddCircle (2*Real.pi)) R)) ∧
        (∀ x, N.val.1 x=filledPhysicalCutScaledConormalTrace d k (t.val,θ j)
          (x.val : AddCircle (2*Real.pi)) R
          (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t (θ i) R
            (halfNeumannC2EvenExtension (F i).val).val
            (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).1
            (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).2)) ∧
        ‖V‖+‖N‖≤M*R*(1+|Real.log R|)^2*‖F i‖ := by
  dsimp only
  let k := filledDoublingScale d t.val
  let a := k/k
  let β : Fin b×Fin b→ℝ := fun ij =>
    k*dist (t.val,(θ ij.2 : AddCircle (2*Real.pi)))
      (t.val,(θ ij.1 : AddCircle (2*Real.pi)))/2
  let bParam : Fin b×Fin b→ℝ := fun ij => β ij
  let aParam : Fin b×Fin b→ℝ := fun _ => a
  let M := finiteReceivingHalfExplicitLogRateConstant Finset.univ α δ L d t.val bParam aParam
  have hk : 0<k := filledDoublingScale_pos hd0.le hd t.property
  have ha : a=1 := by dsimp [a]; exact div_self hk.ne'
  have hM : 0≤M := by
    dsimp [M]
    exact finiteReceivingHalfExplicitLogRateConstant_nonneg Finset.univ α δ L d t.val bParam aParam
  have hβ : ∀ ij : Fin b×Fin b, 0≤β ij := by
    intro ij
    dsimp [β]
    positivity
  have haParam : ∀ ij : Fin b×Fin b, 0≤aParam ij := by
    intro ij
    dsimp [aParam]
    rw [ha]
    norm_num
  have hcoef : ∀ ij : Fin b×Fin b,
      receivingHalfCommonRadiusTraceCoefficient α δ L d t.val (bParam ij) (aParam ij) R≤
        M*R*(1+|Real.log R|)^2 := by
    intro ij
    have h := finite_receivingHalf_common_radius_le_explicit_log_rate
      (I:=Finset.univ) hα hα1 δ L d t.val bParam aParam
      (fun ij _ => hβ ij) (fun ij _ => haParam ij) hR.le hR1 ij (Finset.mem_univ ij)
    simpa [M, bParam, aParam] using h
  refine ⟨M,rfl,hM,?_⟩
  intro i j hij
  let ij : Fin b×Fin b := (i,j)
  have hD := hgeometry i j hij
  have hgap : R<bParam ij := by
    dsimp [bParam, β, ij]
    linarith
  have hsep : bParam ij+aParam ij*R≤k*dist (t.val,(θ j : AddCircle (2*Real.pi)))
      (t.val,(θ i : AddCircle (2*Real.pi))) := by
    dsimp [bParam, β, aParam, ij]
    rw [ha]
    nlinarith
  have hpair := halfDataCanonicalReceivingTrace_at_common_radius
    hd0 hd hδ hδ1 hα hα1 t (θ i) hcentre hR hsmall hR1 htrunc (F i)
    t hcentre (θ j) hgap hsep
  rcases hpair with ⟨V,N,hV,hN,hbound⟩
  refine ⟨V,N,hV,hN,?_⟩
  calc
    _≤receivingHalfCommonRadiusTraceCoefficient α δ L d t.val (bParam ij) (aParam ij) R*‖F i‖ := by
      simpa only [bParam, aParam, ij] using hbound
    _≤M*R*(1+|Real.log R|)^2*‖F i‖ := by
      exact mul_le_mul_of_nonneg_right (hcoef ij) (norm_nonneg _)

end Steklov.Realization.Analytic
