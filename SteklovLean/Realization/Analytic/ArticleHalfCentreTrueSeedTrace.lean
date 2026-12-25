module

public import SteklovLean.Realization.Analytic.ArticleDoublingMixedCentreSeparation
public import SteklovLean.Realization.Analytic.HoleNativePatchSmallness
public import SteklovLean.Realization.Analytic.HoleSourceTraceLogRatePolynomial
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfCentreAngles
public import SteklovLean.Realization.Analytic.ReceivingExplicitCommonRadiusLogRate

@[expose] public section

/-! Bridge the exact article half-centre gap to the complete trace theorem
for the actual corrected seed. The correction trace conclusion supplies the
global correction bounds; the geometric hypothesis is only the source-radius
plus receiver-radius centre gap, not radius-two support separation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
open Steklov.Realization.Analytic.Interface
open Filter Topology
local instance localInstance_d60034f9_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000


theorem exact_doubling_half_centres_receiver_gap_for_lifts
    {ι : Type*} {b : ℕ} {d : ℝ}
    (waistData : ExactDoublingCentreOffsets ι)
    (angles : ExactDoublingHalfCentreAngles b)
    (hgeometry : ∀ i j : Fin b, i≠j →
      ∃ θi θj : ℝ,
        (θi : AddCircle (2*Real.pi))=angles.angle d i ∧
        (θj : AddCircle (2*Real.pi))=angles.angle d j ∧
        articleDoublingCutRadius waistData d+
            (filledDoublingScale d (filledDoublingA d)/
              filledDoublingScale d (filledDoublingA d))*
              articleDoublingCutRadius waistData d <
          filledDoublingScale d (filledDoublingA d)*
            dist (filledDoublingA d,(θj : AddCircle (2*Real.pi)))
              (filledDoublingA d,(θi : AddCircle (2*Real.pi))))
    (θ : Fin b → ℝ)
    (hlift : ∀ i, (θ i : AddCircle (2*Real.pi))=angles.angle d i) :
    ∀ i j : Fin b, i≠j →
      articleDoublingCutRadius waistData d+
          (filledDoublingScale d (filledDoublingA d)/
            filledDoublingScale d (filledDoublingA d))*
            articleDoublingCutRadius waistData d <
        filledDoublingScale d (filledDoublingA d)*
          dist (filledDoublingA d,(θ j : AddCircle (2*Real.pi)))
            (filledDoublingA d,(θ i : AddCircle (2*Real.pi))) := by
  intro i j hij
  obtain ⟨θi,θj,hθi,hθj,hsep⟩ := hgeometry i j hij
  have hθi' : (θi : AddCircle (2*Real.pi))=(θ i : AddCircle (2*Real.pi)) :=
    hθi.trans (hlift i).symm
  have hθj' : (θj : AddCircle (2*Real.pi))=(θ j : AddCircle (2*Real.pi)) :=
    hθj.trans (hlift j).symm
  have hi : (filledDoublingA d,(θi : AddCircle (2*Real.pi)))=
      (filledDoublingA d,(θ i : AddCircle (2*Real.pi))) := Prod.ext rfl hθi'
  have hj : (filledDoublingA d,(θj : AddCircle (2*Real.pi)))=
      (filledDoublingA d,(θ j : AddCircle (2*Real.pi))) := Prod.ext rfl hθj'
  rw [hi,hj] at hsep
  exact hsep


/-! The final finite receiver family is indexed by source centres, and each
row carries a coefficient that may depend on that source. The following
adapter records a single finite-configuration budget without discarding any
row's actual correction or trace conclusion. -/


def articleBoundaryGlobalCorrectionExtraConstant (α : ℝ≥0) : ℝ :=
  102*(12*Real.exp 8/(2*Real.pi))*
    (Real.pi*holeResidualSharpCompactConstant α+
      8*Real.pi*holeGlobalMetricResidualConstant α+
      (4*Real.pi*holeGlobalMetricResidualConstant α)/Real.log 2)

theorem articleBoundary_global_correction_log_rate_le_inverse_neck_ten
    {α : ℝ≥0} (hα : 0<(α : ℝ)) {d : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) :
    holeGlobalCorrectionLogRateConstant α d (filledDoublingA d)
      (filledDoublingA d+3) 1 ≤
    (holeResidualCorrectionRatePolynomialConstant α 0+
      articleBoundaryGlobalCorrectionExtraConstant α)*(1/|d|)^10 := by
  let A := Real.pi*holeResidualSharpCompactConstant α
  let W := 4*Real.pi*holeGlobalMetricResidualConstant α
  let m0 := A+2*W
  let m1 := W/Real.log 2
  let Q := 12*Real.exp 8/(2*Real.pi)
  let k := filledDoublingScale d (filledDoublingA d)
  let K0 := filledGreenStripMassCoefficient d (filledDoublingA d+8)+6+
    6*Real.log (4+2*Real.pi*k)+2*(|Real.log k|+Real.log 2)
  let Z := k*(3+Real.pi)+2*Real.pi*k+2
  let K1 := filledGreenStripMassCoefficient d (filledDoublingA d+8)+6+
    6*Real.log Z+2*(|Real.log k|+Real.log 2)
  have hA : 0≤A := by dsimp [A]; positivity [holeResidualSharpCompactConstant_nonneg hα]
  have hW : 0≤W := by dsimp [W]; positivity [holeGlobalMetricResidualConstant_nonneg hα]
  have hm0 : 0≤m0 := by dsimp [m0]; positivity
  have hm1 : 0≤m1 := by
    dsimp [m1]
    exact div_nonneg hW (Real.log_pos (by norm_num)).le
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hA0 : 0≤filledDoublingA d := filledDoublingA_nonneg hd
  have hk : k=filledDoublingC d :=
    filledDoublingScale_at_boundary_height hd0.le hd
  have hkpos : 0<k := by rw [hk]; exact filledDoublingC_pos hd
  have hklo : 1/2≤k := by rw [hk]; exact filledDoublingC_lower hd
  have hkhi : k≤1 := by
    rw [hk]
    exact (filledDoublingC_upper hd0.le).trans (by norm_num)
  have hinv : k⁻¹≤2 := by
    exact filledDoublingScale_inverse_bound hd0.le hd
      (le_rfl : filledDoublingA d≤filledDoublingA d)
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlogk : |Real.log k|≤Real.log 2 := by
    have hupper : Real.log k≤0 := Real.log_nonpos hkpos.le hkhi
    have hinv' : Real.log (k⁻¹)≤Real.log 2 :=
      Real.log_le_log (inv_pos.mpr hkpos) hinv
    rw [Real.log_inv] at hinv'
    rw [abs_of_nonpos hupper]
    linarith
  have hZpos : 0<Z := by dsimp [Z]; positivity
  have hZle : Z≤17 := by
    dsimp [Z]
    have hπ : Real.pi≤4 := Real.pi_le_four
    nlinarith [Real.pi_pos, hkhi]
  have hZlo : 1≤Z := by dsimp [Z]; nlinarith [Real.pi_pos, hkpos]
  have hlogZ : Real.log Z≤17 := by
    have h := Real.log_le_sub_one_of_pos hZpos
    linarith
  have hbaseArg : 1≤4+2*Real.pi*k := by nlinarith [Real.pi_pos,hkpos]
  have hlogBase : 0≤Real.log (4+2*Real.pi*k) := Real.log_nonneg hbaseArg
  have hMass : 0≤filledGreenStripMassCoefficient d (filledDoublingA d+8) :=
    filledGreenStripMassCoefficient_nonneg hd0 (by linarith)
  have hKgap : K1≤K0+102 := by
    dsimp [K1,K0]
    nlinarith [hlogZ,hlogBase]
  have hK0 : 0≤K0 := by dsimp [K0]; positivity
  have hK1 : 0≤K1 := by
    dsimp [K1]
    positivity [hMass, Real.log_nonneg hZlo, hlog2]
  have hBaseRate : holeResidualCorrectionLogRateConstant α d (filledDoublingA d) 1 ≤
      holeResidualCorrectionRatePolynomialConstant α 0*(1/|d|)^10 := by
    apply holeResidualCorrectionLogRateConstant_le_inverse_neck_pow hα hd0 hd le_rfl
    rw [filledDoublingT]
    have hinvD : 1≤1/|d| := by
      rw [one_div]
      exact hd0.one_le_inv' hd
    have hlog : 0≤Real.log (1/d) := hd0.log_nonneg hd
    linarith
  have hX : 1≤(1/|d|)^10 := by
    have hinvD : 1≤1/|d| := by
      rw [one_div]
      exact hd0.one_le_inv' hd
    exact one_le_pow₀ hinvD
  -- Compare the two quadratic-log coefficient triples. The only changed
  -- factor is the fixed receiver-offset logarithm, bounded by 17 above.
  have hoffset : |(filledDoublingA d+3)-filledDoublingA d|=3 := by
    rw [show (filledDoublingA d+3)-filledDoublingA d=3 by ring,
      abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  have hglobalExpr : holeGlobalCorrectionLogRateConstant α d (filledDoublingA d)
      (filledDoublingA d+3) 1=
      |Q*(18*A+K1*m0)|+|Q*(6*A+K1*m1+6*m0)|+|Q*6*m1| := by
    simp [holeGlobalCorrectionLogRateConstant,holeGlobalCorrectionLogCoefficients,
      A,W,m0,m1,Q,K1,k,Z]
  have hbaseExpr : holeResidualCorrectionLogRateConstant α d (filledDoublingA d) 1=
      |Q*(18*A+K0*m0)|+|Q*(6*A+K0*m1+6*m0)|+|Q*6*m1| := by
    simp [holeResidualCorrectionLogRateConstant,holeResidualCorrectionLogCoefficients,
      A,W,m0,m1,Q,K0,k]
  have hcompare : holeGlobalCorrectionLogRateConstant α d (filledDoublingA d)
      (filledDoublingA d+3) 1 ≤
      holeResidualCorrectionLogRateConstant α d (filledDoublingA d) 1+
        102*Q*(m0+m1) := by
    have hg1 : 0≤Q*(18*A+K1*m0) := by positivity [hA,hK1,hQ,hm0]
    have hg2 : 0≤Q*(6*A+K1*m1+6*m0) := by positivity [hA,hK1,hQ,hm0,hm1]
    have hg3 : 0≤Q*6*m1 := by positivity [hQ,hm1]
    have hb1 : 0≤Q*(18*A+K0*m0) := by positivity [hA,hK0,hQ,hm0]
    have hb2 : 0≤Q*(6*A+K0*m1+6*m0) := by positivity [hA,hK0,hQ,hm0,hm1]
    have hb3 : 0≤Q*6*m1 := hg3
    have hprod0 := mul_le_mul_of_nonneg_right hKgap hm0
    have hprod1 := mul_le_mul_of_nonneg_right hKgap hm1
    have hstep0 : Q*(18*A+K1*m0)≤Q*(18*A+K0*m0)+Q*102*m0 := by
      have hi : 18*A+K1*m0≤18*A+K0*m0+102*m0 := by nlinarith [hprod0]
      calc
        _≤Q*(18*A+K0*m0+102*m0) := mul_le_mul_of_nonneg_left hi hQ
        _=_ := by ring
    have hstep1 : Q*(6*A+K1*m1+6*m0)≤
        Q*(6*A+K0*m1+6*m0)+Q*102*m1 := by
      have hi : 6*A+K1*m1+6*m0≤6*A+K0*m1+6*m0+102*m1 := by
        nlinarith [hprod1]
      calc
        _≤Q*(6*A+K0*m1+6*m0+102*m1) := mul_le_mul_of_nonneg_left hi hQ
        _=_ := by ring
    rw [hglobalExpr,hbaseExpr]
    rw [abs_of_nonneg hg1,abs_of_nonneg hg2,abs_of_nonneg hg3,
      abs_of_nonneg hb1,abs_of_nonneg hb2]
    calc
      _≤(Q*(18*A+K0*m0)+Q*102*m0)+
          (Q*(6*A+K0*m1+6*m0)+Q*102*m1)+Q*6*m1 := by
        exact add_le_add (add_le_add hstep0 hstep1) le_rfl
      _=Q*(18*A+K0*m0)+Q*(6*A+K0*m1+6*m0)+Q*6*m1+
          102*Q*(m0+m1) := by ring
  have hExtra : 102*Q*(m0+m1)=articleBoundaryGlobalCorrectionExtraConstant α := by
    dsimp [Q,m0,m1,A,W,articleBoundaryGlobalCorrectionExtraConstant]
    ring
  have hconst : 0≤articleBoundaryGlobalCorrectionExtraConstant α := by
    rw [← hExtra]
    positivity
  have hcompare' := hcompare.trans (by rw [hExtra])
  calc
    _ ≤ holeResidualCorrectionLogRateConstant α d (filledDoublingA d) 1+
        articleBoundaryGlobalCorrectionExtraConstant α := hcompare'
    _ ≤ (holeResidualCorrectionRatePolynomialConstant α 0+
        articleBoundaryGlobalCorrectionExtraConstant α)*(1/|d|)^10 := by
      have hp := holeResidualCorrectionRatePolynomialConstant_nonneg hα (L:=0)
      nlinarith [hBaseRate, hX, hconst]

def articleBoundaryGlobalNativeStripPolynomialConstant
    (α : ℝ≥0) (δ : ℝ) : ℝ :=
  25*(holeResidualCorrectionRatePolynomialConstant α 0+
      articleBoundaryGlobalCorrectionExtraConstant α)+
    65*(8*filledOmegaC2JetBound*filledCorrectionPolynomialConstant α δ 0*
      holeResidualSharpCompactConstant α)

theorem articleBoundaryGlobalNativeStripPolynomialConstant_nonneg
    {α : ℝ≥0} (hα : 0<(α : ℝ)) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    0≤articleBoundaryGlobalNativeStripPolynomialConstant α δ := by
  have hpoly := holeResidualCorrectionRatePolynomialConstant_nonneg hα (L:=0)
  have hsharp := holeResidualSharpCompactConstant_nonneg hα
  have hmetric := holeGlobalMetricResidualConstant_nonneg hα
  have hExtra : 0≤articleBoundaryGlobalCorrectionExtraConstant α := by
    unfold articleBoundaryGlobalCorrectionExtraConstant
    have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hfill := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 0
  unfold articleBoundaryGlobalNativeStripPolynomialConstant
  positivity [filledOmegaC2JetBound_nonneg,hpoly,hsharp,hExtra,hfill]

theorem articleBoundary_global_native_strip_rate_le_inverse_neck_forty_one
    {α : ℝ≥0} (hα : 0<(α : ℝ)) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1)
    {d : ℝ} (hd0 : FilledPole d) (hd : d≤1/2) :
    holeGlobalNativeStripLogRateConstant α δ 0 d (filledDoublingA d)
      (filledDoublingA d+2) 1 ≤
    articleBoundaryGlobalNativeStripPolynomialConstant α δ*(1/|d|)^41 := by
  let X := 1/|d|
  have hXone : 1≤X := by
    dsimp [X]
    simpa [one_div] using hd0.one_le_inv' hd
  have hXnonneg : 0≤X := (by norm_num : (0:ℝ)≤1).trans hXone
  have hXpow : X^10≤X^41 := by
    calc
      X^10=X^10*1 := by ring
      _≤X^10*X^31 := mul_le_mul_of_nonneg_left (one_le_pow₀ hXone) (by positivity)
      _=X^41 := by rw [←pow_add]
  have hRate := articleBoundary_global_correction_log_rate_le_inverse_neck_ten
    hα hd0 hd
  have hpoly := holeResidualCorrectionRatePolynomialConstant_nonneg hα (L:=0)
  have hsharp := holeResidualSharpCompactConstant_nonneg hα
  have hmetric := holeGlobalMetricResidualConstant_nonneg hα
  let hExtra := articleBoundaryGlobalCorrectionExtraConstant α
  have hExtraNonneg : 0≤hExtra := by
    unfold hExtra articleBoundaryGlobalCorrectionExtraConstant
    have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
    positivity [hsharp,hmetric]
  have hCorrection : holeGlobalCorrectionLogRateConstant α d
      (filledDoublingA d) (filledDoublingA d+3) 1 ≤
      (holeResidualCorrectionRatePolynomialConstant α 0+hExtra)*X^41 := by
    calc
      _≤(holeResidualCorrectionRatePolynomialConstant α 0+hExtra)*X^10 := by
        simpa [X,hExtra] using hRate
      _≤(holeResidualCorrectionRatePolynomialConstant α 0+hExtra)*X^41 :=
        mul_le_mul_of_nonneg_left hXpow (by positivity [hpoly,hExtraNonneg])
  have hu : filledDoublingA d+
      (|filledDoublingA d-filledDoublingA d|+
        |(filledDoublingA d+2)+1-filledDoublingA d|)=filledDoublingA d+3 := by
    rw [show filledDoublingA d-filledDoublingA d=0 by ring,
      show (filledDoublingA d+2)+1-filledDoublingA d=3 by ring]
    norm_num
  have hfill := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 0
  have hsharp := holeResidualSharpCompactConstant_nonneg hα
  have hsecond :
      |65*(8*filledOmegaC2JetBound*(filledCorrectionPolynomialConstant α δ 0*X^41))*
        holeResidualSharpCompactConstant α*1|=
      (65*(8*filledOmegaC2JetBound*filledCorrectionPolynomialConstant α δ 0*
        holeResidualSharpCompactConstant α))*X^41 := by
    rw [abs_of_nonneg]
    · dsimp [X]
      ring
    · positivity [filledOmegaC2JetBound_nonneg,hfill,hsharp]
  unfold holeGlobalNativeStripLogRateConstant
  rw [hu]
  rw [hsecond]
  calc
    _≤25*((holeResidualCorrectionRatePolynomialConstant α 0+hExtra)*X^41)+
        (65*(8*filledOmegaC2JetBound*filledCorrectionPolynomialConstant α δ 0*
          holeResidualSharpCompactConstant α))*X^41 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hCorrection (by norm_num)) le_rfl
    _=articleBoundaryGlobalNativeStripPolynomialConstant α δ*X^41 := by
      dsimp [articleBoundaryGlobalNativeStripPolynomialConstant,hExtra,
        articleBoundaryGlobalCorrectionExtraConstant]
      ring


def articleBoundaryReceivingPolynomialConstant
    (α : ℝ≥0) (δ b : ℝ) : ℝ :=
  halfNeumannC2ExtensionConstant*
    (receivingHalfSeedExplicitRateConstant α
      receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh
      receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh b 1+
    receivingValueConormalTraceFactor*1024*
      articleBoundaryGlobalNativeStripPolynomialConstant α δ)

theorem articleBoundary_receiving_rate_le_inverse_neck_forty_one
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {δ d b : ℝ} (hδ : 0<δ) (hδ1 : δ<1) (hd0 : FilledPole d) (hd : d≤1/2)
    (hb : 0≤b) :
    receivingHalfExplicitTraceLogRateConstant α δ 0 d (filledDoublingA d) b 1 ≤
      articleBoundaryReceivingPolynomialConstant α δ b*(1/|d|)^41 := by
  let X := 1/|d|
  let S := receivingHalfSeedExplicitRateConstant α
    receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh
    receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh b 1
  have hXone : 1≤X := by
    dsimp [X]
    simpa [one_div] using hd0.one_le_inv' hd
  have hX41 : 1≤X^41 := one_le_pow₀ hXone
  have hseed : 0≤S := by
    dsimp [S]
    exact receivingHalfSeedExplicitRateConstant_nonneg hα hα1
      receivingHalfValueHs_nonneg receivingHalfValueKs_nonneg receivingHalfValueKh_nonneg
      receivingHalfConormalHs_nonneg receivingHalfConormalKs_nonneg
      receivingHalfConormalKh_nonneg hb (by norm_num)
  have hNative := articleBoundary_global_native_strip_rate_le_inverse_neck_forty_one
    hα hδ hδ1 hd0 hd
  have hNativeC := articleBoundaryGlobalNativeStripPolynomialConstant_nonneg hα hδ hδ1
  have hE : 0≤halfNeumannC2ExtensionConstant := by
    unfold halfNeumannC2ExtensionConstant
    positivity
  have hfactor : 0≤receivingValueConormalTraceFactor*1024 := by
    unfold receivingValueConormalTraceFactor
    positivity
  have hnativeInner : S+receivingValueConormalTraceFactor*1024*
      holeGlobalNativeStripLogRateConstant α δ 0 d (filledDoublingA d)
        (filledDoublingA d+2) 1 ≤
      S+receivingValueConormalTraceFactor*1024*
        (articleBoundaryGlobalNativeStripPolynomialConstant α δ*X^41) := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hNative hfactor)
  have hinner : S+receivingValueConormalTraceFactor*1024*
      (articleBoundaryGlobalNativeStripPolynomialConstant α δ*X^41) ≤
      (S+receivingValueConormalTraceFactor*1024*
        articleBoundaryGlobalNativeStripPolynomialConstant α δ)*X^41 := by
    have hs := mul_le_mul_of_nonneg_left hX41 hseed
    have hs' : S≤S*X^41 := by simpa only [mul_one] using hs
    calc
      _≤S*X^41+receivingValueConormalTraceFactor*1024*
          (articleBoundaryGlobalNativeStripPolynomialConstant α δ*X^41) :=
        add_le_add hs' le_rfl
      _=_ := by ring
  have hrepr : receivingHalfExplicitTraceLogRateConstant α δ 0 d
      (filledDoublingA d) b 1=
      halfNeumannC2ExtensionConstant*(S+receivingValueConormalTraceFactor*1024*
        holeGlobalNativeStripLogRateConstant α δ 0 d (filledDoublingA d)
          (filledDoublingA d+2) 1) := by
    rfl
  rw [hrepr]
  calc
    _≤halfNeumannC2ExtensionConstant*((S+receivingValueConormalTraceFactor*1024*
        articleBoundaryGlobalNativeStripPolynomialConstant α δ)*X^41) :=
      mul_le_mul_of_nonneg_left (hnativeInner.trans hinner) hE
    _=articleBoundaryReceivingPolynomialConstant α δ b*X^41 := by
      unfold articleBoundaryReceivingPolynomialConstant
      ring

theorem articleBoundaryReceivingPolynomialConstant_nonneg
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {δ b : ℝ} (hδ : 0<δ) (hδ1 : δ<1) (hb : 0≤b) :
    0≤articleBoundaryReceivingPolynomialConstant α δ b := by
  have hseed : 0≤receivingHalfSeedExplicitRateConstant α
      receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh
      receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh b 1 :=
    receivingHalfSeedExplicitRateConstant_nonneg hα hα1
      receivingHalfValueHs_nonneg receivingHalfValueKs_nonneg receivingHalfValueKh_nonneg
      receivingHalfConormalHs_nonneg receivingHalfConormalKs_nonneg
      receivingHalfConormalKh_nonneg hb (by norm_num)
  have hNative := articleBoundaryGlobalNativeStripPolynomialConstant_nonneg
    hα hδ hδ1
  have hE : 0≤halfNeumannC2ExtensionConstant := by
    unfold halfNeumannC2ExtensionConstant
    positivity
  have hfactor : 0≤receivingValueConormalTraceFactor*1024 := by
    unfold receivingValueConormalTraceFactor
    positivity
  unfold articleBoundaryReceivingPolynomialConstant
  positivity


end Steklov.Realization.Analytic
