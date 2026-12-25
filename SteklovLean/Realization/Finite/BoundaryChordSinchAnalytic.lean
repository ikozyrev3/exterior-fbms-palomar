module

public import SteklovLean.Realization.Finite.BoundaryChordNativeFactorJets
public import SteklovLean.Realization.Finite.BoundaryChordSquaredFactor
public import SteklovLean.Realization.Finite.BoundaryChordVerticalQuotient
public import SteklovLean.Realization.Finite.BridgeScaledLogAnalytic

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- The actual real-axis normalized-sinh correction occurring in the exact
ambient chord factorization. -/
def chordRealSinchCorrection (x : ℝ) : ℝ := 1-‖poleSinch (x : ℂ)‖^2

/-- The real-axis correction is real analytic at every real argument. -/
theorem chordRealSinchCorrection_analyticAt (x : ℝ) :
    AnalyticAt ℝ chordRealSinchCorrection x := by
  have hS : AnalyticAt ℝ (fun y : ℝ => poleSinch (y : ℂ)) x := by
    have hh : AnalyticAt ℝ poleSinch (x : ℂ) := (poleSinch_analyticAt (x : ℂ)).restrictScalars
    simpa only [Function.comp_def,Complex.ofRealCLM_apply] using
      hh.comp (Complex.ofRealCLM.analyticAt x)
  have hR : AnalyticAt ℝ (fun y : ℝ => (poleSinch (y : ℂ)).re) x := by
    have hh : AnalyticAt ℝ Complex.re ((fun y : ℝ => poleSinch (y : ℂ)) x) := Complex.reCLM.analyticAt _
    simpa only [Function.comp_def,Complex.reCLM_apply] using
      hh.comp (f := fun y : ℝ => poleSinch (y : ℂ)) hS
  have hI : AnalyticAt ℝ (fun y : ℝ => (poleSinch (y : ℂ)).im) x := by
    have hh : AnalyticAt ℝ Complex.im ((fun y : ℝ => poleSinch (y : ℂ)) x) := Complex.imCLM.analyticAt _
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      hh.comp (f := fun y : ℝ => poleSinch (y : ℂ)) hS
  have hOne : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) x := analyticAt_const
  have hh := hOne.sub ((hR.mul hR).add (hI.mul hI))
  have he : ((fun _ : ℝ => (1:ℝ)) -
      (((fun y : ℝ => (poleSinch (y : ℂ)).re) * fun y : ℝ => (poleSinch (y : ℂ)).re) +
       ((fun y : ℝ => (poleSinch (y : ℂ)).im) * fun y : ℝ => (poleSinch (y : ℂ)).im))) =
      chordRealSinchCorrection := by
    funext y
    simp [chordRealSinchCorrection,Complex.sq_norm,Complex.normSq_apply]
  rw [he] at hh
  exact hh

theorem chordRealSinchCorrection_zero : chordRealSinchCorrection 0 = 0 := by
  simp [chordRealSinchCorrection,poleSinch_zero]

theorem chordRealSinchCorrection_hasDerivAt_zero : HasDerivAt chordRealSinchCorrection 0 0 := by
  let F : ℝ × ℝ → ℝ := fun x => 1-‖poleSinch (x.1 : ℂ)‖^2
  obtain ⟨hF,hF0,hFd⟩ := realSinch_squared_correction_zero_jet
  have hpath : HasDerivAt (fun s : ℝ => ((s,0):ℝ × ℝ)) (1,0) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hh := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => ((s,0):ℝ × ℝ)) 0 hpath
  change HasDerivAt chordRealSinchCorrection _ 0 at hh
  simpa [hFd] using hh

/-- The twice-divided correction, with both values at zero supplied by
analytic continuation rather than a punctured quotient. -/
def chordRealSinchSecondQuotient : ℝ → ℝ :=
  dslope (dslope chordRealSinchCorrection 0) 0

theorem chordRealSinchSecondQuotient_analyticAt (x : ℝ) :
    AnalyticAt ℝ chordRealSinchSecondQuotient x := by
  exact BridgeScale.analytic_divided_difference_analytic
    (BridgeScale.analytic_divided_difference_analytic chordRealSinchCorrection_analyticAt) x

theorem chordRealSinchSecondQuotient_contDiff :
    ContDiff ℝ ∞ chordRealSinchSecondQuotient := by
  exact contDiff_iff_contDiffAt.mpr (fun x => (chordRealSinchSecondQuotient_analyticAt x).contDiffAt)

/-- Exact quadratic factorization of the correction, valid even at zero. -/
theorem chordRealSinchCorrection_exact (x : ℝ) :
    chordRealSinchCorrection x = x^2*chordRealSinchSecondQuotient x := by
  have h1 := sub_smul_dslope chordRealSinchCorrection 0 x
  have h2 := sub_smul_dslope (dslope chordRealSinchCorrection 0) 0 x
  have h0 : dslope chordRealSinchCorrection 0 0 = 0 := by
    rw [dslope_same,chordRealSinchCorrection_hasDerivAt_zero.deriv]
  simp only [sub_zero,smul_eq_mul,chordRealSinchCorrection_zero,h0] at h1 h2
  dsimp [chordRealSinchSecondQuotient]
  rw [← h2] at h1
  simpa [pow_two,mul_assoc] using h1.symm


/-- The exact squared-chord factor after blowing up native displacement by
the scale r. Its only displayed denominator is the nonzero angular radius. -/
def scaledChordNativeSquaredFactor (t r : ℝ) (x : ℝ × ℝ) : ℝ :=
  (Real.cosh (t+r*x.1)/Real.cosh t) *
    ‖poleSinch ((r : ℂ)*poleComplexCoordinates x/2)‖^2 +
  r^2*x.1^4*chordRealSinchSecondQuotient (r*x.1) /
    (Real.cosh t^2*(x.1^2+x.2^2))

/-- The normalized sinh is smooth as a real map on the entire complex plane. -/
theorem poleSinch_contDiff_real : ContDiff ℝ ∞ poleSinch := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact ((poleSinch_analyticAt z).contDiffAt (n := ∞)).restrict_scalars ℝ

/-- The blown-up literal squared-chord factor is jointly smooth in scale
and direction at every nonzero direction, including the zero scale. -/
theorem scaledChordNativeSquaredFactor_contDiffAt (t r : ℝ) (x : ℝ × ℝ)
    (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => scaledChordNativeSquaredFactor t p.1 p.2) (r,x) := by
  have hs : x.1^2+x.2^2 ≠ 0 := by
    have hh := physicalRadiusFlatDisplacement_pos hx
    rw [← physicalRadiusFlatDisplacement_sq]
    exact pow_ne_zero 2 hh.ne'
  have hc : Real.cosh t^2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos t).ne'
  have hZ : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      (p.1 : ℂ)*poleComplexCoordinates p.2/2) := by
    have hR : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hX : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.2.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hY : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.2.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
    change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      (p.1 : ℂ)*((p.2.1 : ℂ)+(p.2.2 : ℂ)*Complex.I)/2)
    fun_prop
  have hS : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)) := poleSinch_contDiff_real.comp hZ
  have hN : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hNorm : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      ‖poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)‖^2) := by
    simpa only [Function.comp_def,Complex.sq_norm] using hN.comp hS
  have hH : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      chordRealSinchSecondQuotient (p.1*p.2.1)) := by
    exact chordRealSinchSecondQuotient_contDiff.comp (by fun_prop)
  have hden : (Real.cosh t^2*((r,x).2.1^2+(r,x).2.2^2)) ≠ 0 := mul_ne_zero hc hs
  unfold scaledChordNativeSquaredFactor
  fun_prop

/-- Scaling the actual native displacement recovers the exact chord factor. -/
theorem scaledChordNativeSquaredFactor_exact (t r : ℝ) (x : ℝ × ℝ)
    (hr : r ≠ 0) (hx : x ≠ 0) :
    chordNativeSquaredFactor t (r • x) = scaledChordNativeSquaredFactor t r x := by
  have hs : x.1^2+x.2^2 ≠ 0 := by
    have hh := physicalRadiusFlatDisplacement_pos hx
    rw [← physicalRadiusFlatDisplacement_sq]
    exact pow_ne_zero 2 hh.ne'
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hf := chordRealSinchCorrection_exact (r*x.1)
  have hcoord : poleComplexCoordinates (r • x) = (r : ℂ)*poleComplexCoordinates x := by
    simp [poleComplexCoordinates,Complex.ofReal_mul]
    ring
  dsimp [chordNativeSquaredFactor,scaledChordNativeSquaredFactor]
  rw [hcoord]
  have he : 1-‖poleSinch ((r*x.1 : ℝ) : ℂ)‖^2 =
      (r*x.1)^2*chordRealSinchSecondQuotient (r*x.1) := hf
  rw [he]
  field_simp


/-- At zero scale the actual normalized chord factor is one. -/
theorem scaledChordNativeSquaredFactor_zero (t : ℝ) (x : ℝ × ℝ) :
    scaledChordNativeSquaredFactor t 0 x = 1 := by
  simp [scaledChordNativeSquaredFactor,poleSinch_zero,(Real.cosh_pos t).ne']

/-- Its scale derivative is the exact linear conformal correction. -/
theorem scaledChordNativeSquaredFactor_hasDerivAt_zero (t : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => scaledChordNativeSquaredFactor t r x)
      (Real.tanh t*x.1) 0 := by
  let Z : ℝ → ℂ := fun r => (r : ℂ)*poleComplexCoordinates x/2
  have hZ : ContDiff ℝ ∞ Z := by
    change ContDiff ℝ ∞ (fun r : ℝ => Complex.ofRealCLM r*poleComplexCoordinates x/2)
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).div_const 2
  have hZ0 : Z 0 = 0 := by simp [Z]
  have hs0 : HasFDerivAt poleSinch (0 : ℂ →L[ℝ] ℂ) 0 := by
    simpa using poleSinch_hasDerivAt_zero.hasFDerivAt.restrictScalars ℝ
  have hsZ : HasFDerivAt poleSinch (0 : ℂ →L[ℝ] ℂ) (Z 0) := by simpa [hZ0] using hs0
  have hS : HasDerivAt (fun r : ℝ => poleSinch (Z r)) 0 0 := by
    have hh := hsZ.comp_hasDerivAt 0 (hZ.contDiffAt.differentiableAt (by simp)).hasDerivAt
    simpa [Function.comp_def] using hh
  have hN : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hNorm : HasDerivAt (fun r : ℝ => ‖poleSinch (Z r)‖^2) 0 0 := by
    have hh := (hN.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hS
    simpa only [Function.comp_def,Complex.sq_norm,map_zero] using hh
  have hA : HasDerivAt (fun r : ℝ => Real.cosh (t+r*x.1)/Real.cosh t)
      (Real.tanh t*x.1) 0 := by
    have hh := (((hasDerivAt_id (0:ℝ)).mul_const x.1).const_add t).cosh.div_const (Real.cosh t)
    convert hh using 1 <;> simp [Real.tanh_eq_sinh_div_cosh] <;> ring
  have hH : DifferentiableAt ℝ (fun r : ℝ => chordRealSinchSecondQuotient (r*x.1)) 0 := by
    exact chordRealSinchSecondQuotient_contDiff.differentiable (by simp) _ |>.comp 0
      ((differentiableAt_id).mul_const x.1)
  have hB : HasDerivAt (fun r : ℝ => r^2*x.1^4*chordRealSinchSecondQuotient (r*x.1) /
      (Real.cosh t^2*(x.1^2+x.2^2))) 0 0 := by
    have hh := ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const (x.1^4)).mul hH.hasDerivAt).div_const
      (Real.cosh t^2*(x.1^2+x.2^2))
    simpa using hh
  have hh := (hA.mul hNorm).add hB
  change HasDerivAt (fun r : ℝ => scaledChordNativeSquaredFactor t r x) _ 0 at hh
  simpa [Z,poleSinch_zero,(Real.cosh_pos t).ne'] using hh


/-- The centered blown-up chord logarithm, with the exact linear native
conformal term removed. -/
def scaledChordNativeLogCorrection (t r : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.log (scaledChordNativeSquaredFactor t r x)/2 - Real.tanh t/2*r*x.1


theorem scaledChordNativeLogCorrection_zero (t : ℝ) (x : ℝ × ℝ) :
    scaledChordNativeLogCorrection t 0 x = 0 := by
  simp [scaledChordNativeLogCorrection,scaledChordNativeSquaredFactor_zero]

/-- The centered blown-up logarithm has zero scale derivative at zero,
so its remaining scale dependence starts at quadratic order. -/
theorem scaledChordNativeLogCorrection_hasDerivAt_zero (t : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => scaledChordNativeLogCorrection t r x) 0 0 := by
  have hF := scaledChordNativeSquaredFactor_hasDerivAt_zero t x
  have hF0 : scaledChordNativeSquaredFactor t 0 x ≠ 0 := by simp [scaledChordNativeSquaredFactor_zero]
  have hlog := (Real.hasDerivAt_log hF0).comp 0 hF
  have hlinear := ((hasDerivAt_id (0:ℝ)).const_mul (Real.tanh t/2)).mul_const x.1
  have hh := hlog.div_const 2 |>.sub hlinear
  change HasDerivAt (fun r : ℝ => scaledChordNativeLogCorrection t r x) _ 0 at hh
  convert hh using 1 <;> simp [scaledChordNativeSquaredFactor_zero] <;> ring


/-- On positive scales where the exact factor is positive, the centered
blown-up logarithm is literally the actual ambient chord logarithm minus
the native flat logarithm, conformal constant, and first-order correction. -/
theorem scaledChordNativeLogCorrection_exact {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t θ r : ℝ) (x : ℝ × ℝ) (hr : 0 < r) (hx : x ≠ 0)
    (hpos : 0 < scaledChordNativeSquaredFactor t r x) :
    Real.log ‖annulusPosition c (t+(r • x).1) (θ+(r • x).2) - annulusPosition c t θ‖ -
      Real.log (physicalRadiusFlatDisplacement (r • x)) - Real.log (annulusRadius c t) -
      Real.tanh t/2*r*x.1 = scaledChordNativeLogCorrection t r x := by
  let w := r • x
  let d := physicalRadiusFlatDisplacement w
  let v := annulusPosition c (t+w.1) (θ+w.2) - annulusPosition c t θ
  let a := annulusRadius c t
  have hw : w ≠ 0 := by
    dsimp [w]
    exact smul_ne_zero hr.ne' hx
  have hd : 0 < d := physicalRadiusFlatDisplacement_pos hw
  have ha : 0 < a := annulusRadius_pos hc hc1 t
  have hdsq : d^2 = w.1^2+w.2^2 := physicalRadiusFlatDisplacement_sq w
  have hfac : chordNativeSquaredFactor t w = scaledChordNativeSquaredFactor t r x :=
    scaledChordNativeSquaredFactor_exact t r x hr.ne' hx
  have hsq : ‖v‖^2 = a^2*d^2*scaledChordNativeSquaredFactor t r x := by
    have hh := annulusChord_squared_sinch c t θ w
    change ‖v‖^2 = _ at hh
    rw [← hfac,hh]
    dsimp [a,chordNativeSquaredFactor]
    rw [hdsq]
    have hs : w.1^2+w.2^2 ≠ 0 := by rw [← hdsq]; exact pow_ne_zero 2 hd.ne'
    field_simp
  have hlog := congrArg Real.log hsq
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hd.ne')) hpos.ne',
    Real.log_mul (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hd.ne'),
    Real.log_pow,Real.log_pow,Real.log_pow] at hlog
  change (2:ℝ)*Real.log ‖v‖ = 2*Real.log a+2*Real.log d+
    Real.log (scaledChordNativeSquaredFactor t r x) at hlog
  change Real.log ‖v‖-Real.log d-Real.log a-Real.tanh t/2*r*x.1 = _
  dsimp [scaledChordNativeLogCorrection]
  linarith


end SteklovLean.Realization.Finite
