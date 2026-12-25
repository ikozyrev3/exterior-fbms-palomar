module

public import SteklovLean.Realization.Finite.FlatLogForceDerivatives
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

/-! Global first-derivative control for the actual centered logarithmic
Green-pole correction on the physical angular strip. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- The logarithmic derivative of the actual normalized-sinh factor. -/
def poleCenteredLogDerivative (z : ℂ) : ℂ :=
  Complex.cosh (z / 2) / (2 * Complex.sinh (z / 2)) - 1 / z

theorem poleSinch_eq_sinh_div {z : ℂ} (hz : z ≠ 0) :
    poleSinch z = Complex.sinh z / z := by
  calc
    poleSinch z = (z * poleSinch z) / z := by field_simp [hz]
    _ = Complex.sinh z / z := by rw [poleSinch_mul]

theorem poleCenteredLogCorrection_hasDerivAt_line
    (x y a b : ℝ)
    (hz : poleComplexCoordinates (x,y) ≠ 0)
    (hzero : poleSinch (poleComplexCoordinates (x,y) / 2) ≠ 0) :
    HasDerivAt
      (fun t : ℝ => smoothLogarithmicPoleCorrection (x + t*a, y + t*b))
      ((poleCenteredLogDerivative (poleComplexCoordinates (x,y)) *
        ((a : ℂ) + (b : ℂ) * Complex.I)).re) 0 := by
  let z : ℂ := poleComplexCoordinates (x,y)
  let w : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  let q : ℂ := z / 2
  have hzero' : poleSinch q ≠ 0 := by simpa [q,z] using hzero
  have hz' : z ≠ 0 := by simpa [z] using hz
  have hq : q ≠ 0 := div_ne_zero hz' (by norm_num)
  have hsinh : Complex.sinh q ≠ 0 := by
    intro hs
    apply hzero'
    rw [show poleSinch q = Complex.sinh q / q from poleSinch_eq_sinh_div hq, hs]
    simp
  let γ : ℝ → ℂ := fun t => z + (t : ℂ) * w
  have hγ : HasDerivAt γ w 0 := by
    have hlin := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const w).const_add z
    convert! hlin using 1 <;> simp
  let χ : ℝ → ℂ := fun t => γ t / 2
  have hχ : HasDerivAt χ (w / 2) 0 := by
    simpa [χ] using hγ.div_const (2 : ℝ)
  have hχ0 : χ 0 = q := by simp [χ,γ,q]
  have hχne : χ 0 ≠ 0 := by simpa [hχ0] using hq
  have hsinhPath' : HasDerivAt (fun t : ℝ => Complex.sinh (χ t))
      (Complex.cosh q * (w / 2)) 0 := by
    have htemp := (Complex.hasDerivAt_sinh (χ 0)).comp 0 hχ
    rw [hχ0] at htemp
    convert! htemp using 1
  have hquot : HasDerivAt (fun t : ℝ => Complex.sinh (χ t) / χ t)
      ((Complex.cosh q * (w / 2) * q - Complex.sinh q * (w / 2)) / q^2) 0 := by
    have htemp := hsinhPath'.div hχ hχne
    rw [hχ0] at htemp
    convert! htemp using 1
  have hχcont : ContinuousAt χ 0 := hχ.continuousAt
  have hχne' : ∀ᶠ t : ℝ in 𝓝 0, χ t ≠ 0 := hχcont.eventually_ne hχne
  have hevent : (fun t : ℝ => Complex.sinh (χ t) / χ t) =ᶠ[𝓝 0]
      (fun t : ℝ => poleSinch (χ t)) := by
    filter_upwards [hχne'] with t ht
    exact (poleSinch_eq_sinh_div ht).symm
  have hsinchPath' : HasDerivAt (fun t : ℝ => poleSinch (χ t))
      ((Complex.cosh q * (w / 2) * q - Complex.sinh q * (w / 2)) / q^2) 0 :=
    hquot.congr_of_eventuallyEq hevent.symm
  have hzeroχ : poleSinch (χ 0) ≠ 0 := by rw [hχ0]; exact hzero'
  have hlog := complexPath_hasDerivAt_log_norm hsinchPath' hzeroχ
  have hratio :
      ((Complex.cosh q * (w / 2) * q - Complex.sinh q * (w / 2)) / q^2) /
          poleSinch q = poleCenteredLogDerivative z * w := by
    rw [poleSinch_eq_sinh_div hq]
    have hzq : z = 2*q := by dsimp [q]; ring
    rw [hzq]
    dsimp [poleCenteredLogDerivative]
    field_simp [hq, hsinh, hz']
  have hlog' : HasDerivAt (fun t : ℝ => poleCenteredLogCorrection (γ t))
      ((poleCenteredLogDerivative z * w).re) 0 := by
    rw [hχ0] at hlog
    rw [hratio] at hlog
    simpa [poleCenteredLogCorrection] using hlog
  have hpathEq : (fun t : ℝ =>
      smoothLogarithmicPoleCorrection (x + t*a, y + t*b)) =
      (fun t : ℝ => poleCenteredLogCorrection (γ t)) := by
    funext t
    simp [smoothLogarithmicPoleCorrection, poleCenteredLogCorrection,
      poleComplexCoordinates, z, w, γ]
    <;> ring
  rw [hpathEq]
  simpa [z,w] using hlog'


/-- The centered logarithmic correction is smooth on the full open strip
`|theta| < 2*pi`, which contains a neighborhood of the physical strip. -/
theorem smoothLogarithmicPoleCorrection_contDiffAt_two_pi
    (p : ℝ × ℝ) (hθ : |p.2| < 2 * Real.pi) :
    ContDiffAt ℝ ⊤ smoothLogarithmicPoleCorrection p := by
  have hz : |(poleComplexCoordinates p).im| < 2 * Real.pi := by
    simpa [poleComplexCoordinates] using hθ
  have hcenter := poleCenteredLogCorrection_contDiffAt_of_ne_zero
    (poleSinch_ne_zero_of_im_lt_two_pi (poleComplexCoordinates p) hz)
  have hc : ContDiff ℝ ⊤ poleComplexCoordinates := by
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact hcenter.comp p hc.contDiffAt

/-- The actual two-coordinate derivative is the real part of the complex
logarithmic derivative applied to the corresponding complex displacement. -/
theorem smoothLogarithmicPoleCorrection_fderiv_apply_eq
    (p v : ℝ × ℝ) (hz : poleComplexCoordinates p ≠ 0)
    (hzero : poleSinch (poleComplexCoordinates p / 2) ≠ 0)
    (hθ : |p.2| < 2 * Real.pi) :
    fderiv ℝ smoothLogarithmicPoleCorrection p v =
      (poleCenteredLogDerivative (poleComplexCoordinates p) *
        ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I)).re := by
  have hpoint := smoothLogarithmicPoleCorrection_contDiffAt_two_pi p hθ
  have hF := (hpoint.differentiableAt (by norm_num)).hasFDerivAt
  have hline1 : HasDerivAt (fun t : ℝ => p.1 + t * v.1) v.1 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    convert! h using 1 <;> simp
  have hline2 : HasDerivAt (fun t : ℝ => p.2 + t * v.2) v.2 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
    convert! h using 1 <;> simp
  have hline : HasDerivAt (fun t : ℝ => (p.1 + t * v.1, p.2 + t * v.2)) v 0 :=
    hline1.prodMk hline2
  have hF0 : HasFDerivAt smoothLogarithmicPoleCorrection
      (fderiv ℝ smoothLogarithmicPoleCorrection p)
      (p.1 + 0 * v.1, p.2 + 0 * v.2) := by simpa using hF
  have hcomp := hF0.comp_hasDerivAt 0 hline
  have hcomp' : HasDerivAt (fun t : ℝ => smoothLogarithmicPoleCorrection
      (p.1 + t * v.1, p.2 + t * v.2))
      (fderiv ℝ smoothLogarithmicPoleCorrection p v) 0 := by
    simpa [Function.comp_def] using hcomp
  have hline' := poleCenteredLogCorrection_hasDerivAt_line
    p.1 p.2 v.1 v.2 hz hzero
  have hderiv := hline'.unique hcomp'
  exact hderiv.symm


end SteklovLean.Realization.Finite
