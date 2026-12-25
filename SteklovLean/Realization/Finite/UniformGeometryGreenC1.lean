module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.GreenRegularizedModeC1
public import SteklovLean.Realization.Finite.PoleAwayBound

@[expose] public section

noncomputable section
set_option maxHeartbeats 500000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

theorem robinGreenLeftBranch_one_explicit {c s t : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    robinGreenLeftBranch c 1 s t =
      -((t - Real.artanh c + c⁻¹) * radialSech t + Real.sinh t) * radialSech s / 2 := by
  have hnorm : Real.exp (Real.artanh c) * Real.sqrt (1 - c ^ 2) = 1 + c := by
    rw [mul_comm]
    exact sqrt_mul_exp_artanh hc hc1
  rw [robinGreenLeftBranch, greenDecayingMode_one_eq_sech, greenModeNu_one,
    greenFirstRobin_source_formula]
  simp only [radialSech]
  field_simp [hc.ne', (by positivity : (1 + c) ≠ 0)]
  have hnorm' : Real.sqrt (1 - c ^ 2) * Real.exp (Real.artanh c) = 1 + c := by
    simpa [mul_comm] using hnorm
  rw [hnorm]
  ring


theorem radialSech_le_one_of_nonneg {u : ℝ} (_hu : 0 ≤ u) :
    0 ≤ radialSech u ∧ radialSech u ≤ 1 := by
  constructor
  · unfold radialSech
    positivity
  · unfold radialSech
    apply (div_le_one (Real.cosh_pos u)).2
    exact Real.one_le_cosh u

theorem sinh_le_cosh_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.sinh u ∧ Real.sinh u ≤ Real.cosh u := by
  constructor
  · exact Real.sinh_nonneg_iff.mpr hu
  · have h := Real.exp_pos (-u)
    rw [Real.cosh_eq, Real.sinh_eq]
    nlinarith


theorem greenRegularizedFirstMode_amplitude_bound_of_half_le
    {c t s : ℝ} (hcHalf : 1 / 2 ≤ c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) :
    |2 * robinGreenDirectRegularizedCoefficient c 1 t s| ≤ 15 := by
  let a := Real.artanh c
  have hidentity :
      2 * greenFourierRemainder c 1 t s =
        (2 * robinGreenCoefficient c 1 t s + Real.exp (-(|t - s|))) +
          Real.exp (-(t + s - 2 * a)) := by
    simp [greenFourierRemainder, robinGreenCoefficient_one, a]
    ring
  have hregularized : 2 * robinGreenDirectRegularizedCoefficient c 1 t s =
      2 * robinGreenCoefficient c 1 t s + Real.exp (-(|t - s|)) := by
    simp [robinGreenDirectRegularizedCoefficient]
    ring
  have hcombine : 2 * robinGreenDirectRegularizedCoefficient c 1 t s =
      2 * greenFourierRemainder c 1 t s - Real.exp (-(t + s - 2 * a)) := by
    rw [hregularized, hidentity]
    ring
  have hrem := greenFourierRemainder_one_uniform_bound_of_half_le hcHalf hc1 ht hs
  have hexp : Real.exp (-(t + s - 2 * a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by dsimp [a]; linarith)
  have hE : |Real.exp (-(t + s - 2 * a))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact hexp
  have hG : |2 * greenFourierRemainder c 1 t s| ≤ 14 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  rw [hcombine]
  calc
    _ ≤ |2 * greenFourierRemainder c 1 t s| +
        |Real.exp (-(t + s - 2 * a))| := abs_sub _ _
    _ ≤ 14 + 1 := add_le_add hG hE
    _ = 15 := by norm_num

def greenRegularizedFirstModeDerivative (c s : ℝ) (x : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  ((2 * greenRegularizedRadialDerivative c 1 s x.1) * Real.cos x.2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ -
    ((2 * robinGreenDirectRegularizedCoefficient c 1 x.1 s) * Real.sin x.2) •
      ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The C1 derivative of the actual exceptional mode keeps both coordinate
derivatives of its original source coefficient. -/
theorem greenRegularizedFirstMode_hasFDerivAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (s : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (greenRegularizedHigherMode c 1 s)
      (greenRegularizedFirstModeDerivative c s x) x := by
  have hcoef := greenRegularizedCoefficient_hasDerivAt hc hc1 hd
    (by omega : 1 ≤ 1) s x.1
  have hradial := (hcoef.const_mul (2 : ℝ)).comp_hasFDerivAt x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hangular :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul (1 : ℝ)).cos
  have hproduct := hradial.mul hangular
  have hmode : greenRegularizedHigherMode c 1 s =
      (fun y : ℝ × ℝ => (2 : ℝ) *
        robinGreenDirectRegularizedCoefficient c 1 y.1 s * Real.cos y.2) := by
    funext y
    unfold greenRegularizedHigherMode robinGreenDirectRegularizedCoefficient
    simp only [Nat.cast_one, one_mul]
    ring
  let f : ℝ × ℝ → ℝ := fun y =>
    2 * robinGreenDirectRegularizedCoefficient c 1 y.1 s * Real.cos y.2
  have hfun : f =
      ((fun y => (2 : ℝ) * robinGreenDirectRegularizedCoefficient c 1 y s) ∘
        ContinuousLinearMap.fst ℝ ℝ ℝ) *
        (fun y => Real.cos ((1 : ℝ) * ContinuousLinearMap.snd ℝ ℝ ℝ y)) := by
    funext y
    simp [f, Function.comp_apply]
  have hraw : HasFDerivAt f
      ((((fun y => (2 : ℝ) * robinGreenDirectRegularizedCoefficient c 1 y s) ∘
          ContinuousLinearMap.fst ℝ ℝ ℝ) x) •
          (-Real.sin ((1 : ℝ) * ContinuousLinearMap.snd ℝ ℝ ℝ x) •
            (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        Real.cos ((1 : ℝ) * ContinuousLinearMap.snd ℝ ℝ ℝ x) •
          ((2 * greenRegularizedRadialDerivative c 1 s x.1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
    rw [hfun]
    exact hproduct
  have hlocal : greenRegularizedHigherMode c 1 s =ᶠ[𝓝 x] f := by
    filter_upwards [Filter.Eventually.of_forall (fun _ => True.intro)] with y _
    exact congrFun hmode y
  have hmodeF := hraw.congr_of_eventuallyEq hlocal
  apply hmodeF.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  simp only [greenRegularizedFirstModeDerivative,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  simp only [Function.comp_apply, one_mul]
  change (2 * robinGreenDirectRegularizedCoefficient c 1 x.1 s) *
        (-Real.sin x.2 * (1 * y.2)) +
      Real.cos x.2 * ((2 * greenRegularizedRadialDerivative c 1 s x.1) * y.1) =
    ((2 * greenRegularizedRadialDerivative c 1 s x.1) * Real.cos x.2) * y.1 -
      ((2 * robinGreenDirectRegularizedCoefficient c 1 x.1 s) * Real.sin x.2) * y.2
  ring


end SteklovLean.Realization.Finite


