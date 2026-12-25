module

public import SteklovLean.Realization.Analytic.FullPoleFieldInstance
public import SteklovLean.Realization.Analytic.ReferenceScaleExists
public import SteklovLean.Realization.Finite.GenusZeroParameters

@[expose] public section

/-! **The doubling with genus zero, without interfaces.** The data of prop:genuszero (waist `exp(-Γ₀/d)`, half centres at the
vertices of the regular `b`-gon) instantiate the interfaces of lem:sheet, prop:matrixzero and thm:reference. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_84e4c402_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The two notations for `c_* = 1/√2` agree. -/
theorem criticalParameter_zero_eq : SteklovLean.Realization.Finite.realizationCriticalParameter 0 = doublingModelCStar := by
  unfold SteklovLean.Realization.Finite.realizationCriticalParameter doublingModelCStar
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The coupling constant of the finite problem is the constant `Γ₀ = b c_*/4` used here. -/
theorem genusZeroGamma_eq (b : ℕ) : SteklovLean.Realization.Finite.genusZeroGamma b = genusZeroModelGamma0 b := by
  unfold SteklovLean.Realization.Finite.genusZeroGamma genusZeroModelGamma0
  rw [criticalParameter_zero_eq]

/-- There are no full centres; the waist is the one of prop:genuszero. -/
def genusZeroOffsets {b : ℕ} (hb : 1 ≤ b) : ExactDoublingCentreOffsets (Fin 0) where
  shift := fun _ j => j.elim0
  waistScale := SteklovLean.Realization.Finite.genusZeroWaist b
  coupling := genusZeroModelGamma0 b
  coupling_pos := genusZeroModelGamma0_pos hb
  C := 1
  C_pos := one_pos
  shift_bound := .of_forall fun _ j => j.elim0
  waistScale_pos := .of_forall fun d => SteklovLean.Realization.Finite.genusZeroWaist_pos b d
  waistScale_log_bound := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with d (hd : 0 < d) (hd1 : d < 1)
    have h : Real.log (SteklovLean.Realization.Finite.genusZeroWaist b d) = -genusZeroModelGamma0 b / d := by
      unfold SteklovLean.Realization.Finite.genusZeroWaist
      rw [Real.log_exp, genusZeroGamma_eq]
    rw [h, neg_div, neg_add_cancel, abs_zero, one_mul]
    exact Real.log_nonneg ((one_le_div hd).mpr hd1.le)

/-- The half centres at the vertices of the regular polygon, with the regular values of the boundary poles. -/
def genusZeroPoles {b : ℕ} (hb : 1 ≤ b) : ExactDoublingHalfBoundaryPoleRegularMatrix b :=
  halfPolesOfAngles ⟨hb, fun _ => articleRegularPolygonAngle b, fun _ => tendsto_const_nhds⟩

/-- All waists are equal to the common waist. -/
def genusZeroWaists (b : ℕ) : ExactDoublingBridgeWaists (Fin 0 ⊕ Fin b) where
  kind := fun _ => .full
  ratio := fun _ _ => 1
  ratio_tendsto := fun _ => tendsto_const_nhds

variable {α : ℝ≥0} {b : ℕ}


/-- The scale functions required by the theorem exist on these sheets. -/
theorem genusZero_reference_scales (hb : 1 ≤ b) :
    ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (hd0 : 0 < d) (hd : d ≤ 1 / 2) tF θF θH,
      (∀ j, (θH j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j) →
      HasReferenceScales (fun _ : Bool => doublingSheetData hd0 hd tF θF θH (articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d))
        (articleDoublingCutRadius (genusZeroOffsets hb) d) K1 (1 / d) :=
  doubling_reference_scales_zero (genusZeroOffsets hb) (genusZeroPoles hb)


end Steklov.Realization.Analytic
