module

public import SteklovLean.Realization.Analytic.Holder.NonexpandingScaledNorm
public import SteklovLean.Realization.Analytic.LogPoleCoefficientScaledBounds
public import SteklovLean.Realization.Analytic.LogPoleJointMetricResidual
public import SteklovLean.Realization.Analytic.LogPoleRadialScaledBounds

@[expose] public section

/-! Uniform C/R estimate for the ACTUAL complete joint metric residual.
Constants depend only on the fixed cutoff and Holder exponent;the physical
geometry,centre,height and hole radius remain arbitrary in their stated ranges. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def logPoleFlatRadialBudget {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  2*‖logPoleJointFlatResidualSource hα1 (by norm_num : (0 : ℝ) < 1) le_rfl‖

def logPoleFirstRadialBudget {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  2*‖sourceProduct (logPoleJointCutoffSource hα1 1)
    (logPoleClippedLogSource hα1 (by norm_num : (0 : ℝ) < 1) le_rfl)‖+
    6*‖logPoleJointCutoffSource hα1 0‖

def logPoleValueRadialBudget {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  6*‖logPoleJointCutoffSource hα1 0‖*(1+Real.log 2)

def logPoleFullFlatResidualBudget {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  logPoleFlatRadialBudget hα1 + logPoleFirstRadialBudget hα1 *
    ((8*max (2*filledDoublingGlobalDriftSize) filledDoublingGlobalDriftLipschitzSize)*3) +
    logPoleValueRadialBudget hα1 *
      (16*max (2*filledDoublingGlobalPotentialSize) filledDoublingGlobalPotentialLipschitzSize)

theorem logPoleFullFlatResidualBudget_nonneg {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    0 ≤ logPoleFullFlatResidualBudget hα1 := by
  have hb : 0 ≤ max (2*filledDoublingGlobalDriftSize) filledDoublingGlobalDriftLipschitzSize :=
    filledDoublingGlobalDriftLipschitzSize_nonneg.trans (le_max_right _ _)
  have hv : 0 ≤ max (2*filledDoublingGlobalPotentialSize) filledDoublingGlobalPotentialLipschitzSize :=
    filledDoublingGlobalPotentialLipschitzSize_nonneg.trans (le_max_right _ _)
  unfold logPoleFullFlatResidualBudget logPoleFlatRadialBudget logPoleFirstRadialBudget logPoleValueRadialBudget
  positivity

theorem scaledNorm_sourceRestriction_le {X : Type*} [MetricSpace X] {α : ℝ≥0}
    {R : ℝ} (hR : 0 ≤ R) (D : Set X) (q : Source X α) :
    sourceScaledHolderNorm R (sourceRestriction D q) ≤ sourceScaledHolderNorm R q := by
  unfold sourceRestriction
  exact nonexpandingSourcePullback_scaled_norm_le _ _ q hR

theorem scaledNorm_logPoleExteriorFlatResidualSource_le {d k R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t0 : ℝ) (hk : 0 < k) (hklo : 1/2 ≤ k) (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleExteriorFlatResidualSource hd0 hd hα1 t0 hk hR hR1) ≤
      logPoleFullFlatResidualBudget hα1/R := by
  let D := halfClosedExterior R
  let u := sourceRestriction D (logPoleJointFlatResidualSource hα1 hR hR1)
  let v := sourceRestriction D (logPoleJointFirstSource hα1 hR hR1)
  let w := sourceRestriction D (logPoleJointValueSource hα1 hR hR1)
  let b := sourceRestriction D (logPolePhysicalDriftSource hd0 hd hα1 t0 hk)
  let c := sourceRestriction D (logPolePhysicalPotentialSource hd0 hd hα1 t0 hk)
  let e := logPoleExteriorDirectionSource hα1 hR
  let B := 8*max (2*filledDoublingGlobalDriftSize) filledDoublingGlobalDriftLipschitzSize
  let V := 16*max (2*filledDoublingGlobalPotentialSize) filledDoublingGlobalPotentialLipschitzSize
  have hB : 0 ≤ B := mul_nonneg (by norm_num)
    (filledDoublingGlobalDriftLipschitzSize_nonneg.trans (le_max_right _ _))
  have hV : 0 ≤ V := mul_nonneg (by norm_num)
    (filledDoublingGlobalPotentialLipschitzSize_nonneg.trans (le_max_right _ _))
  have nn (q : Source D α) : 0 ≤ sourceScaledHolderNorm R q := by
    rw [sourceScaledHolderNorm_eq]; positivity
  have hu : sourceScaledHolderNorm R u ≤ logPoleFlatRadialBudget hα1 :=
    (scaledNorm_sourceRestriction_le hR.le D _).trans (scaledNorm_logPoleJointFlatResidualSource_le hα1 hR hR1)
  have hv : sourceScaledHolderNorm R v ≤ logPoleFirstRadialBudget hα1/R :=
    (scaledNorm_sourceRestriction_le hR.le D _).trans (scaledNorm_logPoleJointFirstSource_le hα1 hR hR1)
  have hw : sourceScaledHolderNorm R w ≤ logPoleValueRadialBudget hα1/R :=
    (scaledNorm_sourceRestriction_le hR.le D _).trans (scaledNorm_logPoleJointValueSource_le hα1 hR hR1)
  have hb : sourceScaledHolderNorm R b ≤ B :=
    (scaledNorm_sourceRestriction_le hR.le D _).trans
      (scaledNorm_logPolePhysicalDriftSource_le hd0 hd hα1 t0 hk hklo hR.le hR1)
  have hc : sourceScaledHolderNorm R c ≤ V :=
    (scaledNorm_sourceRestriction_le hR.le D _).trans
      (scaledNorm_logPolePhysicalPotentialSource_le hd0 hd hα1 t0 hk hklo hR.le hR1)
  have he : sourceScaledHolderNorm R e ≤ 3 := scaledNorm_logPoleExteriorDirectionSource_le hα1 hR
  have hbe : sourceScaledHolderNorm R (sourceProduct b e) ≤ B*3 :=
    (sourceScaledHolderNorm_sourceProduct_le hR.le b e).trans (mul_le_mul hb he (nn e) hB)
  have hvbe : sourceScaledHolderNorm R (sourceProduct v (sourceProduct b e)) ≤
      (logPoleFirstRadialBudget hα1/R)*(B*3) :=
    (sourceScaledHolderNorm_sourceProduct_le hR.le _ _).trans
      (mul_le_mul hv hbe (nn _) (by unfold logPoleFirstRadialBudget; positivity))
  have hwc : sourceScaledHolderNorm R (sourceProduct w c) ≤ (logPoleValueRadialBudget hα1/R)*V :=
    (sourceScaledHolderNorm_sourceProduct_le hR.le _ _).trans
      (mul_le_mul hw hc (nn c) (by unfold logPoleValueRadialBudget; positivity))
  have hs : sourceScaledHolderNorm R (logPoleExteriorFlatResidualSource hd0 hd hα1 t0 hk hR hR1) ≤
      logPoleFlatRadialBudget hα1+(logPoleFirstRadialBudget hα1/R)*(B*3)+(logPoleValueRadialBudget hα1/R)*V :=
    (sourceScaledHolderNorm_add_le hR.le _ _).trans
      (add_le_add ((sourceScaledHolderNorm_add_le hR.le _ _).trans (add_le_add hu hvbe)) hwc)
  have halg (a b c B V r : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hr1 : r ≤ 1) :
      a+(b/r)*(B*3)+(c/r)*V ≤ (a+b*(B*3)+c*V)/r := by
    apply (le_div_iff₀ hr).mpr
    have he : (a+(b/r)*(B*3)+(c/r)*V)*r = a*r+b*(B*3)+c*V := by field_simp
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hr1 ha]
  exact hs.trans (halg _ _ _ _ _ _ (by unfold logPoleFlatRadialBudget; positivity) hR hR1)

theorem scaledNorm_logPoleContinuedFlatResidualSource_le {d k R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t0 : ℝ) (hk : 0 < k) (hklo : 1/2 ≤ k) (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleContinuedFlatResidualSource hd0 hd hα1 t0 hk hR hR1) ≤
      (4*logPoleFullFlatResidualBudget hα1)/R :=
  (scaledNorm_halfExteriorSourceExtension_le_four hR hα1 _ hR.le).trans
    ((mul_le_mul_of_nonneg_left
      (scaledNorm_logPoleExteriorFlatResidualSource_le hd0 hd hα1 t0 hk hklo hR hR1)
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

theorem scaledNorm_logPoleContinuedMetricResidualSource_le {d R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t : Ici (filledDoublingA d)) (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) ≤
      (32*Real.exp 8*logPoleFullFlatResidualBudget hα1)/R := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hklo := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have hm := scaledNorm_logPolePhysicalInverseMetricSource_le hd0 hd hα1 t.val hk hklo hR.le hR1
  have hf := scaledNorm_logPoleContinuedFlatResidualSource_le hd0 hd hα1 t.val hk hklo hR hR1
  have hn : 0 ≤ sourceScaledHolderNorm R (logPoleContinuedFlatResidualSource hd0 hd hα1 t.val hk hR hR1) := by
    rw [sourceScaledHolderNorm_eq]; positivity
  exact (sourceScaledHolderNorm_sourceProduct_le hR.le _ _).trans
    ((mul_le_mul hm hf hn (by positivity)).trans_eq (by ring))

end Steklov.Realization.Analytic
