module

public import SteklovLean.Realization.Analytic.FilledCylinderProfileHolder
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalPotentialBound
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalPotentialDerivative

@[expose] public section

/-! Actual global article coefficients as jointly Holder functions on the
entire genuine closed filled end, with parameter-independent norm bounds. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_23bc51ab_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledDoublingGlobalDriftSize : ℝ := 2*articleOmegaLogProfileBound 1

def filledDoublingGlobalDriftLipschitzSize : ℝ :=
  2*(articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1)

def filledDoublingGlobalPotentialSize : ℝ :=
  articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1+(articleOmegaLogProfileBound 1)^2+2

def filledDoublingGlobalPotentialLipschitzSize : ℝ :=
  articleOmegaLogProfileBound 3+6*articleOmegaLogProfileBound 2+24*articleOmegaLogProfileBound 1+
    2*articleOmegaLogProfileBound 1*(articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1)+4

theorem filledDoublingGlobalDriftSize_nonneg : 0≤filledDoublingGlobalDriftSize := by
  unfold filledDoublingGlobalDriftSize
  exact mul_nonneg (by norm_num) (articleOmegaLogProfileBound_nonneg 1)

theorem filledDoublingGlobalDriftLipschitzSize_nonneg : 0≤filledDoublingGlobalDriftLipschitzSize := by
  unfold filledDoublingGlobalDriftLipschitzSize
  have h1 := articleOmegaLogProfileBound_nonneg 1
  have h2 := articleOmegaLogProfileBound_nonneg 2
  positivity

theorem filledDoublingGlobalPotentialSize_nonneg : 0≤filledDoublingGlobalPotentialSize := by
  unfold filledDoublingGlobalPotentialSize
  have h1 := articleOmegaLogProfileBound_nonneg 1
  have h2 := articleOmegaLogProfileBound_nonneg 2
  positivity

theorem filledDoublingGlobalPotentialLipschitzSize_nonneg : 0≤filledDoublingGlobalPotentialLipschitzSize := by
  unfold filledDoublingGlobalPotentialLipschitzSize
  have h1 := articleOmegaLogProfileBound_nonneg 1
  have h2 := articleOmegaLogProfileBound_nonneg 2
  have h3 := articleOmegaLogProfileBound_nonneg 3
  positivity

def filledDoublingGlobalDriftSource {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source (FilledCylinder (filledDoublingA d)) α :=
  filledCylinderProfileSource (M := filledDoublingGlobalDriftSize)
    (L := filledDoublingGlobalDriftLipschitzSize) hα1 (filledDoublingGlobalDrift d)
    (fun t => ((contDiff_filledDoublingGlobalDrift hd0 hd).differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun _ ht => abs_filledDoublingGlobalDrift_le hd0 hd ht)
    filledDoublingGlobalDriftLipschitzSize_nonneg (fun _ ht => abs_deriv_filledDoublingGlobalDrift_le hd0 hd ht)

def filledDoublingGlobalPotentialSource {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source (FilledCylinder (filledDoublingA d)) α :=
  filledCylinderProfileSource (M := filledDoublingGlobalPotentialSize)
    (L := filledDoublingGlobalPotentialLipschitzSize) hα1 (filledDoublingGlobalPotential d)
    (fun t => ((contDiff_filledDoublingGlobalPotential hd0 hd).differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun _ ht => abs_filledDoublingGlobalPotential_le hd0 hd ht)
    filledDoublingGlobalPotentialLipschitzSize_nonneg (fun _ ht => abs_deriv_filledDoublingGlobalPotential_le hd0 hd ht)

theorem filledDoublingGlobalDriftSource_values {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (p : FilledCylinder (filledDoublingA d)) :
    values (filledDoublingGlobalDriftSource hd0 hd hα1) p=filledDoublingGlobalDrift d p.1.val := rfl

theorem filledDoublingGlobalPotentialSource_values {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (p : FilledCylinder (filledDoublingA d)) :
    values (filledDoublingGlobalPotentialSource hd0 hd hα1) p=filledDoublingGlobalPotential d p.1.val := rfl

theorem norm_filledDoublingGlobalDriftSource_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalDriftSource hd0 hd hα1‖≤
      max (2*filledDoublingGlobalDriftSize) filledDoublingGlobalDriftLipschitzSize := by
  exact norm_filledCylinderProfileSource_le hα1 _ _ filledDoublingGlobalDriftSize_nonneg _ _ _

theorem norm_filledDoublingGlobalPotentialSource_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalPotentialSource hd0 hd hα1‖≤
      max (2*filledDoublingGlobalPotentialSize) filledDoublingGlobalPotentialLipschitzSize := by
  exact norm_filledCylinderProfileSource_le hα1 _ _ filledDoublingGlobalPotentialSize_nonneg _ _ _


end Steklov.Realization.Analytic
