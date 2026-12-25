module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.HoleClosedAnnulusPhysicalJet

@[expose] public section

/-! The polar-frame Hessian expressions include the genuine Euclidean
connection terms; all have quantitative joint and physical Holder control.
Identification with the actual Cartesian Hessian is a separate adapter. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def holeClosedHessianFrameSources {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : Fin 3 → Source HoleClosedPolarAnnulus α :=
  let E := holeClosedPhysicalPoissonCoordinates hα hα1 f
  let w := holeClosedInverseRadiusSource hα1.le
  let w2 := sourceProduct w w
  ![E 3,sourceProduct w (E 4)-sourceProduct w2 (E 2),
    sourceProduct w2 (E 5)+sourceProduct w (E 1)]

theorem norm_holeClosedHessianFrameSources_le {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 3) :
    ‖holeClosedHessianFrameSources hα hα1 f i‖≤640*poissonC2HolderConstant α*‖f‖ := by
  let E := holeClosedPhysicalPoissonCoordinates hα hα1 f
  let w := holeClosedInverseRadiusSource hα1.le
  let B := poissonC2HolderConstant α*‖f‖
  have hB : 0≤B := (norm_nonneg (holeClosedPoissonCoordinateSource hα hα1 f 0)).trans
    (norm_holeClosedPoissonCoordinateSource_le hα hα1 f 0)
  have hE (j : Fin 6) : ‖E j‖≤32*B :=
    (norm_holeClosedPhysicalPoissonCoordinates_le hα hα1 f j).trans_eq (by dsimp only [B]; ring)
  have hw : ‖w‖≤2 := norm_holeClosedInverseRadiusSource_le hα1.le
  have hww : ‖sourceProduct w w‖≤8 := (norm_sourceProduct_le _ _).trans (by nlinarith [norm_nonneg w])
  have hfirst (j : Fin 6) : ‖sourceProduct w (E j)‖≤128*B :=
    (norm_sourceProduct_le _ _).trans (by
      have hm := mul_le_mul hw (hE j) (norm_nonneg _) (by norm_num : (0 : ℝ)≤2)
      nlinarith only [hm])
  have hsecond (j : Fin 6) : ‖sourceProduct (sourceProduct w w) (E j)‖≤512*B :=
    (norm_sourceProduct_le _ _).trans (by
      have hm := mul_le_mul hww (hE j) (norm_nonneg _) (by norm_num : (0 : ℝ)≤8)
      nlinarith only [hm])
  suffices hb : ‖holeClosedHessianFrameSources hα hα1 f i‖≤640*B by
    exact hb.trans_eq (by dsimp only [B]; ring)
  fin_cases i
  · exact (hE 3).trans (by nlinarith)
  · exact (norm_sub_le _ _).trans (by linarith [hfirst 4,hsecond 2])
  · exact (norm_add_le _ _).trans (by linarith [hsecond 5,hfirst 1])

theorem holeClosedHessianFrameSources_values {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 3)
    (p : HoleClosedPolarAnnulus) :
    let e := fun j : Fin 6 => values (holeClosedPhysicalPoissonCoordinates hα hα1 f j) p
    values (holeClosedHessianFrameSources hα hα1 f i) p=
      (![e 3,p.1.val⁻¹*e 4-p.1.val⁻¹*p.1.val⁻¹*e 2,
        p.1.val⁻¹*p.1.val⁻¹*e 5+p.1.val⁻¹*e 1] : Fin 3 → ℝ) i := by
  fin_cases i <;> rfl


end Steklov.Realization.Analytic
