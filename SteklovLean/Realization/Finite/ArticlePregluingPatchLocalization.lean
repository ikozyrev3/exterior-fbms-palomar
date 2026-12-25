module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! Quantitative localization of the actual sphere-charted pregluing disks.

The chart formula converts a small parameter disk and a genuine graph-height
bound into containment in a Euclidean ball about the chart center. An affine
isometry then transports that estimate to the actual interface center. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite

/-- On the actual local sphere chart, distance from the chart center is at
most twice the norm of the chart coordinate. -/
theorem sphereChart_distance_xAxis_le_two_norm {Y : ExteriorAmbient}
    (hY : ‖Y‖ < 1 / 4) :
    ‖sphereChart Y - sphereChartXAxis‖ ≤ 2 * ‖Y‖ := by
  have hcoord : |Y.ofLp 0| ≤ ‖Y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y (0 : Fin 3)
  have hDpos : 0 < sphereChartDenom Y :=
    sphereChartDenom_pos_of_norm_lt_one Y (by linarith)
  have hDlower : 3 / 4 < sphereChartDenom Y := by
    unfold sphereChartDenom
    have hxle : Y.ofLp 0 ≤ ‖Y‖ := (abs_le.mp hcoord).2
    have hsq : 0 ≤ ‖Y‖ ^ 2 / 4 := by positivity
    linarith
  have hnum : ‖sphereChartNumerator Y‖ ≤ ‖Y‖ + ‖Y‖ ^ 2 / 2 := by
    unfold sphereChartNumerator
    calc
      ‖Y - (‖Y‖ ^ 2 / 2) • sphereChartXAxis‖ ≤
          ‖Y‖ + ‖(‖Y‖ ^ 2 / 2) • sphereChartXAxis‖ := norm_sub_le _ _
      _ = ‖Y‖ + ‖Y‖ ^ 2 / 2 := by
        simp [norm_smul, sphereChartXAxis]
  have hnumBound : ‖sphereChartNumerator Y‖ ≤ 2 * ‖Y‖ * sphereChartDenom Y := by
    have hnorm : 0 ≤ ‖Y‖ := norm_nonneg Y
    nlinarith
  have hformula : sphereChart Y - sphereChartXAxis =
      (sphereChartDenom Y)⁻¹ • sphereChartNumerator Y := by
    simp only [sphereChart]
    abel
  rw [hformula, norm_smul]
  have hinv : ‖(sphereChartDenom Y)⁻¹‖ = (sphereChartDenom Y)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (inv_pos.mpr hDpos))]
  rw [hinv]
  calc
    (sphereChartDenom Y)⁻¹ * ‖sphereChartNumerator Y‖ =
        ‖sphereChartNumerator Y‖ / sphereChartDenom Y := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ 2 * ‖Y‖ := (div_le_iff₀ hDpos).2 (by simpa [mul_comm] using hnumBound)


end SteklovLean.Realization.Finite


